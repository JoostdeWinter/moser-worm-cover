// Second check of a final case, written separately from check() in the main program.
// It tests that every polygon in use lies inside the given one, finds the balanced sets by solving for the weights,
// orders the contacts by exact fractions, and tests every interval of the boundary order that a visiting path can
// produce. Numbers are whole multiples of 2^-60, and the rounding errors are added up for each case.
#include <cstdio>
#include <cstdint>
#include <vector>
#include <map>
#include <array>
#include <algorithm>
#include <atomic>
#include <cstdlib>
#include <mutex>
namespace second {
typedef __int128 Z;
typedef unsigned __int128 UZ;
typedef long long L;
struct Side {
  L x, y, h;
};
struct Set {
  int s[3];
  L w[3];
  Z limit;
  L err[3];
};                              // weights w[z]/w[2], limit in units, rounded down
static std::vector<Side> side;  // side a*n+b goes from corner a to corner b
static int n_ = 0;
static bool ready = false;
struct Poly {
  std::vector<Set> sets;
  uint64_t inv = 0;
};  // a polygon with some of the corners
static std::vector<std::atomic<Poly*>> polys;
static std::mutex mu;
static const uint64_t PR = (1ull << 61) - 1;
static uint64_t inv2;
static std::atomic<L> cases{0}, intervals{0};
static uint64_t mulp(uint64_t a, uint64_t b) { return (uint64_t)((UZ)a * b % PR); }
static uint64_t powp(uint64_t a, uint64_t e) {
  uint64_t r = 1;
  for (; e; e >>= 1, a = mulp(a, a))
    if (e & 1) r = mulp(r, a);
  return r;
}
static Z floordiv(Z a, Z b) {
  Z q = a / b;
  if (a % b != 0 && ((a < 0) != (b < 0))) --q;
  return q;
}
static Z fixed(Z num, Z den) {  // floor(num/den*2^60), den>0
  if (num < ((Z)1 << 66) && num > -((Z)1 << 66)) return floordiv(num * ((Z)1 << 60), den);
  Z q = floordiv(num, den), r = num - q * den;
  int left = 60;
  while (left) {
    int k = 0;
    while (k < left && (den >> (126 - k - 1)) == 0) ++k;
    if (k == 0) abort();
    r <<= k;
    q = (q << k) + r / den;
    r %= den;
    left -= k;
  }
  return q;
}
static int cmp(Z a, Z b, Z c, Z d) {  // sign of a/b-c/d for b,d>0, without overflow
  for (int sg = 1;;) {
    Z p = floordiv(a, b), q = floordiv(c, d);
    if (p != q) return p < q ? -sg : sg;
    a -= p * b;
    c -= q * d;
    if (a == 0 || c == 0) return a == c ? 0 : (a == 0 ? -sg : sg);
    std::swap(a, b);
    std::swap(c, d);
    sg = -sg;
  }
}
// The given polygon comes from the file, the other lines from the main program.
bool prepare(const char* file, const std::vector<L>& X, const std::vector<L>& Y, const std::vector<L>& H) {
  FILE* f = fopen(file, "r");
  int n;
  if (!f || fscanf(f, "%d", &n) != 1 || n < 3 || n > 20 || (int)X.size() != n * n) return false;
  side.resize(n * n);
  for (int i = 0; i < n * n; i++) side[i] = Side{X[i], Y[i], H[i]};
  for (int a = 0; a < n; a++) {
    Side s;
    if (fscanf(f, "%lld %lld %lld", &s.x, &s.y, &s.h) != 3) return false;
    side[a * n + (a + 1) % n] = s;
  }
  fclose(f);
  n_ = n;
  polys = std::vector<std::atomic<Poly*>>((size_t)1 << n);
  inv2 = powp(2, PR - 2);
  ready = true;
  return true;
}
static const Poly* poly(unsigned mask) {
  if (Poly* p = polys[mask]) return p;
  int n = n_;
  std::vector<int> c, s;
  for (int i = 0; i < n; i++)
    if (mask >> i & 1) c.push_back(i);
  if (c.size() < 3) return nullptr;
  for (size_t i = 0; i < c.size(); i++) s.push_back(c[i] * n + c[(i + 1) % c.size()]);
  auto cross = [&](int a, int b) { return side[a].x * side[b].y - side[a].y * side[b].x; };
  int m = s.size();
  for (int a = 0; a < m; a++)
    for (int b = 0; b < a; b++)
      if (cross(s[a], s[b]) == 0) return nullptr;
  // inside: the normal of each given side is a sum of two normals of the polygon with weights >=0, and the limits fit
  for (int a = 0; a < n; a++) {
    int l = a * n + (a + 1) % n;
    bool ok = false;
    for (int u : s)
      for (int v : s) {
        if (u == l) {
          ok = true;
          continue;
        }
        L d = cross(u, v);
        if (d <= 0) continue;
        L p = cross(l, v), q = cross(u, l);
        if (p >= 0 && q >= 0 && (Z)p * side[u].h + (Z)q * side[v].h <= (Z)d * side[l].h) ok = true;
      }
    if (!ok) return nullptr;
  }
  std::map<std::array<int, 3>, Set> found;
  for (int k = 0; k < m; k++)
    for (int j = 0; j < k; j++)
      for (int i = 0; i < j; i++) {  // N_k = -(p N_i + q N_j)
        const Side &A = side[s[i]], &B = side[s[j]], &C = side[s[k]];
        L D = A.x * B.y - A.y * B.x, p = -(C.x * B.y - C.y * B.x), q = -(A.x * C.y - A.y * C.x);
        if (D < 0) {
          D = -D;
          p = -p;
          q = -q;
        }
        if (p <= 0 || q <= 0) continue;
        if (p * A.x + q * B.x + D * C.x != 0 || p * A.y + q * B.y + D * C.y != 0) return nullptr;
        Set t;
        t.s[0] = s[i];
        t.s[1] = s[j];
        t.s[2] = s[k];
        t.w[0] = p;
        t.w[1] = q;
        t.w[2] = D;
        Z h = (Z)p * A.h + (Z)q * B.h + (Z)D * C.h;
        if (h <= 0) return nullptr;
        t.limit = fixed(h, (Z)D * 1000000);
        for (int z = 0; z < 3; z++) t.err[z] = t.w[z] / D + 2;
        found[{i, j, k}] = t;
      }
  if (found.empty()) return nullptr;
  Poly* P = new Poly;
  for (auto& t : found) P->sets.push_back(t.second);
  P->inv = powp(P->sets.size(), PR - 2);
  std::lock_guard<std::mutex> g(mu);
  if (Poly* q = polys[mask]) {
    delete P;
    return q;
  }
  polys[mask] = P;
  return P;
}
struct Turn {
  L a, b;
  Z c, s, d;
};  // cosine c/d, sine s/d
static Turn turn(L a, L b) {
  Turn t;
  t.a = a;
  t.b = b;
  t.c = (Z)b * b - (Z)a * a;
  t.s = (Z)2 * a * b;
  t.d = (Z)a * a + (Z)b * b;
  return t;
}
struct Contact {
  int rot, side;
  Z X, Y;
  Z x, y;
  Z fx, fy;
  int place;
  double slope;
};  // X,Y exact with a common factor, x,y in units rounded down
// A rotation a/b (tangent of half the angle), the polygon (its corners as binary digits), the chosen balanced set, and
// the place of every set in the order of this rotation. The chosen set is too wide, and those with an earlier place are
// not.
struct Step {
  L a, b;
  unsigned mask;
  int set;
  const short* place;
};
// every set needs its own place
bool order_ok(unsigned mask, const std::vector<short>& place) {
  const Poly* p = poly(mask);
  if (!p || place.size() != p->sets.size()) return false;
  std::vector<char> seen(place.size(), 0);
  for (short q : place) {
    if (q < 0 || q >= (int)place.size() || seen[q]) return false;
    seen[q] = 1;
  }
  return true;
}
// path; rotations whose contacts are used; comparisons of contacts;
// rows {kind, first, second, contact0, contact1, contact2} with weights. A contact is 0, 1, 2 (P-, P+, P0) or
// 3+512*rotation+side.
struct RowIn {
  int kind, a, b, c[3];
  L w;
};
bool check(const std::vector<Step>& path, const std::vector<int>& chosen, const std::vector<std::pair<int, int>>& order,
           const std::vector<RowIn>& rows) {
  if (!ready || chosen.empty()) return false;
  static thread_local std::vector<Contact> C;
  static thread_local std::vector<int> ids;
  ids.clear();
  C.clear();
  for (int e : chosen) {
    if (e < 0 || e >= (int)path.size()) return false;
    const Poly* p = poly(path[e].mask);
    if (!p || path[e].set < 0 || path[e].set >= (int)p->sets.size()) return false;
    for (int z : p->sets[path[e].set].s) ids.push_back(3 + 512 * e + z);
  }
  for (auto& o : order) {
    if (o.first > 2) ids.push_back(o.first);
    if (o.second > 2) ids.push_back(o.second);
  }
  std::sort(ids.begin(), ids.end());
  ids.erase(std::unique(ids.begin(), ids.end()), ids.end());
  for (int i = 0; i < 3; i++) {
    Contact c{};
    c.rot = -1;
    c.side = i;
    c.y = i == 2 ? ((Z)1 << 60) : -((Z)1 << 60);
    C.push_back(c);
  }
  int last = -1;
  Turn t{};
  for (int id : ids) {
    Contact c{};
    c.rot = (id - 3) / 512;
    c.side = (id - 3) % 512;
    if (c.rot >= (int)path.size() || c.side >= (int)side.size()) return false;
    if (c.rot != last) {
      t = turn(path[c.rot].a, path[c.rot].b);
      last = c.rot;
    }
    const Side& s = side[c.side];
    c.X = t.c * s.x - t.s * s.y;
    c.Y = t.s * s.x + t.c * s.y;
    if (c.X == 0) return false;
    Z den = t.d * 10000;
    c.x = fixed(c.X, den);
    c.y = fixed(c.Y, den);
    c.slope = (double)c.Y / (double)c.X;
    C.push_back(c);
  }
  int n = C.size();
  auto at = [&](int id) -> int {
    if (id < 0) return -1;
    if (id < 3) return id;
    auto it = std::lower_bound(ids.begin(), ids.end(), id);
    return it != ids.end() && *it == id ? 3 + int(it - ids.begin()) : -1;
  };
  // boundary order: P-, P+, right contacts by rising slope, P0, left contacts by rising slope
  static thread_local std::vector<int> R, Q, circle;
  R.clear();
  Q.clear();
  for (int i = 3; i < n; i++) (C[i].X > 0 ? R : Q).push_back(i);
  auto sl = [&](int i, int j) {
    const Contact &a = C[i], &b = C[j];
    return a.X > 0 ? cmp(a.Y, a.X, b.Y, b.X) : cmp(-a.Y, -a.X, -b.Y, -b.X);
  };
  for (auto* v : {&R, &Q}) {
    std::sort(v->begin(), v->end(), [&](int i, int j) { return C[i].slope < C[j].slope; });
    for (size_t i = 1; i < v->size(); i++)
      if (sl((*v)[i - 1], (*v)[i]) >= 0) return false;
  }
  circle.clear();
  circle.push_back(0);
  circle.push_back(1);
  for (int i : R) circle.push_back(i);
  circle.push_back(2);
  for (int i : Q) circle.push_back(i);
  for (int i = 0; i < n; i++) C[circle[i]].place = i;
  Z bound = 0, error = 0;
  for (auto& r : rows) {
    if (r.w <= 0) return false;
    Z w = r.w;
    if (r.kind == 0) {
      int i = at(r.a), j = at(r.b);
      if (i < 0 || j < 0 || i == j) return false;
      C[i].fx += w * C[i].x;
      C[i].fy += w * C[i].y;
      C[j].fx -= w * C[i].x;
      C[j].fy -= w * C[i].y;
      error += 2 * w;
    } else if (r.kind == 1) {
      C[1].fx += w << 60;
      C[0].fx -= w << 60;
    } else if (r.kind == 2 || r.kind == 3) {
      int e = r.a;
      if (e < 0 || e >= (int)path.size()) return false;
      const Step& p = path[e];
      const Poly* F = poly(p.mask);
      int k = r.kind == 2 ? p.set : r.b;
      if (!F || k < 0 || k >= (int)F->sets.size()) return false;
      if (r.kind == 3 && !(p.place[k] < p.place[p.set])) return false;  // only sets that come earlier
      const Set& S = F->sets[k];
      Turn u = turn(p.a, p.b);
      Z den = u.d * 10000;
      int sg = r.kind == 2 ? 1 : -1;
      for (int z = 0; z < 3; z++) {
        int i = at(r.kind == 2 ? 3 + 512 * e + S.s[z] : r.c[z]);
        if (i < 0) return false;
        const Side& s = side[S.s[z]];
        Z x = floordiv(fixed(u.c * s.x - u.s * s.y, den) * S.w[z], S.w[2]),
          y = floordiv(fixed(u.s * s.x + u.c * s.y, den) * S.w[z], S.w[2]);
        C[i].fx += sg * w * x;
        C[i].fy += sg * w * y;
        error += w * S.err[z];
      }
      bound += r.kind == 2 ? w * S.limit : -w * (S.limit + 1);
    } else
      return false;
  }
  if (bound <= 0) return false;
  int sh = 0;
  while ((bound >> sh) >= ((Z)1 << 61)) sh++;
  Z B = bound >> sh;
  // what must have been visited before a contact
  static thread_local std::vector<std::vector<int>> need;
  if ((int)need.size() < n) need.resize(n);
  for (int i = 0; i < n; i++) need[i].clear();
  auto put = [&](int c, int before) { need[C[c].place].push_back(C[before].place); };
  put(2, 0);
  for (int i : Q) put(2, i);
  put(1, 2);
  for (int i : R) put(i, 2);
  for (auto& o : order) {
    int a = at(o.first), b = at(o.second);
    if (a < 0 || b < 0 || a == b) return false;
    put(b, a);
  }
  // the interval of q+1 contacts from place st on is possible when it reaches everything its contacts need
  L tested = 0;
  for (int st = 0; st < n; st++) {
    int reach = 0;
    Z x = 0, y = 0;
    for (int q = 0; q < n - 1; q++) {
      int v = st + q < n ? st + q : st + q - n;
      const Contact& c = C[circle[v]];
      x += c.fx;
      y += c.fy;
      for (int p : need[v]) {
        int d = p >= st ? p - st : p - st + n;
        if (d > reach) reach = d;
      }
      if (reach > q) continue;
      tested++;
      Z X = (((x < 0 ? -x : x) + error) >> sh) + 1, Y = (((y < 0 ? -y : y) + error) >> sh) + 1;
      if (X >= B || Y >= B) return false;
      if ((UZ)X * (UZ)X + (UZ)Y * (UZ)Y >= (UZ)B * (UZ)B) return false;
    }
  }
  intervals += tested;
  return true;
}
// A final case has the weight 1/2 for each comparison and 1/(number of sets) for each rotation. Together they must be
// one.
template <class F>
uint64_t count(int rotations, F mask, int comparisons) {
  cases++;
  uint64_t w = powp(inv2, comparisons);
  for (int e = 0; e < rotations; e++) w = mulp(w, poly(mask(e))->inv);
  return w;
}
}  // namespace second
