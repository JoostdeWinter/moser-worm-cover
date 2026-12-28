// Proof by computer that a convex polygon holds every plane curve of length 1 (rotations and translations).
// It walks through a tree of cases. Every final case is checked with whole numbers in check().
// Input: number of sides, then per side X Y H meaning (X/10000) x + (Y/10000) y <= H/1000000, counterclockwise.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cstring>
#include <cstdint>
#include <climits>
#include <vector>
#include <array>
#include <tuple>
#include <algorithm>
#include <numeric>
#include <memory>
#include <atomic>
#include <thread>
#include <mutex>
#include <condition_variable>
#include <deque>
#include <random>
#include <chrono>
#include <utility>
#include <new>
#include <string>
#include <unordered_map>
#include <set>
// memory blocks are kept per thread, because all threads ask for them all the time
struct Hd {
  size_t c;
  size_t p;
};
static thread_local void* FLs[24];
void* operator new(size_t n) {
  size_t t = n + sizeof(Hd);
  int c = 6;
  while (((size_t)1 << c) < t) c++;
  void* p;
  if (c < 24 && FLs[c]) {
    p = FLs[c];
    FLs[c] = *(void**)((char*)p + sizeof(Hd));
  } else {
    p = malloc((size_t)1 << c);
    if (!p) abort();
    ((Hd*)p)->c = c;
  }
  return (char*)p + sizeof(Hd);
}
void operator delete(void* q) noexcept {
  if (!q) return;
  char* p = (char*)q - sizeof(Hd);
  size_t c = ((Hd*)p)->c;
  if (c < 24) {
    *(void**)q = FLs[c];
    FLs[c] = p;
  } else
    free(p);
}
void operator delete(void* q, size_t) noexcept { operator delete(q); }
using namespace std;
typedef long long ll;
typedef double D;
typedef __int128 I;
typedef unsigned __int128 UI;
typedef array<D, 2> P2;
static D now() { return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count(); }
const ll F48 = 1ll << 48;
const int WS = 512;     // contact number = 3 + WS * rotation + side
int S, NS;              // sides of the polygon; sides and chords
vector<ll> NX, NY, NH;  // (NX/10000) x + (NY/10000) y <= NH/1000000. Side a*S+b goes from corner a to corner b.
vector<P2> N0;
// a balanced set of three sides
struct BSet {
  int i[3];
  D w[3], h;
  ll tx[3], ty[3];  // fixed point, scale 2^48
  I lo, hi;
  ll z[3];  // the same set for normals without common factors, and its limit times LD
  I g;
  int er;      // bound for the rounding of its forces
  bool chord;  // has a side that is not a side of the given polygon
};
// a polygon with some of the corners of the given one. It lies inside, so a curve that fits in it fits.
struct Fam {
  unsigned mask = 0;
  int id = -1;
  vector<int> sides;
  vector<BSet> s;
};
ll TMAX = 0;
atomic<ll> nadd{0};
I LD = 1;  // common denominator of the limits of all sides
vector<ll> LF;
const D TARGET = 1.000000006;  // a case is final when the bound for the length is more than this
// settings of the search. They have no influence on the checks.
const int KR = 4;      // rotations that are tried at each node
const D SEP = 0.01;    // least angle between them
const D RM = 0.1;      // least room, as a part of the largest room
const D PG = 0.8;      // least progress that is wanted from another rotation than the first
const D T0 = 3e-4;     // work for an open case with a bound close to one
const D CC = 1e-5;     // work for a final case
const int TRY = 8;     // polygons inside that are tried for a rotation
const int MOST = 127;  // contacts in a final case, the limit of the Lean checker
const int NADD = 8;    // rows that are added at once
const int DMAX = 900;  // most rotations and comparisons above a case
const int ESMAX = 180, ESR = 90;
atomic<ll> nnode{0}, nleaf{0}, nx{0}, nlp{0}, nbad{0}, npiv{0}, nrot{0}, ncmp{0}, nredo{0}, nre2{0}, nfail{0}, nter{0},
    maxes{0}, maxdep{0}, ngap{0};
atomic<uint64_t> hsh{0};
static I fdiv(I a, I b) {
  I q = a / b;
  if (a % b != 0 && ((a < 0) != (b < 0))) q--;
  return q;
}
struct Rot {
  ll a, b, C, Sn;
  vector<P2> u;
};
typedef shared_ptr<Rot> RP;
RP mk(ll a, ll b) {
  ll g = gcd(llabs(a), b);
  if (g > 1) {
    a /= g;
    b /= g;
  }
  auto r = make_shared<Rot>();
  r->a = a;
  r->b = b;
  I d = (I)a * a + (I)b * b;
  r->C = (ll)fdiv(((I)b * b - (I)a * a) * F48, d);
  r->Sn = (ll)fdiv((I)2 * a * b * F48, d);
  long double p = (long double)a / b, q = 1 + p * p;
  D c = (1 - p * p) / q, s = 2 * p / q;
  for (auto& v : N0) r->u.push_back({c * v[0] - s * v[1], c * v[1] + s * v[0]});
  return r;
}
typedef shared_ptr<vector<short>> OR;
struct PE {
  RP r;
  int k;
  OR o;  // place of each set in the order of this rotation
  const Fam* f;
  bool before(int b) const { return (*o)[b] < (*o)[k]; }
  const BSet& s() const { return f->s[k]; }
};
typedef vector<PE> Path;
typedef vector<pair<int, int>> Ord;
static inline int cid(int e, int i) { return 3 + e * WS + i; }
struct Blk {
  short i, j, k;
  bool f;
};
struct Row {
  int t, a, b;
  int p[3];
};
// t=0: contact a is at least as far as contact b
// t=1: the end points
// t=2: the chosen set of rotation a is too wide
// t=3: set b, which comes before the chosen set of rotation a, is not too wide. This holds for any three contacts p.
vector<atomic<Fam*>> FM;
mutex FMM;
vector<Fam*> FAMS;
Fam* ALL = nullptr;
// the polygon with the corners in the mask, and its balanced sets
Fam* family(unsigned mask) {
  if (Fam* f = FM[mask]) return f;
  Fam* f = new Fam;
  f->mask = mask;
  vector<int> c;
  for (int i = 0; i < S; i++)
    if (mask >> i & 1) c.push_back(i);
  int m = c.size();
  for (int i = 0; i < m; i++) f->sides.push_back(c[i] * S + c[(i + 1) % m]);
  auto cr = [&](int i, int j) { return NX[i] * NY[j] - NY[i] * NX[j]; };
  bool ok = m >= 3;
  for (int x = 0; x < m && ok; x++)
    for (int y = x + 1; y < m && ok; y++)
      if (cr(f->sides[x], f->sides[y]) == 0) ok = false;
  for (int x = 0; x < m && ok; x++)
    for (int y = x + 1; y < m; y++)
      for (int z = y + 1; z < m; z++) {
        int id[3] = {f->sides[x], f->sides[y], f->sides[z]};
        ll w[3] = {cr(id[1], id[2]), cr(id[2], id[0]), cr(id[0], id[1])};
        if (w[0] < 0 && w[1] < 0 && w[2] < 0)
          for (auto& q : w) q = -q;
        if (!(w[0] > 0 && w[1] > 0 && w[2] > 0)) continue;
        BSet B;
        I h = 0;
        for (int q = 0; q < 3; q++) {
          B.i[q] = id[q];
          B.w[q] = (D)w[q] / w[2];
          B.tx[q] = (ll)fdiv((I)w[q] * NX[id[q]] * F48, (I)w[2] * 10000);
          B.ty[q] = (ll)fdiv((I)w[q] * NY[id[q]] * F48, (I)w[2] * 10000);
          if (llabs(B.tx[q]) > TMAX || llabs(B.ty[q]) > TMAX) ok = false;
          h += (I)w[q] * NH[id[q]];
        }
        if (h <= 0) ok = false;
        B.lo = fdiv(h * F48, (I)w[2] * 1000000);
        B.hi = B.lo + 1;
        B.h = (D)h / ((D)w[2] * 1e6);
        for (int q = 0; q < 3; q++) B.z[q] = w[q] / gcd(gcd(w[0], w[1]), w[2]) * LF[id[q]];
        ll e = gcd(gcd(B.z[0], B.z[1]), B.z[2]);
        B.g = 0;
        ll big = 0;
        B.chord = false;
        for (int q = 0; q < 3; q++) {
          B.z[q] /= e;
          big = max(big, max(llabs(B.tx[q]), llabs(B.ty[q])));
          B.chord |= id[q] % S != (id[q] / S + 1) % S;
          B.g += (I)B.z[q] * (LD * NH[id[q]] / (100 * LF[id[q]]));
        }
        B.er = 8 * (int)(big / F48 + 2);
        f->s.push_back(B);
      }
  if (!ok || f->s.size() > 1000) f->s.clear();  // not used
  lock_guard<mutex> l(FMM);
  if (Fam* g = FM[mask]) {
    delete f;
    return g;
  }
  f->id = FAMS.size();
  FAMS.push_back(f);
  FM[mask] = f;
  return f;
}
// a polygon with few corners in which the curve z, turned by the rotation R, has enough room.
// Only the set with the least room in the whole polygon may have less.
const Fam* pick(const vector<P2>& z, const Rot& R, D lack) {
  static thread_local vector<D> g;
  g.assign(NS, 0);
  for (int c = 0; c < NS; c++) {
    D b = -1e300;
    for (auto& p : z) b = max(b, p[0] * R.u[c][0] + p[1] * R.u[c][1]);
    g[c] = b;
  }
  auto room = [&](const BSet& B) { return 1 - (B.w[0] * g[B.i[0]] + B.w[1] * g[B.i[1]] + B.w[2] * g[B.i[2]]) / B.h; };
  D s1 = 1e300, s2 = 1e300;
  const BSet* T = nullptr;
  for (auto& B : ALL->s) {
    D r = room(B);
    if (r < s1) {
      s2 = s1;
      s1 = r;
      T = &B;
    } else
      s2 = min(s2, r);
  }
  D want = min(lack + max(0., s1), .7 * s2);
  unsigned m = 0;
  for (int q : T->i) m |= 1u << (q / S) | 1u << (q % S);
  auto least = [&](unsigned m, const BSet*& bad) {
    const Fam* f = family(m);
    D r = 1e300;
    bad = nullptr;
    if (f->s.empty()) return -1e300;
    for (auto& B : f->s) {
      if (B.i[0] == T->i[0] && B.i[1] == T->i[1] && B.i[2] == T->i[2]) continue;
      D x = room(B);
      if (x < r) {
        r = x;
        bad = &B;
      }
    }
    return r;
  };
  for (;;) {
    const BSet* bad;
    D r = least(m, bad);
    if (r >= want || m == ALL->mask) return family(m);
    D br = -1e301;
    unsigned bm = 0;
    for (int v = 0; v < S; v++)
      if (!(m >> v & 1)) {
        bool cutoff = !bad;  // is corner v cut off by one of the sides in the worst set?
        if (bad)
          for (int q : bad->i) {
            int a = q / S, b = q % S;
            cutoff |= (v - a + S) % S < (b - a + S) % S;
          }
        if (!cutoff) continue;
        const BSet* x;
        D y = least(m | 1u << v, x);
        if (y > br) {
          br = y;
          bm = m | 1u << v;
        }
      }
    if (!bm) return family(m);
    m = bm;
  }
}
// adds a corner behind every chord of the sets that could not be closed
const Fam* refine(const vector<P2>& z, const Rot& R, const Fam* f, const vector<const BSet*>& bad) {
  static thread_local vector<D> g;
  g.assign(NS, 1e300);
  auto far = [&](int c) {
    if (g[c] > 1e299) {
      D b = -1e300;
      for (auto& p : z) b = max(b, p[0] * R.u[c][0] + p[1] * R.u[c][1]);
      g[c] = b;
    }
    return g[c];
  };
  unsigned m = f->mask, m0 = m;
  for (auto* B : bad) {
    D br = -1e300;
    int bv = -1;
    for (int q : B->i) {
      int a = q / S, b = q % S;
      for (int v = (a + 1) % S; v != b; v = (v + 1) % S) {
        const Fam* h = family(m0 | 1u << v);
        D r = 1e300;
        for (auto& C : h->s) {
          bool own = false;
          for (int y : C.i) own |= y == a * S + v || y == v * S + b;
          if (own) r = min(r, 1 - (C.w[0] * far(C.i[0]) + C.w[1] * far(C.i[1]) + C.w[2] * far(C.i[2])) / C.h);
        }
        if (h->s.size() && r > br) {
          br = r;
          bv = v;
        }
      }
    }
    if (bv >= 0) m |= 1u << bv;
  }
  if (m == m0) return ALL;
  const Fam* h = family(m);
  return h->s.empty() ? ALL : h;
}
// ---------------------------------------------------------------- exact check of one final case
bool check(const Path& P, const vector<int>& es, const Ord& ord, const vector<pair<Row, ll>>& w) {
  struct C {
    int id;
    ll x, y;
  };
  vector<C> c;
  vector<int> u;
  for (int e : es)
    for (int i : P[e].s().i) u.push_back(cid(e, i));
  for (auto& o : ord) {
    if (o.first > 2) u.push_back(o.first);
    if (o.second > 2) u.push_back(o.second);
  }
  sort(u.begin(), u.end());
  u.erase(unique(u.begin(), u.end()), u.end());
  for (int id : u) {
    int e = (id - 3) / WS, i = (id - 3) % WS;
    const Rot& r = *P[e].r;
    ll x = (ll)(((I)r.C * NX[i] - (I)r.Sn * NY[i]) / 10000), y = (ll)(((I)r.C * NY[i] + (I)r.Sn * NX[i]) / 10000);
    if (llabs(x) < 1000) return false;
    c.push_back({id, x, y});
  }
  sort(c.begin(), c.end(), [](const C& p, const C& q) {
    if ((p.x < 0) != (q.x < 0)) return p.x > 0;
    return (D)p.y / p.x < (D)q.y / q.x;
  });
  int kr = 0;
  for (size_t i = 0; i < c.size(); i++) {
    kr += c[i].x > 0;
    if (i && (c[i].x > 0) == (c[i - 1].x > 0) && (I)c[i - 1].x * c[i].y - (I)c[i - 1].y * c[i].x <= ((I)1 << 60))
      return false;
    if (i && c[i].x > 0 && c[i - 1].x < 0) return false;
  }
  int n = 3 + c.size();
  auto pos = [&](int id) {
    if (id < 3) return id;
    for (int i = 3; i < n; i++)
      if (c[i - 3].id == id) return i;
    return -1;
  };
  vector<I> gx(n, 0), gy(n, 0);
  I err = 0, rhs = 0;
  bool strict = false;
  for (auto& z : w) {
    ll m = z.second;
    if (m <= 0) return false;
    const Row& r = z.first;
    if (r.t == 0) {
      int i = pos(r.a), j = pos(r.b);
      if (i < 0 || j < 0 || i == j) return false;
      ll x = i < 3 ? 0 : c[i - 3].x, y = i < 3 ? (i == 2 ? F48 : -F48) : c[i - 3].y;
      gx[i] += (I)m * x;
      gy[i] += (I)m * y;
      gx[j] -= (I)m * x;
      gy[j] -= (I)m * y;
      err += (I)m * 8;
    } else if (r.t == 1) {
      gx[0] -= (I)m * F48;
      gx[1] += (I)m * F48;
    } else {
      if (r.a < 0 || r.a >= (int)P.size()) return false;
      const PE& p = P[r.a];
      int k = r.t == 2 ? p.k : r.b;
      if (r.t == 3 && (k < 0 || k >= (int)p.f->s.size() || !p.before(k))) return false;
      const BSet& B = p.f->s[k];
      for (int q = 0; q < 3; q++) {
        I tx = B.tx[q], ty = B.ty[q];
        I x = ((I)p.r->C * tx - (I)p.r->Sn * ty) >> 48, y = ((I)p.r->C * ty + (I)p.r->Sn * tx) >> 48;
        int i = pos(r.t == 2 ? cid(r.a, B.i[q]) : r.p[q]);
        if (i < 0) return false;
        if (r.t == 2) {
          gx[i] += m * x;
          gy[i] += m * y;
        } else {
          gx[i] -= m * x;
          gy[i] -= m * y;
        }
      }
      err += (I)m * B.er;
      if (r.t == 2) {
        rhs += m * B.lo;
        strict = true;
      } else
        rhs -= m * B.hi;
    }
  }
  if (!strict) return false;
  rhs -= 2 * err;
  if (rhs <= 0) return false;
  int s = 0;
  while ((rhs >> s) > ((I)1 << 60)) s++;
  I R = rhs >> s;
  vector<I> sx(n + 1, 0), sy(n + 1, 0);
  for (int i = 0; i < n; i++) {
    sx[i + 1] = sx[i] + gx[i];
    sy[i + 1] = sy[i] + gy[i];
  }
  vector<pair<int, int>> od;
  for (auto& o : ord) {
    int a = pos(o.first), b = pos(o.second);
    if (a < 0 || b < 0 || a == b) return false;
    od.push_back({a, b});
  }
  auto test = [&](int i, int j, int k, bool f) {
    for (auto& o : od) {
      bool A = ((i <= o.first && o.first < j) || o.first == k) != f,
           B = ((i <= o.second && o.second < j) || o.second == k) != f;
      if (B && !A) return true;
    }
    I x = sx[j] - sx[i], y = sy[j] - sy[i];
    if (k >= 0) {
      x += gx[k];
      y += gy[k];
    }
    if (x < 0) x = -x;
    if (y < 0) y = -y;
    x = (x >> s) + 1;
    y = (y >> s) + 1;
    if (x >= R || y >= R) return false;
    return (UI)x * (UI)x + (UI)y * (UI)y < (UI)R * (UI)R;
  };
  int l = 3 + kr;
  for (int i = l; i < n; i++)
    for (int j = i + 1; j <= n; j++)
      if (!test(i, j, -1, false)) return false;
  for (int i = l; i <= n; i++)
    if (!test(i, n, 0, false)) return false;
  for (int j = 3; j <= l; j++)
    if (!test(3, j, 1, true)) return false;
  for (int i = 3; i < l; i++)
    for (int j = i + 1; j <= l; j++)
      if (!test(i, j, -1, true)) return false;
  return true;
}
// ---------------------------------------------------------------- search (floating point; nothing below needs to be
// trusted except the completeness of the tree in loop())
struct Col {
  int m;
  int c[3];
  D x[3], y[3];
  D b;
  Row r;
};
struct LP {
  vector<int> ids;
  int n = 0, kr = 0, kl = 0, nes = 0;
  vector<Blk> bl;
  vector<Col> col;
  vector<pair<Blk, P2>> act;
  vector<Row> ac;
  vector<D> w;
  D val = 0, res = 0;
  bool fine = true, ok = true;
  vector<P2> p;
  vector<D> F;
  vector<pair<int, int>> od;
};
static inline P2 dirof(int id, const Path& P) {
  if (id < 2) return {0, -1};
  if (id == 2) return {0, 1};
  id -= 3;
  return P[id / WS].r->u[id % WS];
}
static inline bool allowed(const LP& L, int i, int j, int k, bool f) {
  for (auto& o : L.od) {
    bool A = ((i <= o.first && o.first < j) || o.first == k) != f,
         B = ((i <= o.second && o.second < j) || o.second == k) != f;
    if (B && !A) return false;
  }
  return true;
}
void setup(LP& L, const Path& P, const vector<int>& es, const Ord& ord) {
  static thread_local vector<int> u;
  static thread_local vector<tuple<int, D, int>> t;
  u.clear();
  t.clear();
  for (int e : es)
    for (int i : P[e].s().i) u.push_back(cid(e, i));
  for (auto& o : ord) {
    if (o.first > 2) u.push_back(o.first);
    if (o.second > 2) u.push_back(o.second);
  }
  sort(u.begin(), u.end());
  u.erase(unique(u.begin(), u.end()), u.end());
  for (int i : u) {
    auto d = dirof(i, P);
    t.push_back({d[0] < 0, d[1] / d[0], i});
  }
  sort(t.begin(), t.end());
  L.ids = {0, 1, 2};
  L.kr = 0;
  for (auto& z : t) {
    L.ids.push_back(get<2>(z));
    L.kr += get<0>(z) == 0;
  }
  int n = L.n = L.ids.size();
  L.kl = n - 3 - L.kr;
  int l = 3 + L.kr;
  if (n > 600) {
    L.ok = false;
    return;
  }
  auto pos = [&](int id) {
    if (id < 3) return id;
    for (int i = 3; i < n; i++)
      if (L.ids[i] == id) return i;
    return -1;
  };
  L.od.clear();
  for (auto& o : ord) L.od.push_back({pos(o.first), pos(o.second)});
  L.bl.clear();
  auto add = [&](int i, int j, int k, bool f) {
    if (allowed(L, i, j, k, f)) L.bl.push_back({(short)i, (short)j, (short)k, f});
  };
  for (int i = l; i < n; i++)
    for (int j = i + 1; j <= n; j++) add(i, j, -1, false);
  for (int i = l; i <= n; i++) add(i, n, 0, false);
  for (int j = 3; j <= l; j++) add(3, j, 1, true);
  for (int i = 3; i < l; i++)
    for (int j = i + 1; j <= l; j++) add(i, j, -1, true);
  L.col.clear();
  {
    size_t z = 2 * n + 1 + es.size();
    L.col.reserve(z + 64);
  }
  static thread_local vector<int> ring;
  ring.clear();
  ring.push_back(0);
  ring.push_back(1);
  for (int i = 0; i < L.kr; i++) ring.push_back(3 + i);
  ring.push_back(2);
  for (int i = 0; i < L.kl; i++) ring.push_back(l + i);
  for (int s = 0; s < 2; s++)
    for (int q = 0; q < n; q++) {
      int i = ring[q], j = ring[(q + (s ? n - 1 : 1)) % n];
      auto d = dirof(L.ids[i], P);
      L.col.push_back({2, {i, j}, {d[0], -d[0]}, {d[1], -d[1]}, 0, {0, L.ids[i], L.ids[j], {0, 0, 0}}});
    }
  L.col.push_back({2, {0, 1}, {-1, 1}, {0, 0}, 0, {1, 0, 0, {0, 0, 0}}});
  L.nes = es.size();
  static thread_local vector<array<int, 3>> ci;
  ci.resize(es.size());
  for (size_t q = 0; q < es.size(); q++) {
    int e = es[q];
    const BSet& B = P[e].s();
    Col c;
    c.m = 3;
    for (int z = 0; z < 3; z++) {
      int i = pos(cid(e, B.i[z]));
      ci[q][z] = i;
      c.c[z] = i;
      auto& d = P[e].r->u[B.i[z]];
      c.x[z] = B.w[z] * d[0];
      c.y[z] = B.w[z] * d[1];
    }
    c.b = B.h;
    c.r = {2, e, 0, {0, 0, 0}};
    L.col.push_back(c);
  }
}
int posof(const LP& L, int id) {
  if (id < 3) return id;
  for (int i = 3; i < L.n; i++)
    if (L.ids[i] == id) return i;
  return -1;
}
// adds the row "set b is not too wide at rotation e" for three contacts (positions p)
int addweak(LP& L, const Path& P, int e, int b, const int* p) {
  const PE& q = P[e];
  if (!q.before(b)) return -1;
  const BSet& B = q.f->s[b];
  Col c;
  c.m = 3;
  c.r = {3, e, b, {L.ids[p[0]], L.ids[p[1]], L.ids[p[2]]}};
  for (int z = 0; z < 3; z++) {
    c.c[z] = p[z];
    auto& d = q.r->u[B.i[z]];
    c.x[z] = -B.w[z] * d[0];
    c.y[z] = -B.w[z] * d[1];
  }
  c.b = -B.h;
  L.col.push_back(c);
  return L.col.size() - 1;
}
int addrow3(LP& L, const Path& P, const Row& r) {
  int p[3];
  for (int z = 0; z < 3; z++) {
    p[z] = posof(L, r.p[z]);
    if (p[z] < 0) return -1;
  }
  return addweak(L, P, r.a, r.b, p);
}
typedef vector<pair<int, D>> SV;
static inline void gvec(const LP& L, const SV& w, D* gx, D* gy, D& r) {
  for (int i = 0; i < L.n; i++) gx[i] = gy[i] = 0;
  r = 0;
  for (auto& z : w) {
    const Col& c = L.col[z.first];
    r += z.second * c.b;
    for (int i = 0; i < c.m; i++) {
      gx[c.c[i]] += z.second * c.x[i];
      gy[c.c[i]] += z.second * c.y[i];
    }
  }
}
static inline D norms(const LP& L, const D* gx, const D* gy, array<D, 3>* out) {
  D sx[610], sy[610];
  sx[0] = sy[0] = 0;
  for (int i = 0; i < L.n; i++) {
    sx[i + 1] = sx[i] + gx[i];
    sy[i + 1] = sy[i] + gy[i];
  }
  D big = 0;
  int M = L.bl.size();
  for (int c = 0; c < M; c++) {
    auto& b = L.bl[c];
    D x = sx[b.j] - sx[b.i], y = sy[b.j] - sy[b.i];
    if (b.k >= 0) {
      x += gx[b.k];
      y += gy[b.k];
    }
    D q = x * x + y * y;
    big = max(big, q);
    if (out) out[c] = {x, y, q};
  }
  return sqrt(big);
}
D score(const LP& L, const SV& w) {
  D gx[610], gy[610], r;
  gvec(L, w, gx, gy, r);
  if (r <= 0) return 0;
  D v = norms(L, gx, gy, 0);
  return v > 0 ? r / v : 0;
}
struct Cut {
  Blk b;
  D ux, uy;
  int real;
};
struct Tab {
  int NT, N, m, st, ndrop;
  vector<D> T, d, rhs;
  vector<int> nb, bs, pos, used;
  vector<Cut> cut;
  static constexpr int ABS = INT_MIN;
  void init(int n) {
    NT = n;
    N = 0;
    m = 0;
    ndrop = 0;
    st = (n + 7) & ~7;
    rhs.clear();
    d.assign(st, 0);
    nb.clear();
    pos.assign(n, ABS);
    bs.clear();
    cut.clear();
    used.clear();
  }
  D* row(int i) { return &T[(size_t)i * st]; }
  void setpos(int v, int p) {
    if (v < NT) pos[v] = p;
  }
  template <class FN>
  void addcol(int j, D b, FN coef) {
    int c = N++;
    nb.push_back(j);
    used.push_back(j);
    pos[j] = c;
    D dn = b;
    for (int r = 0; r < m; r++) row(r)[c] = bs[r] >= NT ? coef(cut[bs[r] - NT]) : 0;
    for (int k = 0; k < c; k++)
      if (nb[k] >= NT) {
        D a = coef(cut[nb[k] - NT]);
        if (a == 0) continue;
        dn += a * d[k];
        for (int r = 0; r < m; r++) row(r)[c] += a * row(r)[k];
      }
    d[c] = dn;
  }
  template <class FN>
  void addrow(FN coef, D h, const Cut& q) {
    if ((size_t)(m + 1) * st > T.size()) T.resize((size_t)(m + 17) * st * 3 / 2);
    D* t = row(m);
    for (int j = 0; j < N; j++) t[j] = 0;
    for (int j : used) {
      int p = pos[j];
      D a = coef(j, q);
      if (a == 0) continue;
      if (p >= 0)
        t[p] += a;
      else {
        const D* u = row(-1 - p);
        for (int k = 0; k < N; k++) t[k] -= a * u[k];
        h -= a * rhs[-1 - p];
      }
    }
    bs.push_back(NT + (int)cut.size());
    cut.push_back(q);
    rhs.push_back(h);
    m++;
  }
  void drop(int i) {
    int l = m - 1;
    if (i != l) {
      memcpy(row(i), row(l), sizeof(D) * N);
      bs[i] = bs[l];
      rhs[i] = rhs[l];
      setpos(bs[i], -1 - i);
    }
    bs.pop_back();
    rhs.pop_back();
    m--;
  }
  void pivot(int r, int c) {
    D* __restrict q = row(r);
    D ip = 1 / q[c];
    for (int j = 0; j < N; j++) q[j] *= ip;
    rhs[r] *= ip;
    q[c] = ip;
    D h = rhs[r];
    for (int i = 0; i < m; i++)
      if (i != r) {
        D* __restrict t = row(i);
        D f = t[c];
        if (f == 0) continue;
        t[c] = 0;
        for (int j = 0; j < N; j++) t[j] -= f * q[j];
        rhs[i] -= f * h;
      }
    D f = d[c];
    d[c] = 0;
    D* __restrict e = d.data();
    for (int j = 0; j < N; j++) e[j] -= f * q[j];
    int v = nb[c];
    nb[c] = bs[r];
    bs[r] = v;
    setpos(nb[c], c);
    setpos(v, -1 - r);
  }
  bool primal() {
    for (int it = 0; it < 3000; it++) {
      int c = -1;
      D b = 1e-10;
      if (it < 800) {
        for (int j = 0; j < N; j++)
          if (d[j] > b) {
            b = d[j];
            c = j;
          }
      } else {
        int bv = INT_MAX;
        for (int j = 0; j < N; j++)
          if (d[j] > 1e-9 && nb[j] < bv) {
            bv = nb[j];
            c = j;
          }
      }
      if (c < 0) return true;
      int r = -1;
      D lim = 1e300, pv = 1e-8;
      for (int i = 0; i < m; i++) {
        D a = row(i)[c];
        if (a > 1e-8) lim = min(lim, (max(0., rhs[i]) + 1e-10) / a);
      }
      for (int i = 0; i < m; i++) {
        D a = row(i)[c];
        if (a > pv && max(0., rhs[i]) / a <= lim) {
          r = i;
          pv = a;
        }
      }
      if (r < 0) return false;
      pivot(r, c);
    }
    return false;
  }
  bool dual() {
    for (int it = 0; it < 3000; it++) {
      int r = -1;
      D b = -1e-10;
      for (int i = 0; i < m; i++)
        if (rhs[i] < b) {
          b = rhs[i];
          r = i;
        }
      if (r < 0) return true;
      const D* q = row(r);
      int c = -1;
      D lim = 1e300, pv = 1e-8;
      for (int j = 0; j < N; j++)
        if (q[j] < -1e-8) lim = min(lim, (max(0., -d[j]) + 1e-10) / (-q[j]));
      for (int j = 0; j < N; j++)
        if (-q[j] > pv && max(0., -d[j]) / (-q[j]) <= lim) {
          c = j;
          pv = -q[j];
        }
      if (c < 0) {
        if (rhs[r] > -1e-7) {
          rhs[r] = 0;
          continue;
        }
        if (bs[r] > NT && ndrop < 12) {
          ndrop++;
          drop(r);
          continue;
        }
        return false;
      }
      pivot(r, c);
    }
    return false;
  }
};
thread_local Tab TB;
bool curve_ok(const LP& L) {
  for (auto& c : L.col) {
    D s = 0;
    for (int i = 0; i < c.m; i++) s += L.p[c.c[i]][0] * c.x[i] + L.p[c.c[i]][1] * c.y[i];
    if (!(s >= c.b - 1e-6)) return false;
  }
  return true;
}
void solve1(LP& L, const Path& P, const vector<int>& es, const LP* par, int full) {
  nlp++;
  L.val = 0;
  if (!L.ok) return;
  int M = L.bl.size(), n = L.n, o = 2 * n + 1, l = 3 + L.kr, NF = o + L.nes, N = NF + 700;
  L.col.resize(NF);
  Tab& T = TB;
  T.init(N);
  unsigned h = 12345 + full * 7919, h2 = 777 + full * 104729;
  auto pert = [&]() {
    h = h * 1103515245 + 12345;
    return 1 + 1e-9 * ((h >> 16) & 1023) / 1024.;
  };
  auto coef = [&](int j, const Cut& k) -> D {
    if (!k.real) return 1e-4;
    const Col& q = L.col[j];
    D x = 0, y = 0;
    for (int i = 0; i < q.m; i++) {
      int c = q.c[i];
      if ((k.b.i <= c && c < k.b.j) || c == k.b.k) {
        x += q.x[i];
        y += q.y[i];
      }
    }
    return k.ux * x + k.uy * y;
  };
  auto addc = [&](int j) {
    h2 = h2 * 1103515245 + 12345;
    T.addcol(j, L.col[j].b - 1e-8 * (1 + ((h2 >> 16) & 1023) / 512.), [&](const Cut& k) { return coef(j, k); });
  };
  auto cut = [&](const Blk& b, D ux, D uy) { T.addrow(coef, pert(), Cut{b, ux, uy, 1}); };
  bool seeded = par && par->act.size() > 2;
  static thread_local vector<int> mp;
  static thread_local vector<char> cm;
  for (int j = o; j < o + L.nes; j++) addc(j);
  if (seeded) {
    mp.assign(par->n, -1);
    cm.assign(n, 0);
    {
      int j = 3;
      for (int i = 0; i < 3; i++) {
        mp[i] = i;
        cm[i] = 1;
      }
      static thread_local vector<pair<int, int>> sp;
      sp.clear();
      for (int i = 3; i < n; i++) sp.push_back({L.ids[i], i});
      sort(sp.begin(), sp.end());
      (void)j;
      for (int i = 3; i < par->n; i++) {
        auto it = lower_bound(sp.begin(), sp.end(), make_pair(par->ids[i], -1));
        if (it != sp.end() && it->first == par->ids[i]) {
          mp[i] = it->second;
          cm[it->second] = 1;
        }
      }
    }
    for (int j = 0; j < o; j++) {
      const Col& q = L.col[j];
      if (q.r.t == 1) {
        addc(j);
        continue;
      }
      if (!cm[q.c[0]] || !cm[q.c[1]]) {
        addc(j);
        continue;
      }
      for (auto& k : par->ac)
        if (k.t == 0 && k.a == q.r.a && k.b == q.r.b) {
          addc(j);
          break;
        }
    }
    for (auto& k : par->ac)
      if (k.t == 3) {
        int j = addrow3(L, P, k);
        if (j >= 0) addc(j);
      }
  } else {
    for (int j = 0; j < o; j++) addc(j);
  }
  T.addrow(coef, 1, Cut{{0, 0, -1, false}, 0, 0, 0});
  if (seeded) {
    int pl = 3 + par->kr;
    for (auto& z : par->act) {
      const Blk& b = z.first;
      bool left = !b.f;
      int s0 = left ? pl : 3, s1 = left ? par->n : pl, c0 = left ? l : 3, c1 = left ? n : l;
      int A = -1, B = -1, P0 = c0 - 1, Q0 = c1;
      for (int i = s0; i < s1; i++) {
        if (mp[i] < 0) continue;
        if (i < b.i)
          P0 = mp[i];
        else if (i < b.j) {
          if (A < 0) A = mp[i];
          B = mp[i];
        } else {
          Q0 = mp[i];
          break;
        }
      }
      int i0, i1, j0, j1;
      if (b.k == 0) {
        i0 = P0 + 1;
        i1 = A < 0 ? n : A;
        j0 = j1 = n;
      } else if (b.k == 1) {
        i0 = i1 = 3;
        j0 = B < 0 ? 3 : B + 1;
        j1 = Q0;
      } else {
        if (A < 0) continue;
        i0 = P0 + 1;
        i1 = A;
        j0 = B + 1;
        j1 = Q0;
      }
      for (int i = i0; i <= i1; i++)
        for (int j = j0; j <= j1; j++)
          if (allowed(L, i, j, b.k, b.f)) cut({(short)i, (short)j, b.k, b.f}, z.second[0], z.second[1]);
    }
  } else
    for (int c = 0; c < M; c++)
      for (int s = 0; s < 4; s++) cut(L.bl[c], s < 2 ? (s ? -1 : 1) : 0, s < 2 ? 0 : (s & 1 ? -1 : 1));
  static thread_local SV w, best;
  static thread_local vector<array<D, 3>> nv;
  static thread_local vector<pair<D, int>> od;
  nv.resize(M);
  best.clear();
  D bv = 0;
  bool ok = T.primal();
  D res = 0, gx[610], gy[610], px[610], py[610];
  int KADD = max(20, n / 3);
  for (int it = 0; it < 200 && ok; it++) {
    w.clear();
    for (int i = 0; i < T.m; i++)
      if (T.bs[i] < N) {
        D z = T.rhs[i];
        if (z > 0) w.push_back({T.bs[i], z});
      }
    gvec(L, w, gx, gy, res);
    D v = norms(L, gx, gy, nv.data());
    D sc = v > 0 ? res / v : 0;
    if (sc > bv) {
      bv = sc;
      best = w;
      for (auto& z : best) z.second /= v;
    }
    if (bv > TARGET || v <= 0) break;
    bool conv = v < 1 + 3e-9 || (res < TARGET - 1e-7 && v < 1 + 1e-7);
    if (conv || res < TARGET - 1e-7) {
      for (int i = 0; i < n; i++) px[i] = py[i] = 0;
      for (int c = 0; c < T.N; c++) {
        int s = T.nb[c] - N;
        if (s <= 0) continue;
        auto& k = T.cut[s];
        D z = -T.d[c];
        if (z <= 0) continue;
        for (int i = k.b.i; i < k.b.j; i++) {
          px[i] += z * k.ux;
          py[i] += z * k.uy;
        }
        if (k.b.k >= 0) {
          px[k.b.k] += z * k.ux;
          py[k.b.k] += z * k.uy;
        }
      }
      od.clear();
      for (int j = 0; j < NF; j++)
        if (T.pos[j] == Tab::ABS) {
          const Col& q = L.col[j];
          D s = q.b;
          for (int i = 0; i < q.m; i++) s -= px[q.c[i]] * q.x[i] + py[q.c[i]] * q.y[i];
          if (s > 1e-7) od.push_back({-s, j});
        }
      if (od.empty() && (int)L.col.size() + NADD < N) {  // sets that are too wide for the present curve
        static thread_local vector<tuple<D, int, int, array<int, 3>>> nw;
        nw.clear();
        for (int e = 0; e < (int)P.size(); e++) {
          static thread_local D val[WS];
          static thread_local int who[WS];
          auto& u = P[e].r->u;
          for (int z : P[e].f->sides) {
            val[z] = -1e300;
            for (int i = 0; i < n; i++) {
              D t = px[i] * u[z][0] + py[i] * u[z][1];
              if (t > val[z]) {
                val[z] = t;
                who[z] = i;
              }
            }
          }
          for (int b = 0; b < (int)P[e].f->s.size(); b++) {
            if (!P[e].before(b)) continue;
            auto& B = P[e].f->s[b];
            auto& g = B.i;
            D v = (B.w[0] * val[g[0]] + B.w[1] * val[g[1]] + B.w[2] * val[g[2]]) / B.h - 1;
            if (v > 1e-7) nw.push_back({-v, e, b, {who[g[0]], who[g[1]], who[g[2]]}});
          }
        }
        if (nw.size()) {
          if ((int)nw.size() > NADD) {
            nth_element(nw.begin(), nw.begin() + NADD, nw.end());
            nw.resize(NADD);
          }
          for (auto& z : nw) {
            int j = addweak(L, P, get<1>(z), get<2>(z), get<3>(z).data());
            if (j >= 0) addc(j), nadd++;
          }
          ok = T.primal();
          continue;
        }
      }
      if (od.size()) {
        if (od.size() > 12) {
          nth_element(od.begin(), od.begin() + 12, od.end());
          od.resize(12);
        }
        for (auto& z : od) addc(z.second);
        ok = T.primal();
        continue;
      }
      if (conv) break;
    }
    od.clear();
    for (int c = 0; c < M; c++)
      if (nv[c][2] > 1 + 2e-9) od.push_back({-nv[c][2], c});
    if (od.empty()) break;
    if ((int)od.size() > KADD) {
      nth_element(od.begin(), od.begin() + KADD, od.end());
      od.resize(KADD);
    }
    if (T.m > 40)
      for (int i = T.m - 1; i >= 1; i--)
        if (T.bs[i] > N && T.rhs[i] > .03) T.drop(i);
    for (auto& z : od) {
      int c = z.second;
      D q = sqrt(nv[c][2]);
      cut(L.bl[c], nv[c][0] / q, nv[c][1] / q);
    }
    ok = T.dual();
  }
  L.val = bv;
  L.res = res;
  L.w.assign(L.col.size(), 0);
  for (auto& z : best) L.w[z.first] = z.second;
  L.fine = ok;
  L.act.clear();
  L.ac.clear();
  if (bv <= TARGET) {
    for (int i = 0; i < T.m; i++) {
      int j = T.bs[i];
      if (j < N && L.col[j].r.t != 1 && L.col[j].r.t != 2) L.ac.push_back(L.col[j].r);
    }
    L.p.assign(n, {0, 0});
    L.F.assign((size_t)n * n, 0);
    static thread_local vector<char> V;
    V.resize(n);
    for (int c = 0; c < T.N; c++) {
      int s = T.nb[c] - N;
      if (s <= 0) continue;
      auto& k = T.cut[s];
      L.act.push_back({k.b, {k.ux, k.uy}});
      D z = -T.d[c];
      if (z <= 3e-8) continue;
      for (int i = 0; i < n; i++) {
        bool in = (k.b.i <= i && i < k.b.j) || i == k.b.k;
        if (in) {
          L.p[i][0] += z * k.ux;
          L.p[i][1] += z * k.uy;
        }
        V[i] = in != k.b.f;
      }
      for (int i = 0; i < n; i++)
        if (V[i])
          for (int j = 0; j < n; j++)
            if (!V[j]) L.F[(size_t)i * n + j] += z;
    }
  }
}
bool good(const LP& L) { return !L.ok || L.val > TARGET || (L.fine && L.res > L.val - 1e-7 && curve_ok(L)); }
void solve(LP& L, const Path& P, const vector<int>& es, const LP* par = nullptr) {
  solve1(L, P, es, par, 0);
  if (good(L)) return;
  if (par) {
    nredo++;
    solve1(L, P, es, nullptr, 0);
    if (good(L)) return;
  }
  for (int f = 1; f < 4; f++) {
    nre2++;
    solve1(L, P, es, nullptr, f);
    if (good(L)) return;
  }
  nfail++;
}
vector<P2> hull(vector<P2> v) {
  sort(v.begin(), v.end());
  v.erase(unique(v.begin(), v.end(),
                 [](const P2& a, const P2& b) { return fabs(a[0] - b[0]) < 1e-10 && fabs(a[1] - b[1]) < 1e-10; }),
          v.end());
  int n = v.size();
  if (n < 3) return v;
  vector<P2> h(2 * n);
  int k = 0;
  auto t = [&](const P2& a, const P2& b, const P2& c) {
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]);
  };
  for (int i = 0; i < n; i++) {
    while (k > 1 && t(h[k - 2], h[k - 1], v[i]) <= 1e-15) k--;
    h[k++] = v[i];
  }
  for (int i = n - 2, l = k + 1; i >= 0; i--) {
    while (k >= l && t(h[k - 2], h[k - 1], v[i]) <= 1e-15) k--;
    h[k++] = v[i];
  }
  h.resize(k - 1);
  return h;
}
static thread_local D ROOM = 0;                 // room at the best rotation
static thread_local vector<pair<ll, ll>> CAND;  // rotations with room, best first
bool newrot(const LP& L, const Path& P, ll& A, ll& B) {
  CAND.clear();
  vector<P2> z = hull(L.p);
  int m = z.size();
  if (m == 0) return false;
  vector<P2> M;
  vector<pair<D, P2>> ed;
  for (auto& B : ALL->s) {
    ed.clear();
    P2 s = {0, 0};
    for (int t = 0; t < 3; t++) {
      D x = N0[B.i[t]][0] * B.w[t] / B.h, y = N0[B.i[t]][1] * B.w[t] / B.h;
      static thread_local vector<P2> q;
      q.resize(m);
      int lo = 0;
      for (int i = 0; i < m; i++) {
        q[i] = {x * z[i][0] + y * z[i][1], -y * z[i][0] + x * z[i][1]};
        if (q[i][1] < q[lo][1] || (q[i][1] == q[lo][1] && q[i][0] < q[lo][0])) lo = i;
      }
      s[0] += q[lo][0];
      s[1] += q[lo][1];
      for (int i = 0; i < m; i++) {
        P2 a = q[(lo + i) % m], b = q[(lo + i + 1) % m];
        P2 e = {b[0] - a[0], b[1] - a[1]};
        if (fabs(e[0]) + fabs(e[1]) > 1e-14) {
          D g = atan2(e[1], e[0]);
          if (g < 0) g += 2 * 3.14159265358979323846;
          ed.push_back({g, e});
        }
      }
    }
    sort(ed.begin(), ed.end(), [](const pair<D, P2>& a, const pair<D, P2>& b) { return a.first < b.first; });
    M.push_back(s);
    for (auto& e : ed) {
      s[0] += e.second[0];
      s[1] += e.second[1];
      M.push_back(s);
    }
  }
  vector<P2> H = hull(M);
  int h = H.size();
  if (h < 3) return false;
  vector<pair<D, D>> f;
  for (int i = 0; i < h; i++) {
    P2 a = H[i], b = H[(i + 1) % h];
    D x = b[1] - a[1], y = a[0] - b[0], l = hypot(x, y);
    if (l < 1e-13) continue;
    f.push_back({(x * a[0] + y * a[1]) / l, atan2(y, x)});
  }
  sort(f.begin(), f.end());
  ROOM = f.size() ? 1 - f[0].first : 0;
  vector<D> seen;
  for (size_t i = 0; i < f.size() && (int)CAND.size() < KR && i < 200; i++) {
    if (f[i].first > 1 - 1e-8 || (CAND.size() && 1 - f[i].first < RM * ROOM)) break;
    D t = tan(f[i].second / 2);
    if (fabs(t) > 1e6) continue;
    ll b = fabs(t) > 30 ? 1000 : 100000, a = llround(t * b), g = gcd(llabs(a), b);
    a /= g;
    b /= g;
    bool dup = false;
    for (auto& e : P) dup |= e.r->a == a && e.r->b == b;
    for (D q : seen) {
      D w = fabs(q - f[i].second);
      dup |= min(w, 6.283185307179586 - w) < SEP;
    }
    if (!dup) {
      seen.push_back(f[i].second);
      CAND.push_back({a, b});
    }
  }
  if (CAND.empty()) return false;
  A = CAND[0].first;
  B = CAND[0].second;
  return true;
}
// how much the order of visiting two contacts is mixed in the present solution, and the two that are mixed most
D conflict(const LP& L, int& u, int& v) {
  int n = L.n;
  D b = 0;
  u = v = 0;
  for (int i = 0; i < n; i++)
    for (int j = 0; j < i; j++) {
      D x = min(L.F[(size_t)i * n + j], L.F[(size_t)j * n + i]);
      if (x <= b) continue;
      x = min(x, .5 * hypot(L.p[i][0] - L.p[j][0], L.p[i][1] - L.p[j][1]));
      if (x > b) {
        b = x;
        u = i;
        v = j;
      }
    }
  return b;
}
void upm(atomic<ll>& a, ll v) {
  ll o = a;
  while (v > o && !a.compare_exchange_weak(o, v));
}
void bad(const char* w, const LP& L, const vector<int>& es, const Ord& ord, int dep) {
  if (nbad++ < 20)
    fprintf(stderr, "stuck %s val %.9f depth %d rotations %zu order %zu n %d\n", w, L.val, dep, es.size(), ord.size(),
            L.n);
}
struct Part {
  atomic<ll> open{0}, cases{0}, rot{0}, cmp{0}, need{0};
  atomic<uint64_t> sum{0};
};
Part PT[1100];
FILE* LOGF = nullptr;
mutex LM;
vector<char> SKIP;
void partdone(int j) {
  lock_guard<mutex> l(LM);
  if (LOGF) {
    fprintf(LOGF, "branch %d cases %lld rotations %lld comparisons %lld need %lld sum %llu stuck %lld\n", j,
            (ll)PT[j].cases, (ll)PT[j].rot, (ll)PT[j].cmp, (ll)PT[j].need, (unsigned long long)PT[j].sum, (ll)nbad);
    fflush(LOGF);
  }
}
#include "second.cpp"
bool SEC = getenv("SECOND") != nullptr;
bool second_ok(const Path& P, const vector<int>& es, const Ord& ord, const vector<pair<Row, ll>>& w) {
  static thread_local vector<second::Step> p;
  static thread_local vector<second::RowIn> r;
  p.clear();
  r.clear();
  for (auto& e : P) p.push_back({e.r->a, e.r->b, e.f->mask, e.k, e.o->data()});
  for (auto& z : w) {
    second::RowIn q{z.first.t, z.first.a, z.first.b, {z.first.p[0], z.first.p[1], z.first.p[2]}, z.second};
    r.push_back(q);
  }
  return second::check(p, es, ord, r);
}
typedef vector<pair<Row, ll>> Rows;
// ---------------------------------------------------------------- the tree, kept only when it is written for Lean
struct Node {
  char t = 0;       // l: final case, r: rotation, o: comparison
  string text;      // final case
  ll a = 0, b = 0;  // rotation
  const Fam* f = nullptr;
  vector<short> order;  // the sets in their order at this rotation, one child for each
  int u = 0, v = 0;     // comparison: two contacts
  vector<Node*> c;
};
static string dec(I x) {
  if (x == 0) return "0";
  string s;
  bool m = x < 0;
  if (m) x = -x;
  while (x > 0) {
    s += char('0' + (int)(x % 10));
    x /= 10;
  }
  if (m) s += '-';
  reverse(s.begin(), s.end());
  return s;
}
static string small(I x) {
  string s = dec(x);
  size_t k = 0;
  while (k < s.size() && s[s.size() - 1 - k] == '0') k++;
  if (k < 3 || k == s.size()) return s;
  return s.substr(0, s.size() - k) + "e" + to_string(k);
}
static void chr1(string& t, int i) {
  if (i < 0 || i > 127) abort();
  if (i < 79)
    t += char(48 + i);
  else {
    t += '!';
    t += char(i - 31);
  }
}
struct Turn3 {
  ll c, s, r;
};
Turn3 turn3(const Rot& R) {
  I c = (I)R.b * R.b - (I)R.a * R.a, s = (I)2 * R.a * R.b, r = (I)R.a * R.a + (I)R.b * R.b;
  ll g = gcd(gcd((ll)(c < 0 ? -c : c), (ll)(s < 0 ? -s : s)), (ll)r);
  return {(ll)c / g, (ll)s / g, (ll)r / g};
}
// place of a contact on the path: rotations to go back, side in the chosen set
void labelref(string& t, int id, const Path& P) {
  if (id < 3) {
    chr1(t, 78);
    chr1(t, id);
    return;
  }
  int e = (id - 3) / WS, i = (id - 3) % WS, w = -1;
  for (int z = 0; z < 3; z++)
    if (P[e].s().i[z] == i) w = z;
  if (w < 0) abort();
  chr1(t, (int)P.size() - 1 - e);
  chr1(t, w);
}
atomic<ll> nlean{0}, ncon{0};
// one final case in the form that the Lean checker reads. The weights get as few digits as possible.
string leanleaf(const LP& L, const Path& P, const Ord& ord, const Rows& rows) {
  int n = L.n, r = L.kr, LP_ = P.size();
  auto nw = [&](int c) { return c < 2 ? c : c == 2 ? r + 2 : c < 3 + r ? c - 1 : c; };
  auto at = [&](int id) {
    if (id < 3) return nw(id);
    for (int i = 3; i < n; i++)
      if (L.ids[i] == id) return nw(i);
    abort();
  };
  vector<array<I, 2>> A(n);  // whole-number direction of every contact
  vector<int> ids(n);
  auto dir = [&](int e, int set, int z) {
    Turn3 t = turn3(*P[e].r);
    const BSet& B = P[e].f->s[set];
    int i = B.i[z];
    I x = (I)B.z[z] * (NX[i] / LF[i]), y = (I)B.z[z] * (NY[i] / LF[i]);
    return array<I, 2>{t.c * x - t.s * y, t.s * x + t.c * y};
  };
  auto unit = [&](int e, int set, int z) {  // length of that direction, as a multiple of the turned normal n
    Turn3 t = turn3(*P[e].r);
    const BSet& B = P[e].f->s[set];
    return (long double)t.r * B.z[z] * 10000 / LF[B.i[z]];
  };
  vector<long double> U(n, 1);
  for (int c = 0; c < n; c++) {
    int id = L.ids[c], k = nw(c);
    ids[k] = id;
    if (id < 3) {
      A[k] = {0, id == 0 ? -1 : id == 1 ? -2 : 1};
      U[k] = id == 1 ? 2 : 1;
    } else {
      int e = (id - 3) / WS, i = (id - 3) % WS, z = 0;
      while (P[e].s().i[z] != i) z++;
      A[k] = dir(e, P[e].k, z);
      U[k] = unit(e, P[e].k, z);
    }
  }
  struct R3 {
    int e, k, z[3];
    long double w;
    array<I, 2> f[3];
    I rg;
  };
  struct R2 {
    int i, j;
    long double w;
  };
  vector<R2> sup;
  vector<R3> row;
  long double flo = 0, low = 1e300;
  for (auto& q : rows) {
    const Row& o = q.first;
    long double w = q.second;
    if (o.t == 0) {
      int i = at(o.a), j = at(o.b);
      sup.push_back({i, j, w / U[i]});
      low = min(low, w / U[i]);
    } else if (o.t == 1) {
      flo += w;
      low = min(low, w);
    } else {
      R3 x;
      int set = o.t == 2 ? P[o.a].k : o.b;
      x.e = LP_ - 1 - o.a;
      x.k = o.t == 2 ? 0 : set + 1;
      for (int z = 0; z < 3; z++) {
        x.z[z] = at(o.t == 2 ? cid(o.a, P[o.a].s().i[z]) : o.p[z]);
        x.f[z] = dir(o.a, set, z);
      }
      x.w = w * P[o.a].f->s[set].w[2] / unit(o.a, set, 2);
      x.rg = (I)turn3(*P[o.a].r).r * P[o.a].f->s[set].g;
      low = min(low, x.w);
      row.push_back(x);
    }
  }
  stable_sort(row.begin(), row.end(), [](const R3& a, const R3& b) { return a.e != b.e ? a.e < b.e : a.k < b.k; });
  vector<pair<int, int>> cand, od;
  vector<int> cq;
  for (int q = 0; q < (int)ord.size(); q++) {
    int a = -1, b = -1;
    for (int k = 0; k < n; k++) {
      if (ids[k] == ord[q].first) a = k;
      if (ids[k] == ord[q].second) b = k;
    }
    if (a >= 0 && b >= 0) {
      cand.push_back({a, b});
      cq.push_back((int)ord.size() - 1 - q);
    }
  }
  auto size = [](const array<I, 2>& v) { return (v[0] < 0 ? -v[0] : v[0]) + (v[1] < 0 ? -v[1] : v[1]); };
  static const int bits[] = {6, 8, 10, 12, 16, 20, 24, 30, -6, -3, 0};  // the last three: the largest numbers allowed
  static const int digs[] = {3, 4, 5, 6, 8, 12, 60};
  long double all = 2 * flo;
  for (auto& q : sup) all += 2 * q.w * (long double)size(A[q.i]);
  for (auto& q : row)
    for (int z = 0; z < 3; z++) all += q.w * (long double)size(q.f[z]);
  for (int b : bits)
    for (int dg : digs) {
      long double most = 4.6e33L / all, p2 = ldexp(1., b), Sc = b > 0 ? p2 / low : most * p2;
      if (Sc > most || (b <= 0 && dg < 60)) continue;
      auto R = [&](long double x) { return (I)(x * Sc + 0.5L); };  // x is not negative
      auto few = [&](long double y) {
        I x = R(y), p = 1;
        int k = max((int)dec(x).size() - dg, 0);
        for (int i = 0; i < k; i++) p *= 10;
        return (x + p / 2) / p * p;
      };
      vector<array<I, 2>> X(n, {0, 0});
      I rhs = 0, F = few(flo), total = 2 * F;
      vector<I> sw, rw;
      bool big = false;
      auto add = [&](int i, I w, const array<I, 2>& v) {
        X[i][0] += w * v[0];
        X[i][1] += w * v[1];
        total += (w < 0 ? -w : w) * size(v);
        if ((long double)(w < 0 ? -w : w) * (long double)size(v) > 5e33L || total >= ((I)1 << 112)) big = true;
      };
      for (auto& q : sup) {
        I w = few(q.w);
        sw.push_back(w);
        add(q.i, w, A[q.i]);
        add(q.j, -w, A[q.i]);
      }
      X[1][0] += F;
      X[0][0] -= F;
      for (auto& q : row) {
        I w = few(q.w);
        rw.push_back(w);
        for (int z = 0; z < 3; z++) add(q.z[z], q.k ? -w : w, q.f[z]);
        rhs += (q.k ? -w : w) * q.rg;
      }
      if (big || rhs <= 0) continue;
      vector<array<I, 2>> Su(n + 1, {0, 0});
      for (int i = 0; i < n; i++) Su[i + 1] = {Su[i][0] + X[i][0], Su[i][1] + X[i][1]};
      if (Su[n][0] != 0 || Su[n][1] != 0) abort();
      long double lim = (long double)rhs * (1 - 1e-14L) / (long double)LD;
      vector<int> used;  // numbers in cand
      vector<pair<int, vector<int>>> fs;
      bool ok = true;
      for (int i = 1; i <= n && ok; i++) {
        bool co = i <= r + 2;
        int lo = i == 1 ? 2 : i + 1, hi = i == 1 ? n : co ? r + 2 : n;
        vector<int> left;
        for (int j = lo; j <= hi; j++) {
          long double dx = Su[i][0] - Su[j][0], dy = Su[i][1] - Su[j][1];
          if (dx * dx + dy * dy >= lim * lim) left.push_back(j);
        }
        auto ex = [&](int j, const pair<int, int>& o) {
          bool a = i <= o.first && o.first < j, b = i <= o.second && o.second < j;
          return co ? a && !b : b && !a;
        };
        vector<int> f;
        while (left.size() && ok) {
          int best = -1, bn = 0;
          for (int y = 0; y < (int)used.size(); y++) {
            int c = 0;
            for (int j : left) c += ex(j, cand[used[y]]);
            if (c > bn) bn = c, best = y;
          }
          if (best < 0) {
            int bc = -1;
            for (int y = 0; y < (int)cand.size(); y++) {
              int c = 0;
              for (int j : left) c += ex(j, cand[y]);
              if (c > bn) bn = c, bc = y;
            }
            if (bc < 0 || used.size() >= 15) {
              ok = false;
              break;
            }
            used.push_back(bc);
            best = used.size() - 1;
          }
          f.push_back(best);
          vector<int> l2;
          for (int j : left)
            if (!ex(j, cand[used[best]])) l2.push_back(j);
          left = l2;
          if (f.size() > 7) ok = false;
        }
        if (f.size()) fs.push_back({i, f});
      }
      if (!ok) continue;
      // contacts without a force and without a comparison are left out
      vector<char> on(n, 0);
      on[0] = on[1] = on[r + 2] = 1;
      for (size_t y = 0; y < sup.size(); y++)
        if (sw[y] > 0) on[sup[y].i] = on[sup[y].j] = 1;
      for (size_t y = 0; y < row.size(); y++)
        if (rw[y] > 0)
          for (int z = 0; z < 3; z++) on[row[y].z[z]] = 1;
      for (int y : used) on[cand[y].first] = on[cand[y].second] = 1;
      vector<int> to(n + 1, -1);
      int nn = 0, r1 = 0;
      for (int i = 0; i < n; i++)
        if (on[i]) {
          to[i] = nn++;
          r1 += i >= 2 && i < r + 2;
        }
      if (nn > MOST) continue;
      string t = "L";
      chr1(t, r1);
      chr1(t, nn - r1 - 3);
      for (int z = 2; z < 2 + r; z++)
        if (on[z]) labelref(t, ids[z], P);
      for (int z = r + 3; z < n; z++)
        if (on[z]) labelref(t, ids[z], P);
      string w;
      int m = 0;
      for (I x : sw) m += x > 0;
      chr1(t, m);
      for (size_t y = 0; y < sup.size(); y++)
        if (sw[y] > 0) {
          chr1(t, to[sup[y].i]);
          chr1(t, to[sup[y].j]);
          w += " " + small(sw[y]);
        }
      w += " " + small(F);
      m = 0;
      for (I x : rw) m += x > 0;
      chr1(t, m);
      int last = 0;
      for (size_t y = 0; y < row.size(); y++)
        if (rw[y] > 0) {
          chr1(t, row[y].e - last);
          chr1(t, row[y].k);
          for (int z = 0; z < 3; z++) chr1(t, to[row[y].z[z]]);
          w += " " + small(rw[y]);
          last = row[y].e;
        }
      chr1(t, used.size());
      for (int y : used) {
        chr1(t, to[cand[y].first]);
        chr1(t, to[cand[y].second]);
        chr1(t, cq[y]);
      }
      // sum i stands before contact i. When contacts are left out, sums that are equal become one.
      vector<pair<int, vector<int>>> fs2;
      for (auto& f : fs) {
        if (f.first < n && !on[f.first]) continue;
        fs2.push_back({f.first == n ? nn : to[f.first], f.second});
      }
      chr1(t, fs2.size());
      for (auto& f : fs2) {
        chr1(t, nn - f.first);
        chr1(t, f.second.size());
        for (int y : f.second) chr1(t, y);
      }
      nlean++;
      ncon += nn;
      return t + w;
    }
  return "";
}
void getrows(const LP& L, const SV* sp, Rows& w) {
  w.clear();
  auto put = [&](int j, D v) {
    ll m = llround(v * 1099511627776.);
    if (m > 0) w.push_back({L.col[j].r, m});
  };
  if (sp)
    for (auto& z : *sp) put(z.first, z.second);
  else
    for (size_t j = 0; j < L.w.size(); j++)
      if (L.w[j] > 1e-11) put(j, L.w[j]);
}
// number of contacts that a final case uses
int contacts(const Path& P, const Ord& ord, const Rows& w) {
  static thread_local vector<int> u;
  u = {0, 1, 2};
  for (auto& z : w) {
    const Row& r = z.first;
    if (r.t == 0) {
      u.push_back(r.a);
      u.push_back(r.b);
    } else if (r.t == 2) {
      for (int i : P[r.a].s().i) u.push_back(cid(r.a, i));
    } else if (r.t == 3)
      for (int q : r.p) u.push_back(q);
  }
  for (auto& o : ord) {
    u.push_back(o.first);
    u.push_back(o.second);
  }
  sort(u.begin(), u.end());
  return unique(u.begin(), u.end()) - u.begin();
}
void finish(Node* me, const LP& L, const Path& P, const vector<int>& es, const Ord& ord, const Rows& w, int dep) {
  if (me && contacts(P, ord, w) > MOST) {  // too many for Lean: once more without the rotations of least weight
    vector<pair<D, int>> o;
    for (int e : es) {
      D s = 0;
      for (auto& z : w)
        if (z.first.t >= 2 && z.first.a == e) s += z.second;
      o.push_back({s, e});
    }
    sort(o.begin(), o.end());
    for (size_t k = 1; k < o.size() && k < 20; k++) {
      vector<int> e2;
      for (int e : es) {
        bool drop = false;
        for (size_t i = 0; i < k; i++) drop |= o[i].second == e;
        if (!drop) e2.push_back(e);
      }
      LP K;
      setup(K, P, e2, ord);
      solve(K, P, e2);
      if (K.val <= TARGET) continue;
      Rows v;
      getrows(K, nullptr, v);
      if (contacts(P, ord, v) > MOST) continue;
      finish(me, K, P, e2, ord, v, dep);
      return;
    }
  }
  nleaf++;
  nter += w.size();
  if (!check(P, es, ord, w)) bad("check", L, es, ord, dep);
  if (me) {
    me->t = 'l';
    me->text = leanleaf(L, P, ord, w);
    if (me->text.empty()) bad("no text for Lean", L, es, ord, dep);
  }
  if (SEC) {
    if (!second_ok(P, es, ord, w)) bad("second check", L, es, ord, dep);
    uint64_t v = second::count(P.size(), [&](int e) { return P[e].f->mask; }, ord.size()), o = PT[P[0].k].sum, m;
    do m = (o + v) % second::PR;
    while (!PT[P[0].k].sum.compare_exchange_weak(o, m));
  }
  PT[P[0].k].cases++;
  uint64_t h = dep;
  for (auto& z : w) h = (h ^ (uint64_t)z.second) * 1099511628211ull + z.first.t;
  hsh += h;
}
void closeit(Node* me, const LP& L, const Path& P, const vector<int>& es, const Ord& ord, const SV* sp, int dep) {
  static thread_local Rows w;
  getrows(L, sp, w);
  finish(me, L, P, es, ord, w, dep);
}
atomic<ll> nhard{0};
struct Donor {
  int n, kr;
  SV w;
  vector<tuple<int, int, array<int, 3>, D>> x;
  int used = 0;
};
struct Job {
  Path P;
  vector<int> es;
  Ord ord;
  shared_ptr<LP> pre, par;
  int dep;
  Node* me;
  D part;
};
// Rough progress: every open branch of a case gets an equal part of the part of that case.
atomic<D> ready{0};
void isready(D x) {
  D o = ready;
  while (!ready.compare_exchange_weak(o, o + x));
}
struct Pool {
  deque<Job> q;
  mutex m;
  condition_variable cv;
  atomic<ll> pend{0};
  atomic<int> sz{0};
  int nt = 1;
  atomic<bool> stop{false};
  void push(Job&& j) {
    if (j.P.size() == 1 && j.dep == 1 && SKIP[j.P[0].k]) return;
    PT[j.P[0].k].open++;
    pend++;
    {
      lock_guard<mutex> l(m);
      q.push_back(move(j));
      sz = q.size();
    }
    cv.notify_one();
  }
} PO;
void loop(const Path& P, vector<int> es, const Ord& ord, shared_ptr<LP> L, const LP* par, int dep, Node* me, D part);
void child(const Path& P, const vector<int>& es, const Ord& ord, shared_ptr<LP> L, shared_ptr<LP> par, int dep,
           Node* me, D part) {
  if (P.size() == 1 || PO.sz < 4 * PO.nt)
    PO.push({P, es, ord, L, par, dep, me, part});
  else
    loop(P, es, ord, L, par.get(), dep, me, part);
}
struct Done {
  int j;
  shared_ptr<LP> K;
  Rows w;
};
struct Op {
  int j, at;
  shared_ptr<LP> K;
};
struct Try {
  RP R;
  const Fam* f = nullptr;
  OR rk;
  vector<Done> done;
  vector<Op> hard;
  int placed = 0;
  D est = 0;
};
// a rotation: one branch for each balanced set. The order of the sets is made on the way. First come the sets
// that lead to a final case at once, then the hardest one, then again those that are easy now, and so on.
void turnnode(const Path& P, const vector<int>& es, const Ord& ord, shared_ptr<LP> L, const vector<pair<ll, ll>>& cand,
              int dep, Node* me, D part) {
  Path Q = P;
  Q.push_back({nullptr, 0, nullptr, nullptr});
  auto e2 = es;
  e2.push_back(P.size());
  D own = L ? max(0., 1 - L->val) : 1;
  bool first = true;
  auto D0 = [&](const LP& K) {
    D d = max(0., 1 - K.val);
    return T0 + d + (!first && d > PG * own ? 1 : 0);
  };
  auto attempt = [&](Try& t, D limit, const Try* old) {
    vector<Donor> dn;
    t.est = CC * t.f->s.size();
    if (t.est >= limit) return;
    int NB = t.f->s.size();
    t.rk = make_shared<vector<short>>(NB, (short)30000);
    Q.back().r = t.R;
    Q.back().f = t.f;
    Q.back().o = t.rk;
    auto& rk = *t.rk;
    // closes child q if possible
    auto tryclose = [&](Op& q) {
      int j = q.j;
      Q.back().k = j;
      rk[j] = t.placed;
      auto K = make_shared<LP>();
      setup(*K, Q, e2, ord);
      auto stay = [&] {
        rk[j] = 30000;
        q.K = K;
        q.at = t.placed;
        return false;
      };
      if (!K->ok) return stay();
      if (!q.K)
        for (size_t z = 0; z < dn.size(); z++) {
          auto& d = dn[z];
          if (d.n != K->n || d.kr != K->kr) continue;
          bool fit = true;
          static thread_local SV dw;
          dw = d.w;
          K->col.resize(2 * K->n + 1 + K->nes);
          for (auto& y : d.x) {
            int c = addweak(*K, Q, get<0>(y), get<1>(y), get<2>(y).data());
            if (c < 0) {
              fit = false;
              break;
            }
            dw.push_back({c, get<3>(y)});
          }
          if (!fit) continue;
          D v = score(*K, dw);
          if (v > TARGET) {
            SV w = dw;
            D gx[610], gy[610], r;
            gvec(*K, w, gx, gy, r);
            D v = norms(*K, gx, gy, 0);
            for (auto& y : w) y.second /= v;
            nx++;
            t.done.push_back({j, me ? K : nullptr, {}});
            getrows(*K, &w, t.done.back().w);
            t.placed++;
            d.used++;
            if (z && d.used > dn[z - 1].used) swap(dn[z], dn[z - 1]);
            return true;
          }
        }
      solve(*K, Q, e2, q.K ? q.K.get() : L.get());
      if (K->val > TARGET) {
        {
          t.done.push_back({j, me ? K : nullptr, {}});
          getrows(*K, nullptr, t.done.back().w);
          t.placed++;
          Donor d;
          d.n = K->n;
          d.kr = K->kr;
          int nf = 2 * K->n + 1 + K->nes;
          for (size_t z = 0; z < K->w.size(); z++)
            if (K->w[z] > 1e-11) {
              if ((int)z < nf)
                d.w.push_back({(int)z, K->w[z]});
              else {
                auto& r = K->col[z];
                d.x.push_back({r.r.a, r.r.b, {r.c[0], r.c[1], r.c[2]}, K->w[z]});
              }
            }
          dn.insert(dn.begin(), d);
          if (dn.size() > 12) dn.pop_back();
        }
        return true;
      }
      return stay();
    };
    vector<Op> open;
    if (old) {  // final cases that are also good in the new polygon
      vector<int> to(old->f->s.size(), -1);
      for (int j = 0; j < (int)to.size(); j++)
        for (int y = 0; y < NB; y++) {
          auto &A = old->f->s[j].i, &B = t.f->s[y].i;
          if (A[0] == B[0] && A[1] == B[1] && A[2] == B[2]) to[j] = y;
        }
      for (auto& d : old->done) {
        int j = to[d.j];
        if (j < 0) continue;
        bool ok = true;
        Rows w = d.w;
        for (auto& y : w)
          if (y.first.t == 3 && y.first.a == (int)P.size()) {
            y.first.b = to[y.first.b];
            ok &= y.first.b >= 0 && rk[y.first.b] < 30000;
            if (!ok) break;
          }
        if (!ok) continue;
        t.done.push_back({j, d.K, w});
        rk[j] = t.placed++;
      }
      for (auto& h : old->hard)
        if (to[h.j] >= 0) open.push_back({to[h.j], -1, h.K});
    }
    {
      vector<char> in(NB, 0);
      for (auto& q : open) in[q.j] = 1;
      for (int j = 0; j < NB; j++)
        if (rk[j] == 30000 && !in[j]) open.push_back({j, -1, nullptr});
    }
    while (open.size()) {
      bool go = true;
      while (go && open.size()) {
        go = false;
        vector<Op> rest;
        for (auto& q : open) {
          if (q.at == t.placed || !tryclose(q))
            rest.push_back(q);
          else
            go = true;
        }
        open.swap(rest);
      }
      if (open.empty()) break;
      int b = 0;
      for (int i = 1; i < (int)open.size(); i++)
        if (open[i].K->val < open[b].K->val) b = i;
      t.est += D0(*open[b].K) + (t.f->s[open[b].j].chord ? 1 : 0);
      if (t.est >= limit) return;
      t.hard.push_back(open[b]);
      rk[open[b].j] = t.placed++;
      open.erase(open.begin() + b);
    }
  };
  Try best;
  best.est = 1e300;
  vector<P2> z;
  if (L) z = hull(L->p);
  for (size_t i = 0; i < cand.size(); i++) {
    auto R = mk(cand[i].first, cand[i].second);
    Try last;
    for (int q = 0; q < TRY; q++) {
      Try t;
      t.R = R;
      if (!L || q == TRY - 1)
        t.f = ALL;
      else if (q == 0)
        t.f = pick(z, *R, own);
      else {
        vector<const BSet*> bad;
        for (auto& h : last.hard)
          if (last.f->s[h.j].chord) bad.push_back(&last.f->s[h.j]);
        t.f = refine(z, *R, last.f, bad);
      }
      attempt(t, 1e300, q ? &last : nullptr);
      bool more = t.est > 0.5;
      if (t.est < best.est) best = t;
      if (!more || t.f == ALL) break;
      last = move(t);
    }
    first = false;
    if (best.hard.empty()) break;
  }
  nrot++;
  if (P.size()) PT[P[0].k].rot++;
  Q.back().r = best.R;
  Q.back().o = best.rk;
  Q.back().f = best.f;
  int NB = best.f->s.size();
  if (P.size()) PT[P[0].k].need += NB - 1;
  {  // every set has its own place in the order and its own branch
    vector<char> a(NB, 0), b(NB, 0);
    for (auto& d : best.done) a[d.j]++;
    for (auto& h : best.hard) a[h.j]++;
    for (int j = 0; j < NB; j++) {
      int q = (*best.rk)[j];
      if (q >= 0 && q < NB) b[q]++;
    }
    bool ok = !SEC || second::order_ok(best.f->mask, *best.rk);
    for (int j = 0; j < NB; j++) ok &= a[j] == 1 && b[j] == 1;
    if (!ok) {
      nbad += 20;
      fprintf(stderr, "a branch is missing\n");
      return;
    }
  }
  if (me) {
    me->t = 'r';
    me->a = best.R->a;
    me->b = best.R->b;
    me->f = best.f;
    me->order.resize(NB);
    for (int j = 0; j < NB; j++) {
      me->order[(*best.rk)[j]] = j;
      me->c.push_back(new Node);
    }
  }
  static const LP none;
  for (auto& d : best.done) {
    Q.back().k = d.j;
    nnode++;
    finish(me ? me->c[(*best.rk)[d.j]] : nullptr, d.K ? *d.K : L ? *L : none, Q, e2, ord, d.w, dep + 1);
  }
  nhard += best.hard.size();
  if (best.hard.empty()) isready(part);
  for (auto& h : best.hard) {
    Q.back().k = h.j;
    child(Q, e2, ord, h.K, nullptr, dep + 1, me ? me->c[(*best.rk)[h.j]] : nullptr, part / best.hard.size());
  }
}
void loop(const Path& P, vector<int> es, const Ord& ord, shared_ptr<LP> L, const LP* par, int dep, Node* me, D part) {
  if (PO.stop) return;
  if (!L) {
    L = make_shared<LP>();
    setup(*L, P, es, ord);
    solve(*L, P, es, par);
  }
  nnode++;
  upm(maxes, es.size());
  upm(maxdep, dep);
  if (L->val > TARGET) {
    closeit(me, *L, P, es, ord, 0, dep);
    isready(part);
    return;
  }
  if (dep >= DMAX || (int)es.size() >= ESMAX || ord.size() > 120 || P.size() > 900 || !L->ok) {
    bad("deep", *L, es, ord, dep);
    return;
  }
  for (int t = 0; t < 2; t++) {
    D g = -2e-6;
    int be = -1;
    for (int e = 0; e < (int)P.size(); e++) {
      if (find(es.begin(), es.end(), e) != es.end()) continue;
      auto& B = P[e].s();
      D s = -B.h;
      for (int z = 0; z < 3; z++) {
        auto& d = P[e].r->u[B.i[z]];
        D m = -1e300;
        for (auto& q : L->p) m = max(m, q[0] * d[0] + q[1] * d[1]);
        s += m * B.w[z];
      }
      if (s < g) {
        g = s;
        be = e;
      }
    }
    if (be >= 0 && (int)es.size() < ESR) {
      auto ss = es;
      ss.push_back(be);
      auto R = make_shared<LP>();
      setup(*R, P, ss, ord);
      solve(*R, P, ss, L.get());
      if (R->val > L->val + 2e-7) {
        es = ss;
        L = R;
        if (L->val > TARGET) {
          closeit(me, *L, P, es, ord, 0, dep);
          isready(part);
          return;
        }
        continue;
      }
    }
    break;
  }
  int u, v;
  D rate = conflict(*L, u, v);
  if (es.size() >= 5 && rate <= 1e-6) {
    int m = es.size(), o = 2 * L->n + 1;
    vector<D> ac(m);
    for (int i = 0; i < m; i++) ac[i] = L->w[o + i];
    for (size_t j = o + m; j < L->col.size(); j++)
      for (int i = 0; i < m; i++)
        if (es[i] == L->col[j].r.a) ac[i] += L->w[j];
    vector<int> sl;
    for (int i = 0; i < m; i++)
      if (ac[i] > 1e-7 || i == m - 1) sl.push_back(es[i]);
    if (sl.size() && sl.size() < es.size()) {
      auto R = make_shared<LP>();
      setup(*R, P, sl, ord);
      solve(*R, P, sl, L.get());
      if (R->val > L->val - 1e-6) {
        es = sl;
        L = R;
        if (L->val > TARGET) {
          closeit(me, *L, P, es, ord, 0, dep);
          isready(part);
          return;
        }
      }
    }
    rate = conflict(*L, u, v);
  }
  ll A = 0, B = 1;
  bool rot = rate <= 1e-6 && newrot(*L, P, A, B);
  for (int f = 1; f < 4 && rate <= 1e-6 && !rot; f++) {
    auto R = make_shared<LP>();
    setup(*R, P, es, ord);
    solve1(*R, P, es, nullptr, f);
    if (!good(*R)) continue;
    if (R->val > TARGET) {
      closeit(me, *R, P, es, ord, 0, dep);
      isready(part);
      return;
    }
    int a, b;
    D q = conflict(*R, a, b);
    if (q > 1e-7) {
      L = R;
      rate = 1;
      u = a;
      v = b;
    } else if (newrot(*R, P, A, B)) {
      L = R;
      rot = true;
    }
  }
  if (rate <= 1e-6 && !rot) {
    ngap++;
    unsigned h = 2166136261u;
    for (auto& e : P) h = (h ^ (unsigned)(e.r->a + e.k)) * 16777619u;
    A = (ll)(h % 60001) - 30000;
    B = 10007;
  }  // any other turn may be used as well
  if (rate > 1e-6) {
    ncmp++;
    PT[P[0].k].cmp++;
    int a = L->ids[u], b = L->ids[v];
    if (me) {
      me->t = 'o';
      me->u = a;
      me->v = b;
      me->c = {new Node, new Node};
    }
    for (int s = 0; s < 2; s++) {
      Ord o = ord;
      o.push_back(s ? make_pair(b, a) : make_pair(a, b));
      child(P, es, o, nullptr, L, dep + 1, me ? me->c[s] : nullptr, part / 2);
    }
    return;
  }

  vector<pair<ll, ll>> cand;
  if (rot && CAND.size() && CAND[0] == make_pair(A, B))
    cand = CAND;
  else
    cand.push_back({A, B});
  turnnode(P, es, ord, L, cand, dep, me, part);
}
// The tree is cut into connected pieces of at most `most` final cases. File k.txt has the number of its first piece,
// the number of pieces and the balanced sets. A piece starts with the choices that lead to it, last one first.
struct Writer {
  string dir;
  ll size, most;
  vector<char> mark;
  unordered_map<Node*, ll> left;
  unordered_map<Node*, bool> root;
  string body;
  set<pair<int, const Fam*>> here;  // the polygons in the present file
  unordered_map<const Fam*, int> num;
  ll files = 0, first = 0, pieces = 0, cases = 0, total = 0, allp = 0;
  void up(Node* top) {
    vector<pair<Node*, bool>> st{{top, false}};
    while (st.size()) {
      auto [x, seen] = st.back();
      st.pop_back();
      if (x->t == 'l') {
        left[x] = 1;
        continue;
      }
      if (!seen) {
        st.push_back({x, true});
        for (auto* k : x->c) st.push_back({k, false});
        continue;
      }
      ll t = 0;
      for (auto* k : x->c) t += left[k];
      vector<Node*> q = x->c;
      stable_sort(q.begin(), q.end(), [&](Node* a, Node* b) { return left[a] > left[b]; });
      for (auto* k : q) {
        if (t <= most) break;
        root[k] = true;
        t -= left[k];
      }
      left[x] = t;
    }
    root[top] = true;
  }
  void save() {
    FILE* f = fopen((dir + "/" + to_string(files) + ".txt").c_str(), "wb");
    fprintf(f, "%lld %lld %zu", first, pieces, here.size());
    for (auto& h : here) {
      fprintf(f, " %d %zu", h.first, h.second->sides.size());
      for (int q : h.second->sides) fprintf(f, " %lld %lld", NX[q] / LF[q], NY[q] / LF[q]);
    }
    fprintf(f, "\n");
    here.clear();
    if (body.size() && body.back() == '\n') body.pop_back();
    fwrite(body.data(), 1, body.size(), f);
    fclose(f);
    files++;
    first += pieces;
    pieces = cases = 0;
    body.clear();
  }
  string rotline(const Rot& R) {
    Turn3 t = turn3(R);
    return to_string(t.c) + " " + to_string(t.s) + " " + to_string(t.r);
  }
  // text of the piece that starts at x. The pieces below follow in preorder.
  void piece(Node* x, const Path& P, const Ord& ord) {
    string t = to_string(P.size());
    for (auto& e : P) here.insert({num[e.f], e.f});
    for (int e = (int)P.size() - 1; e >= 0; e--) {
      I m = 0;
      for (int b = 0; b < (int)P[e].f->s.size(); b++)
        if (P[e].before(b)) m += (I)1 << b;
      t += " " + rotline(*P[e].r) + " " + to_string(num[P[e].f]) + " " + to_string(P[e].k) + " " + dec(m);
    }
    t += " P";
    for (int q = (int)ord.size() - 1; q >= 0; q--) {
      labelref(t, ord[q].first, P);
      labelref(t, ord[q].second, P);
    }
    t += "\n";
    vector<tuple<Node*, Path, Ord>> below;
    down(x, P, ord, t, below, true);
    body += t;
    pieces++;
    allp++;
    cases += left[x];
    total += left[x];
    if (cases >= size) save();
    for (auto& b : below) piece(get<0>(b), get<1>(b), get<2>(b));
  }
  void down(Node* x, const Path& P, const Ord& ord, string& t, vector<tuple<Node*, Path, Ord>>& below, bool top) {
    if (!top && root.count(x)) {
      t += "H\n";
      below.push_back({x, P, ord});
      return;
    }
    if (x->t == 'l') {
      t += x->text + "\n";
      return;
    }
    if (x->t == 'r') {
      auto R = mk(x->a, x->b);
      int NB = x->order.size();
      here.insert({num[x->f], x->f});
      t += "R " + rotline(*R) + " " + to_string(num[x->f]) + " S";
      for (int k : x->order) chr1(t, k);
      t += "\n";
      auto rk = make_shared<vector<short>>(NB);
      for (int j = 0; j < NB; j++) (*rk)[x->order[j]] = j;
      Path Q = P;
      Q.push_back({R, 0, rk, x->f});
      for (int j = 0; j < NB; j++) {
        Q.back().k = x->order[j];
        down(x->c[j], Q, ord, t, below, false);
      }
      return;
    }
    t += "C";
    labelref(t, x->u, P);
    labelref(t, x->v, P);
    t += "\n";
    for (int s = 0; s < 2; s++) {
      Ord o = ord;
      o.push_back(s ? make_pair(x->v, x->u) : make_pair(x->u, x->v));
      down(x->c[s], P, o, t, below, false);
    }
  }
  void write(Node* top) {
    // the polygons that are used, most frequent first, and the given polygon last
    unordered_map<const Fam*, ll> freq;
    vector<Node*> st{top};
    while (st.size()) {
      Node* x = st.back();
      st.pop_back();
      if (x->f) freq[x->f]++;
      for (auto* k : x->c) st.push_back(k);
    }
    vector<const Fam*> used;
    for (auto& f : freq)
      if (f.first != ALL) used.push_back(f.first);
    sort(used.begin(), used.end(),
         [&](const Fam* a, const Fam* b) { return freq[a] != freq[b] ? freq[a] > freq[b] : a->mask < b->mask; });
    used.push_back(ALL);
    for (size_t k = 0; k < used.size(); k++) num[used[k]] = k;
    FILE* pf = fopen((dir + "/polygons").c_str(), "wb");
    fprintf(pf, "%s %zu\n", dec(LD).c_str(), used.size());
    size_t sets = 0, corners = 0;
    for (auto* f : used) {
      sets += f->s.size();
      corners += f->sides.size();
      fprintf(pf, "%zu", f->sides.size());
      for (int q : f->sides) fprintf(pf, " %d %d %lld %lld %lld", q / S, q % S, NX[q], NY[q], NH[q]);
      fprintf(pf, "\n");
    }
    fclose(pf);
    printf(
        "Polygons used: %zu with %.1f corners and %.1f balanced sets on average, D = %s. The given one: %lld times.\n",
        used.size(), (D)corners / used.size(), (D)sets / used.size(), dec(LD).c_str(), freq[ALL]);
    up(top);
    piece(top, {}, {});
    if (pieces) save();
    printf("Files for Lean: %lld with %lld pieces and %lld final cases, %.1f contacts on average.\n", files, allp,
           total, (D)ncon / max(1ll, (ll)nlean));
  }
};
void worker() {
  for (;;) {
    Job j;
    {
      unique_lock<mutex> l(PO.m);
      PO.cv.wait_for(l, chrono::milliseconds(50), [&] { return !PO.q.empty() || PO.pend == 0 || PO.stop; });
      if (PO.stop || (PO.pend == 0 && PO.q.empty())) return;
      if (PO.q.empty()) continue;
      j = move(PO.q.back());
      PO.q.pop_back();
      PO.sz = PO.q.size();
    }
    {
      int r = j.P[0].k;
      loop(j.P, j.es, j.ord, j.pre, j.par.get(), j.dep, j.me, j.part);
      j = Job();
      if (--PT[r].open == 0 && !PO.stop) partdone(r);
    }
    PO.pend--;
    if (PO.pend == 0) PO.cv.notify_all();
  }
}
bool prepare(const char* fn) {
  FILE* f = fopen(fn, "r");
  if (!f || fscanf(f, "%d", &S) != 1 || S < 3 || S > 20) return false;
  NS = S * S;
  NX.assign(NS, 0);
  NY.assign(NS, 0);
  NH.assign(NS, 0);
  vector<ll> x(S), y(S), h(S);
  for (int i = 0; i < S; i++) {
    if (fscanf(f, "%lld %lld %lld", &x[i], &y[i], &h[i]) != 3) return false;
    if (llabs(x[i]) > 10000 || llabs(y[i]) > 10000) return false;
  }
  fclose(f);
  // corner i is where side i begins
  vector<array<long double, 2>> c(S);
  for (int i = 0; i < S; i++) {
    int p = (i + S - 1) % S;
    long double d = (long double)(x[p] * y[i] - y[p] * x[i]);
    if (d <= 0) {
      fprintf(stderr, "the sides must be given counterclockwise\n");
      return false;
    }
    c[i] = {(h[p] * (long double)y[i] - h[i] * (long double)y[p]) / d / 100,
            (x[p] * (long double)h[i] - x[i] * (long double)h[p]) / d / 100};
  }
  auto nearest = [](long double z) { return (ll)(z < 0 ? z - 0.5L : z + 0.5L); };
  for (int a = 0; a < S; a++)
    for (int b = 0; b < S; b++) {
      int q = a * S + b;
      if (b == (a + 1) % S) {
        NX[q] = x[a];
        NY[q] = y[a];
        NH[q] = h[a];
        continue;
      }
      if (a == b) {
        NX[q] = 1;
        continue;
      }
      // chord from corner a to corner b, moved inwards by the rounding
      long double u = c[b][1] - c[a][1], v = c[a][0] - c[b][0], m = max(max(u, -u), max(v, -v));
      NX[q] = nearest(u / m * 10000);
      NY[q] = nearest(v / m * 10000);
      auto at = [&](int k) { return (NX[q] * c[k][0] + NY[q] * c[k][1]) * 100; };
      NH[q] = (ll)floor((D)min(at(a), at(b)) - 0.01);
    }
  for (int i = 0; i < NS; i++) N0.push_back({NX[i] / 1e4, NY[i] / 1e4});
  TMAX = 2000 * F48;
  LF.assign(NS, 1);
  for (int i = 0; i < NS; i++) {
    LF[i] = gcd(llabs(NX[i]), llabs(NY[i]));
    if (i / S == i % S) continue;  // not a side
    ll d = 100 * LF[i] / gcd(100 * LF[i], llabs(NH[i]));
    LD = LD / gcd((ll)LD, d) * d;
  }
  FM = vector<atomic<Fam*>>((size_t)1 << S);
  ALL = family((1u << S) - 1);
  return ALL->s.size() > 0;
}
#ifndef LIB
int main(int c, char** v) {
  if (c < 4 || !prepare(v[1])) {
    fprintf(stderr, "use: proof shape.txt threads seconds [seconds between two progress lines]\n");
    return 2;
  }
  if (SEC) {
    if (!second::prepare(v[1], NX, NY, NH)) {
      fprintf(stderr, "second check: preparation failed\n");
      return 2;
    }
  }
  int nt = atoi(v[2]);
  D lim = atof(v[3]), every = c > 4 ? atof(v[4]) : 10;
  PO.nt = nt;
  D t0 = now(), last = t0;
  Node* top = nullptr;
  const char* lean = getenv("LEAN");
  if (lean) {
    top = new Node;
  }
  int NB = ALL->s.size();
  SKIP.assign(NB, 0);
  if (const char* lf = getenv("LOG")) {
    if (FILE* g = lean ? nullptr : fopen(lf, "r")) {  // Lean needs the whole tree of one run
      char b[400];
      while (fgets(b, 400, g)) {
        int j;
        ll c, r, o, nd, bad;
        unsigned long long k;
        if (sscanf(b, "branch %d cases %lld rotations %lld comparisons %lld need %lld sum %llu stuck %lld", &j, &c, &r,
                   &o, &nd, &k, &bad) == 7 &&
            bad == 0 && j >= 0 && j < NB && !SKIP[j]) {
          SKIP[j] = 1;
          PT[j].cases = c;
          PT[j].rot = r;
          PT[j].cmp = o;
          PT[j].need = nd;
          PT[j].sum = k;
        }
      }
      fclose(g);
    }
    LOGF = fopen(lf, "a");
  }
  turnnode({}, {}, {}, nullptr, {{getenv("ROOT") ? atoi(getenv("ROOT")) : -1050, 1000}}, 0, top, 1);
  auto line = [&](const char* s) {
    printf(
        "%s %.1f s: nodes %lld final cases %lld rotations %lld comparisons %lld reused %lld solved %lld stuck %lld "
        "redone %lld+%lld failed %lld gaps %lld queue %d most rotations %lld depth %lld terms %.1f progress %.4f%%\n",
        s, now() - t0, (ll)nnode, (ll)nleaf, (ll)nrot, (ll)ncmp, (ll)nx, (ll)nlp, (ll)nbad, (ll)nredo, (ll)nre2,
        (ll)nfail, (ll)ngap, (int)PO.sz, (ll)maxes, (ll)maxdep, (D)nter / max(1ll, (ll)nleaf), 100 * ready);
    fflush(stdout);
  };
  vector<thread> T;
  for (int i = 0; i < nt; i++) T.emplace_back(worker);
  while (PO.pend > 0 && !PO.stop) {
    this_thread::sleep_for(chrono::milliseconds(10));
    D t = now();
    if (t - last > every) {
      last = t;
      line("at");
    }
    if (t - t0 > lim || nbad >= 20) PO.stop = true;
  }
  PO.cv.notify_all();
  for (auto& t : T) t.join();
  if (PO.stop) {
    line("STOPPED");
    return 3;
  }
  line(nbad ? "FAILED" : "DONE");
  printf("open children per rotation %.3f, added rows %lld\n", (D)nhard / nrot, (ll)nadd);
  {
    ll nf = 0;
    for (auto* f : FAMS) nf += f->s.size() > 0;
    printf("polygons inside: %lld, final cases per rotation %.2f\n", nf, (D)nleaf / nrot);
  }
  printf("sides %d, branches %d, checksum %016llx\n", S, NB, (unsigned long long)hsh);
  if (!nbad) printf("Every final case passed the exact check.\n");
  if (top && !nbad) {
    Writer w;
    w.dir = lean;
    w.size = getenv("FILESIZE") ? atoll(getenv("FILESIZE")) : 7400;
    w.most = getenv("PIECE") ? atoll(getenv("PIECE")) : 100;
    w.write(top);
  }
  {
    ll c = 0, r = 1, o = 0, need = NB;
    uint64_t k = 0;
    for (int j = 0; j < NB; j++) {
      c += PT[j].cases;
      r += PT[j].rot;
      o += PT[j].cmp;
      need += PT[j].need + PT[j].cmp;
      k = (k + PT[j].sum) % second::PR;
    }
    printf("All branches: %lld final cases, %lld rotations, %lld comparisons. A complete tree needs %lld cases.\n", c,
           r, o, need);
    if (SEC)
      printf("Second check: %lld cases passed in this run, %lld intervals tested, tree %s.\n", (ll)second::cases,
             (ll)second::intervals, k == 1 && c == need ? "complete" : "NOT COMPLETE");
  }
  return nbad > 0;
}
#endif
