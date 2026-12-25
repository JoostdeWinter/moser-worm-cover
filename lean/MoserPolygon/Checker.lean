module

public import Mathlib.Data.Nat.Notation
import Mathlib.Tactic

/-!
# The checker

Everything is done with natural numbers, because the kernel of Lean multiplies and adds those
fast, also when they are very long. All other steps of the kernel are slow, so the hot parts use
few long numbers instead of many short ones. Loops are written with recursors (`on[…]`, `both`
and similar shorthands).

* A vector `⟨a, b, c, d⟩` stands for `(a - b, c - d)`.
* A label is a direction. The special labels `(0,-1)`, `(0,-2)` and `(0,1)` stand for the two
  floor contacts and the top contact.
* A balanced set of sides is a `Br`: a bound `G` and the scaled normals of the sides in the set.
* A long number has `64` fields of `256` bits. Field `k` of a force holds the sum of the forces on
  the contacts `0, …, k - 1`, modulo `2 ^ 16384`.
-/

@[expose] public section

namespace MoserWorm.Polygon

structure V where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving Repr, Inhabited

noncomputable section

/-! ## Small tools for the kernel -/

/-- `on[u] f`: take the vector `u` apart -/
local notation "on[" u "]" => fun f => V.rec (motive := fun _ => Bool) f u

/-- `x && y` -/
local notation:35 x " &&& " y:35 => Bool.rec (motive := fun _ => Bool) false y x

/-- `f x`. The kernel computes the number `x` before it goes on with `f`. -/
def now {α : Type} (x : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun n _ => f (Nat.succ n)) x

def nth {α : Type} (l : List α) (z : α) : ℕ → α :=
  List.rec (motive := fun _ => ℕ → α) (fun _ => z)
    (fun x _ ih i => Nat.rec (motive := fun _ => α) x (fun j _ => ih j) i) l

/-- `f` for entry `i` of a list, and `false` if there is none. -/
def at' {α : Type} (l : List α) : ℕ → (α → Bool) → Bool :=
  List.rec (motive := fun _ => ℕ → (α → Bool) → Bool) (fun _ _ => false)
    (fun x _ ih i f => Nat.rec (motive := fun _ => Bool) (f x) (fun j _ => ih j f) i) l

def all {α : Type} (f : α → Bool) (l : List α) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun x _ ih => f x &&& ih) l

def any {α : Type} (f : α → Bool) (l : List α) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun x _ ih => Bool.rec (motive := fun _ => Bool) ih true (f x)) l

def len {α : Type} (l : List α) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) l

def app {α : Type} (l m : List α) : List α :=
  List.rec (motive := fun _ => List α) m (fun x _ ih => x :: ih) l

/-! ## Vectors and rotations -/

def V.beq (u v : V) : Bool := on[u] fun a b c d => on[v] fun a' b' c' d' =>
  Nat.beq a a' &&& Nat.beq b b' &&& Nat.beq c c' &&& Nat.beq d d'

def V.zero : V := ⟨0, 0, 0, 0⟩

/-- positive and negative part of the cross product -/
def crP (u v : V) : ℕ :=
  Nat.add (Nat.add (Nat.mul u.a v.c) (Nat.mul u.b v.d)) (Nat.add (Nat.mul u.c v.b) (Nat.mul u.d v.a))
def crN (u v : V) : ℕ :=
  Nat.add (Nat.add (Nat.mul u.a v.d) (Nat.mul u.b v.c)) (Nat.add (Nat.mul u.c v.a) (Nat.mul u.d v.b))

/-- positive and negative part of the inner product -/
def dtP (u v : V) : ℕ :=
  Nat.add (Nat.add (Nat.mul u.a v.a) (Nat.mul u.b v.b)) (Nat.add (Nat.mul u.c v.c) (Nat.mul u.d v.d))
def dtN (u v : V) : ℕ :=
  Nat.add (Nat.add (Nat.mul u.a v.b) (Nat.mul u.b v.a)) (Nat.add (Nat.mul u.c v.d) (Nat.mul u.d v.c))

/-- The rotation with cosine `(a - b) / r` and sine `(c - d) / r`. -/
structure Rot where
  m : V
  r : ℕ
  deriving Inhabited

def Rot.ok (R : Rot) : Bool :=
  Nat.ble 1 R.r && Nat.beq (dtP R.m R.m) (Nat.add (Nat.mul R.r R.r) (dtN R.m R.m))

/-- The rotated vector, multiplied by `r`. -/
def Rot.ap (R : Rot) (v : V) : V :=
  V.rec (motive := fun _ => V) (fun p q s t => V.rec (motive := fun _ => V) (fun a b c d =>
  ⟨Nat.add (Nat.add (Nat.mul p a) (Nat.mul q b)) (Nat.add (Nat.mul s d) (Nat.mul t c)),
    Nat.add (Nat.add (Nat.mul p b) (Nat.mul q a)) (Nat.add (Nat.mul s c) (Nat.mul t d)),
    Nat.add (Nat.add (Nat.mul s a) (Nat.mul t b)) (Nat.add (Nat.mul p c) (Nat.mul q d)),
    Nat.add (Nat.add (Nat.mul s b) (Nat.mul t a)) (Nat.add (Nat.mul p d) (Nat.mul q c))⟩) v) R.m

/-! ## Balanced sets -/

structure Br where
  G : ℕ
  vs : List V
  deriving Inhabited

/-- A selected rotation with the number of its branch. -/
abbrev Sel := Rot × ℕ

/-- A selected branch: the first balanced set that is too wide, and the earlier ones (last
one first), which are not. All vectors are rotated. -/
structure Ent where
  s : Br
  w : List Br

/-- `f` applied to the rotated vectors, computed first. -/
def nowVs {α : Type} (R : Rot) (l : List V) : (List V → α) → α :=
  List.rec (motive := fun _ => (List V → α) → α) (fun f => f [])
    (fun v _ ih f => V.rec (motive := fun _ => α) (fun a b c d => now (Nat.sub a b) fun a' => now (Nat.sub b a) fun b' =>
      now (Nat.sub c d) fun c' => now (Nat.sub d c) fun d' => ih fun l => f (⟨a', b', c', d'⟩ :: l)) (R.ap v)) l

/-- `f` applied to the rotated balanced sets, computed first. -/
def nowB {α : Type} (R : Rot) (l : List Br) : (List Br → α) → α :=
  List.rec (motive := fun _ => (List Br → α) → α) (fun f => f [])
    (fun b _ ih f => now (Nat.mul R.r b.G) fun g => nowVs R b.vs fun vs =>
      ih fun l => f (⟨g, vs⟩ :: l)) l

/-- Entry `k` of a list of branches, with the earlier ones in reverse order. -/
def pick (l : List Br) : ℕ → List Br → (Ent → Bool) → Bool :=
  List.rec (motive := fun _ => ℕ → List Br → (Ent → Bool) → Bool) (fun _ _ _ => false)
    (fun b _ ih k w f => Nat.rec (motive := fun _ => Bool) (f ⟨b, w⟩) (fun j _ => ih j (b :: w) f) k)
    l

/-- `f` applied to the selected branches of a path, computed first. -/
def nowP (B : List Br) (p : List Sel) : (List Ent → Bool) → Bool :=
  List.rec (motive := fun _ => (List Ent → Bool) → Bool) (fun f => f [])
    (fun x _ ih f => nowB x.1 B fun l => pick l x.2 [] fun e => ih fun p => f (e :: p)) p

/-! ## Labels -/

def labels (R L : List V) : List V :=
  ⟨0, 0, 0, 1⟩ :: ⟨0, 0, 0, 2⟩ :: app R (⟨0, 0, 1, 0⟩ :: L)

/-- All vectors face right and turn counterclockwise, starting after `(a - b, c - d)`. -/
def rightGo (l : List V) : ℕ → ℕ → ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool) (fun _ _ _ _ => true)
    (fun v _ ih a b c d => on[v] fun a' b' c' d' => Nat.blt b' a' &&&
      Nat.blt (Nat.add (Nat.add (Nat.mul a d') (Nat.mul b c')) (Nat.add (Nat.mul c a') (Nat.mul d b')))
        (Nat.add (Nat.add (Nat.mul a c') (Nat.mul b d')) (Nat.add (Nat.mul c b') (Nat.mul d a'))) &&&
      ih a' b' c' d') l
def leftGo (l : List V) : ℕ → ℕ → ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool) (fun _ _ _ _ => true)
    (fun v _ ih a b c d => on[v] fun a' b' c' d' => Nat.blt a' b' &&&
      Nat.blt (Nat.add (Nat.add (Nat.mul a d') (Nat.mul b c')) (Nat.add (Nat.mul c a') (Nat.mul d b')))
        (Nat.add (Nat.add (Nat.mul a c') (Nat.mul b d')) (Nat.add (Nat.mul c b') (Nat.mul d a'))) &&&
      ih a' b' c' d') l
def right (l : List V) : Bool := List.casesOn (motive := fun _ => Bool) l true fun v l =>
  on[v] fun a b c d => Nat.blt b a &&& rightGo l a b c d
def left (l : List V) : Bool := List.casesOn (motive := fun _ => Bool) l true fun v l =>
  on[v] fun a b c d => Nat.blt a b &&& leftGo l a b c d

/-- Comparisons between labels, written with their numbers. -/
def priorOK (A : List V) (prior : List (V × V)) (pr : List (ℕ × ℕ)) (n : ℕ) : Bool :=
  all (fun x => Nat.blt x.1 n &&& Nat.blt x.2 n &&&
    any (fun uv => V.beq uv.1 (nth A V.zero x.1) &&& V.beq uv.2 (nth A V.zero x.2)) prior) pr

/-! ## Long numbers -/

/-- size of a field -/
def fld : ℕ := Nat.pow 2 256
/-- size of a long number -/
def big : ℕ := Nat.pow 2 16384
/-- `1` in all fields -/
def ones : ℕ := Nat.div (Nat.sub big 1) (Nat.sub fld 1)
/-- `1` in all fields after field `z`. The `1` in field `0` has no meaning. It only keeps the lowest
bits of different numbers different, because the kernel uses those to find earlier results. -/
def aft (z : ℕ) : ℕ := Nat.succ (Nat.mod (Nat.shiftLeft ones (Nat.mul 256 (Nat.succ z))) big)
/-- `-1` in all fields after field `z`, modulo `big`, and again `1` in field `0` -/
def neg (z : ℕ) : ℕ := Nat.sub (Nat.add big 2) (aft z)

/-! ## A final case

A sum of inequalities is kept in the numbers `x`, `y` (the forces), `t` (a bound for all partial
sums), `p` and `m` (the bound of the inequality is `p - m`). -/

/-- A final case. `R` and `L` hold the right-facing and left-facing labels in
boundary order. The other lists hold the inequalities with their weights. -/
structure Leaf where
  R : List V
  L : List V
  /-- for each label `i` pairs `(j, w)`: contact `i` is at least as far as contact `j` in
  direction `i`, with weight `w` -/
  sup : List (List (ℕ × ℕ))
  /-- the second floor contact is not to the left of the first one -/
  flo : ℕ
  /-- position in the path, weight, contacts -/
  st : List (ℕ × ℕ × List ℕ)
  /-- position in the path, earlier branch, weight, contacts -/
  wk : List (ℕ × ℕ × ℕ × List ℕ)
  /-- comparisons that are used, as pairs of contacts -/
  pr : List (ℕ × ℕ)
  /-- for each partial sum the later ones that are excluded -/
  fs : List (List ℕ)

/-- Inequalities `u · (P i - P j) ≥ 0` for one label `u = (a - b, c - d)` with number `i`. The list
holds `j` and the weight. -/
def supRow (n i a b c d : ℕ) (l : List (ℕ × ℕ)) : ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → Bool) → Bool) (fun x y t f => f x y t)
    (fun q _ ih x y t f => Prod.rec (motive := fun _ => Bool) (fun j w => Nat.blt j n &&&
      ih (Nat.add x (Nat.mul w (Nat.add (Nat.mul a (Nat.add (aft i) (neg j)))
            (Nat.mul b (Nat.add (neg i) (aft j))))))
        (Nat.add y (Nat.mul w (Nat.add (Nat.mul c (Nat.add (aft i) (neg j)))
            (Nat.mul d (Nat.add (neg i) (aft j))))))
        (Nat.add t (Nat.mul 2 (Nat.mul w (Nat.add (Nat.add a b) (Nat.add c d))))) f) q) l

def supAll (n : ℕ) (A : List V) :
    List (List (ℕ × ℕ)) → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => List (List (ℕ × ℕ)) → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → Bool) → Bool)
    (fun _ _ x y t f => f x y t)
    (fun u _ ih ls i x y t f => List.casesOn (motive := fun _ => Bool) ls (f x y t)
      (fun l ls => on[u] fun a b c d => supRow n i a b c d l x y t
          fun x y t => ih ls (Nat.succ i) x y t f)) A

/-- Add `w` times the vectors `vs` at contacts with these directions. -/
def strictRow (A : List V) (n w : ℕ) (vs : List V) :
    List ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → Bool) → Bool)
    (fun zs x y t f => List.casesOn (motive := fun _ => Bool) zs (f x y t) (fun _ _ => false))
    (fun v _ ih zs x y t f => List.casesOn (motive := fun _ => Bool) zs false
      (fun z zs => Nat.blt z n &&& on[v] fun a b c d => on[nth A V.zero z] fun a' b' c' d' =>
        Nat.beq (Nat.add (Nat.add (Nat.mul a d') (Nat.mul b c')) (Nat.add (Nat.mul c a') (Nat.mul d b')))
          (Nat.add (Nat.add (Nat.mul a c') (Nat.mul b d')) (Nat.add (Nat.mul c b') (Nat.mul d a'))) &&&
        Nat.blt (Nat.add (Nat.add (Nat.mul a b') (Nat.mul b a')) (Nat.add (Nat.mul c d') (Nat.mul d c')))
          (Nat.add (Nat.add (Nat.mul a a') (Nat.mul b b')) (Nat.add (Nat.mul c c') (Nat.mul d d'))) &&&
        ih zs (Nat.add x (Nat.mul w (Nat.add (Nat.mul a (aft z)) (Nat.mul b (neg z)))))
          (Nat.add y (Nat.mul w (Nat.add (Nat.mul c (aft z)) (Nat.mul d (neg z)))))
          (Nat.add t (Nat.mul w (Nat.add (Nat.add a b) (Nat.add c d)))) f)) vs

/-- Subtract `w` times the vectors `vs` at any contacts. -/
def weakRow (n w : ℕ) (vs : List V) : List ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → Bool) → Bool)
    (fun zs x y t f => List.casesOn (motive := fun _ => Bool) zs (f x y t) (fun _ _ => false))
    (fun v _ ih zs x y t f => List.casesOn (motive := fun _ => Bool) zs false
      (fun z zs => Nat.blt z n &&& on[v] fun a b c d =>
        ih zs (Nat.add x (Nat.mul w (Nat.add (Nat.mul a (neg z)) (Nat.mul b (aft z)))))
          (Nat.add y (Nat.mul w (Nat.add (Nat.mul c (neg z)) (Nat.mul d (aft z)))))
          (Nat.add t (Nat.mul w (Nat.add (Nat.add a b) (Nat.add c d)))) f)) vs

/-- All strict inequalities. -/
def strictAll (p : List Ent) (A : List V) (n : ℕ) (l : List (ℕ × ℕ × List ℕ)) :
    ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → ℕ → Bool) → Bool)
    (fun g x y t f => f g x y t)
    (fun q _ ih g x y t f => at' p q.1 fun e => Br.rec (motive := fun _ => Bool) (fun G vs =>
      strictRow A n q.2.1 vs q.2.2 x y t fun x y t =>
        ih (Nat.add g (Nat.mul q.2.1 G)) x y t f) e.s) l

/-- All weak inequalities. -/
def weakAll (p : List Ent) (n : ℕ) (l : List (ℕ × ℕ × ℕ × List ℕ)) :
    ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → ℕ → Bool) → Bool)
    (fun g x y t f => f g x y t)
    (fun q _ ih g x y t f => at' p q.1 fun e => at' e.w q.2.1 fun b =>
      Br.rec (motive := fun _ => Bool) (fun G vs =>
        weakRow n q.2.2.1 vs q.2.2.2 x y t fun x y t =>
          ih (Nat.add g (Nat.mul q.2.2.1 G)) x y t f) b) l

/-! ### The length test -/

/-- shift of the partial sums -/
def off : ℕ := Nat.pow 2 112
/-- highest bit of a field -/
def top : ℕ := Nat.pow 2 255

/-- A shifted partial sum with `n = x² + y²`. -/
structure Pt where
  x : ℕ
  y : ℕ
  n : ℕ

/-- The first `m` fields of two long numbers. -/
def points (m : ℕ) : ℕ → ℕ → List Pt :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List Pt) (fun _ _ => [])
    (fun _ ih X Y => ⟨Nat.mod X fld, Nat.mod Y fld,
        Nat.add (Nat.mul (Nat.mod X fld) (Nat.mod X fld)) (Nat.mul (Nat.mod Y fld) (Nat.mod Y fld))⟩ ::
      ih (Nat.shiftRight X 256) (Nat.shiftRight Y 256)) m

/-- The long number with the norms. -/
def norms (l : List Pt) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun p _ ih => Nat.add p.n (Nat.shiftLeft ih 256)) l

/-- The set `[i, j)` contradicts a comparison. With `co` it is the set of contacts
that are not yet visited, otherwise the set of visited contacts. -/
def excl (pr : List (ℕ × ℕ)) (co : Bool) (i j : ℕ) : Bool :=
  any (fun x => cond co ((Nat.ble i x.1 && Nat.blt x.1 j) && !(Nat.ble i x.2 && Nat.blt x.2 j))
    ((Nat.ble i x.2 && Nat.blt x.2 j) && !(Nat.ble i x.1 && Nat.blt x.1 j))) pr

/-- Mark the fields in a list as good. A field `j > i` must be excluded by a comparison. -/
def marks (pr : List (ℕ × ℕ)) (co : Bool) (i : ℕ) (l : List ℕ) : ℕ → (ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => ℕ → (ℕ → Bool) → Bool) (fun F f => f F)
    (fun j _ ih F f => (Nat.ble j i || excl pr co i j) &&&
      ih (Nat.lor F (Nat.shiftLeft top (Nat.mul 256 j))) f) l

/-- Compare the partial sums `i, i + 1, …` with those in the fields of `m`, all at once. -/
def tests (pr : List (ℕ × ℕ)) (co : Bool) (E X Y m : ℕ) (l : List Pt) :
    ℕ → List (List ℕ) → (List (List ℕ) → Bool) → Bool :=
  List.rec (motive := fun _ => ℕ → List (List ℕ) → (List (List ℕ) → Bool) → Bool) (fun _ fs k => k fs)
    (fun p _ ih i fs k => List.casesOn (motive := fun _ => Bool) fs false fun f fs =>
      Pt.rec (motive := fun _ => Bool) (fun x y n => marks pr co i f
        (Nat.sub (Nat.add E (Nat.mul 2 (Nat.add (Nat.mul x X) (Nat.mul y Y)))) (Nat.mul n ones))
        fun F => Nat.beq (Nat.land F m) m &&& ih (Nat.succ i) fs k) p) l

/-- `top` in the fields `i, …, j - 1` -/
def mask (i j : ℕ) : ℕ := Nat.mul top (Nat.sub (Nat.mod ones (Nat.pow 2 (Nat.mul 256 j)))
  (Nat.mod ones (Nat.pow 2 (Nat.mul 256 i))))

/-- The first `i` entries. -/
def take' (l : List Pt) : ℕ → List Pt :=
  List.rec (motive := fun _ => ℕ → List Pt) (fun _ => [])
    (fun x _ ih i => Nat.rec (motive := fun _ => List Pt) [] (fun j _ => x :: ih j) i) l
/-- The entries after the first `i`. -/
def drop' (l : List Pt) : ℕ → List Pt :=
  List.rec (motive := fun _ => ℕ → List Pt) (fun _ => [])
    (fun x xs ih i => Nat.rec (motive := fun _ => List Pt) (x :: xs) (fun j _ => ih j) i) l

/-- `l` holds the partial sums `0, …, n`. -/
def lengthOK (pr : List (ℕ × ℕ)) (r n M X Y : ℕ) (fs : List (List ℕ)) (l : List Pt) : Bool :=
  now (Nat.sub (Nat.mul (Nat.add top M) ones) (norms l)) fun E =>
  tests pr true E X Y (mask 1 (Nat.succ n)) (take' (drop' l 1) 1) 1 fs fun fs =>
  tests pr true E X Y (mask 2 (Nat.add r 3)) (take' (drop' l 2) (Nat.add r 1)) 2 fs fun fs =>
  tests pr false E X Y (mask (Nat.add r 3) (Nat.succ n)) (drop' l (Nat.add r 3)) (Nat.add r 3) fs
    fun _ => true

def Leaf.check (D : ℕ) (p : List Ent) (prior : List (V × V)) (l : Leaf) : Bool :=
  Leaf.rec (motive := fun _ => Bool) (fun R L sup flo st wk pr fs =>
    now (len R) fun r => now (Nat.add (Nat.add r (len L)) 3) fun n =>
    Nat.blt n 63 &&& right R &&& left L &&& priorOK (labels R L) prior pr n &&&
    supAll n (labels R L) sup 0 0 0 0 fun x y t =>
    strictAll p (labels R L) n st 0 (Nat.add x (Nat.mul flo (Nat.add (aft 1) (neg 0)))) y
      (Nat.add t (Nat.mul 2 flo)) fun p' x y t =>
    weakAll p n wk 0 x y t fun m x y t =>
    Nat.blt t off &&& Nat.blt m p' &&&
    now (Nat.div (Nat.sub (Nat.mul (Nat.sub p' m) (Nat.sub p' m)) 1) (Nat.mul D D)) fun M =>
    Nat.blt M (Nat.pow 2 254) &&&
    now (Nat.mod (Nat.add x (Nat.mul off ones)) big) fun X =>
    now (Nat.mod (Nat.add y (Nat.mul off ones)) big) fun Y =>
    Nat.beq (Nat.mod (Nat.shiftRight X (Nat.mul 256 n)) fld) off &&&
    Nat.beq (Nat.mod (Nat.shiftRight Y (Nat.mul 256 n)) fld) off &&&
    lengthOK pr r n M X Y fs (points (Nat.succ n) X Y)) l

/-! ## The case tree -/

/-- The case tree. The children of `rot` form a list made of `cons` and `nil`. -/
inductive Tree where
  | leaf (l : Leaf)
  | cmp (u v : V) (a b : Tree)
  | rot (R : Rot) (kids : Tree)
  | cons (a : Tree) (rest : Tree)
  | nil

/-- The branches of a rotation that are still to come, and those before them. -/
abbrev Mode := Option (List Br × List Br)

def Tree.check (D : ℕ) (B : List Br) (t : Tree) : Mode → List Ent → List (V × V) → Bool :=
  Tree.rec (motive := fun _ => Mode → List Ent → List (V × V) → Bool)
    (fun l m p prior => Option.rec (motive := fun _ => Bool) (l.check D p prior) (fun _ => false) m)
    (fun u v _ _ iha ihb m p prior => Option.rec (motive := fun _ => Bool)
      (iha none p ((u, v) :: prior) &&& ihb none p ((v, u) :: prior)) (fun _ => false) m)
    (fun R _ ih m p prior => Option.rec (motive := fun _ => Bool)
      (R.ok &&& nowB R B fun l => ih (some (l, [])) p prior) (fun _ => false) m)
    (fun _ _ iha ihr m p prior => Option.rec (motive := fun _ => Bool) false
      (fun x => List.casesOn (motive := fun _ => Bool) x.1 false fun b l =>
        iha none (⟨b, x.2⟩ :: p) prior &&& ihr (some (l, b :: x.2)) p prior) m)
    (fun m _ _ => Option.rec (motive := fun _ => Bool) false
      (fun x => List.casesOn (motive := fun _ => Bool) x.1 true fun _ _ => false) m) t

/-- Check a subtree that is reached by the rotations `p` and the comparisons `prior`. -/
def Tree.checkPart (D : ℕ) (B : List Br) (t : Tree) (p : List Sel) (prior : List (V × V)) : Bool :=
  nowP B p fun p => t.check D B none p prior

/-! The sizes, as powers. After this the long constants are hidden from the elaborator. -/

theorem fld_eq : fld = 2 ^ 256 := rfl
theorem big_eq : big = fld ^ 64 := by decide +kernel
attribute [irreducible] fld big
theorem ones_def : ones = (big - 1) / (fld - 1) := rfl
theorem off_eq : off = 2 ^ 112 := rfl
theorem top_eq : top = 2 ^ 255 := rfl

attribute [irreducible] ones off top

end

end MoserWorm.Polygon

end
