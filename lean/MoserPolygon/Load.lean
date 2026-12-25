module

public import MoserPolygon.Shape
public meta import Lean

/-!
# Reading the case tree

The commands below read a case tree from a text file and build the terms that
the kernel checks. Nothing here needs to be trusted: a mistake would only make
the kernel reject a proof.
-/

public meta section

namespace MoserWorm.Polygon.Load

open Lean Elab Command Meta

inductive N where
  | leaf (e : Expr)
  | cmp (u v : Expr) (a b : N)
  | rot (r : Expr) (kids : Array N)
  /-- a subtree that is stored in another file -/
  | part
  deriving Inhabited

def nat (n : Nat) : Expr := mkRawNatLit n
def tNat : Expr := mkConst ``Nat
def tV : Expr := mkConst ``V
def pair (a b x y : Expr) : Expr :=
  mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) a b x y
def prod (a b : Expr) : Expr := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) a b
def list (t : Expr) (l : List Expr) : Expr :=
  l.foldr (fun x s => mkApp3 (mkConst ``List.cons [Level.zero]) t x s)
    (mkApp (mkConst ``List.nil [Level.zero]) t)
def vec (x y : Int) : Expr :=
  mkApp4 (mkConst ``V.mk) (nat x.toNat) (nat (-x).toNat) (nat y.toNat) (nat (-y).toNat)
def tNats : Expr := mkApp (mkConst ``List [Level.zero]) tNat

structure S where
  tok : Array Substring.Raw
  pos : Nat := 0
  /-- the table of vectors at the start of the file -/
  tab : Array Expr := #[]

abbrev P := StateM S

def next : P Substring.Raw := modifyGet fun s => (s.tok[s.pos]!, { s with pos := s.pos + 1 })
def num : P Int := do return (← next).toString.toInt!
/-- A natural number, where `12e3` stands for `12000`. -/
def nm : P Nat := do
  match (← next).toString.splitOn "e" with
  | [a] => return a.toNat!
  | [a, b] => return a.toNat! * 10 ^ b.toNat!
  | _ => return 0
def many {α} (n : Nat) (p : P α) : P (List α) := do
  let mut a := #[]
  for _ in [0:n] do a := a.push (← p)
  return a.toList
def pvec : P Expr := do
  let i ← nm
  return (← get).tab[i]!
def table : P Unit := do
  let l ← many (← nm) (do return vec (← num) (← num))
  modify fun s => { s with tab := l.toArray }

def t2 : Expr := prod tNat tNat
def tl (t : Expr) : Expr := mkApp (mkConst ``List [Level.zero]) t
def nats : P Expr := do return list tNat ((← many (← nm) nm).map nat)
def pairs : P Expr := do
  return list t2 (← many (← nm) (do return pair tNat tNat (nat (← nm)) (nat (← nm))))

def pleaf : P Expr := do
  let r ← nm
  let l ← nm
  let R ← many r pvec
  let L ← many l pvec
  let sup ← many (← nm) pairs
  let flo ← nm
  let s1 := prod tNat tNats
  let s2 := prod tNat s1
  let s3 := prod tNat s2
  let st ← many (← nm) (do
    let e ← nm; let w ← nm; let z ← nats
    return pair tNat s1 (nat e) (pair tNat tNats (nat w) z))
  let wk ← many (← nm) (do
    let e ← nm; let q ← nm; let w ← nm; let z ← nats
    return pair tNat s2 (nat e) (pair tNat s1 (nat q) (pair tNat tNats (nat w) z)))
  let pr ← pairs
  let fs ← many (← nm) nats
  return mkApp (mkConst ``Tree.leaf) (mkAppN (mkConst ``Leaf.mk) #[list tV R, list tV L,
    list (tl t2) sup, nat flo, list s2 st, list s3 wk, pr, list tNats fs])

def prot : P Expr := do
  let c ← num; let s ← num; let d ← num
  return mkApp2 (mkConst ``Rot.mk) (vec c s) (nat d.toNat)

partial def tree (m : Nat) : P N := do
  match (← next).toString with
  | "R" => return .rot (← prot) (← many m (tree m)).toArray
  | "C" => return .cmp (← pvec) (← pvec) (← tree m) (← tree m)
  | "P" => return .part
  | _ => return .leaf (← pleaf)

partial def N.expr : N → Expr
  | .leaf e => e
  | .part => mkConst ``Tree.nil
  | .cmp u v a b => mkApp4 (mkConst ``Tree.cmp) u v a.expr b.expr
  | .rot r k => mkApp2 (mkConst ``Tree.rot) r
      (k.foldr (fun x s => mkApp2 (mkConst ``Tree.cons) x.expr s) (mkConst ``Tree.nil))

def tokens (s : String) : Array Substring.Raw :=
  ((s.map fun c => if c == '\n' then ' ' else c).toRawSubstring.splitOn " ").toArray

/-- The upper part of the tree. -/
def parseTop (s : String) (m : Nat) : N :=
  (do table; tree m : P N).run { tok := tokens s } |>.1

/-- A file with the subtrees `a, a + 1, …`. -/
def parsePart (s : String) (m : Nat) : Nat × List N :=
  (do let a ← nm
      let k ← nm
      table
      return (a, ← many k (tree m)) : P (Nat × List N)).run { tok := tokens s } |>.1

def tSel : Expr := prod (mkConst ``Rot) tNat
def tPri : Expr := prod tV tV

/-- A tree together with the choices that lead to it. -/
structure Place where
  t : N
  p : List Expr := []
  pr : List Expr := []
  deriving Inhabited

def Place.kids (x : Place) : Array Place :=
  match x.t with
  | .leaf _ => #[]
  | .part => #[]
  | .cmp u v a b => #[⟨a, x.p, pair tV tV u v :: x.pr⟩, ⟨b, x.p, pair tV tV v u :: x.pr⟩]
  | .rot r k => k.mapIdx fun i y => ⟨y, pair (mkConst ``Rot) tNat r (nat i) :: x.p, x.pr⟩

/-- The places of the subtrees in other files, from left to right. -/
partial def Place.parts (x : Place) : Array Place :=
  match x.t with
  | .part => #[x]
  | _ => x.kids.foldl (fun s y => s ++ y.parts) #[]

/-- Names used for one polygon. `D`, `B` and `K` are constants, `hD` proves `0 < D`. -/
structure Ctx where
  base : Name
  D : Expr := mkConst (base ++ `D)
  B : Expr := mkConst (base ++ `B)
  K : Expr := mkConst (base ++ `K)
  hD : Expr := mkConst (base ++ `D_pos)

def tW (c : Ctx) : Expr := mkApp (mkConst ``UpperBound.NormalizedWitness) c.K
def noMode : Expr := mkApp (mkConst ``Option.none [Level.zero]) tSel
def holds (c : Ctx) (W mode p pr : Expr) : Expr :=
  mkAppN (mkConst ``Holds) #[c.K, W, c.D, c.B, mode, p, pr]

def addThm (n : Name) (type value : Expr) : CommandElabM Unit :=
  liftCoreM <| addDecl <| .thmDecl { name := n, levelParams := [], type, value }

/-- Check part `i` with the kernel. -/
def provePart (c : Ctx) (i : Nat) (x : Place) : CommandElabM Unit := do
  let n := c.base ++ .mkSimple s!"case{i}"
  let d : DefinitionVal := { name := n, levelParams := [], type := mkConst ``Tree, value := x.t.expr, hints := .abbrev, safety := .safe }
  liftCoreM <| addDecl <| .defnDecl d
  let p := list tSel x.p
  let pr := list tPri x.pr
  let chk := mkAppN (mkConst ``Tree.checkPart) #[c.D, c.B, mkConst n, p, pr]
  let tru := mkConst ``Bool.true
  let bool := mkConst ``Bool
  let okT := mkApp3 (mkConst ``Eq [.succ .zero]) bool chk tru
  addThm (n.appendAfter "_ok") okT (mkApp2 (mkConst ``Eq.refl [.succ .zero]) bool tru)
  addThm (n.appendAfter "_holds") (.forallE `W (tW c) (holds c (.bvar 0) noMode p pr) .default)
    (.lam `W (tW c) (mkAppN (mkConst ``Holds.of_check)
      #[c.K, .bvar 0, c.D, c.B, pr, p, c.hD, mkConst n, mkConst (n.appendAfter "_ok")])
      .default)

/-- Put the parts together. Returns the proof for this tree and the next part number. -/
partial def assemble (c : Ctx) (x : Place) (i : Nat) (nm : Name) :
    CommandElabM (Expr × Nat) := do
  if let .part := x.t then return (mkConst (c.base ++ .mkSimple s!"case{i}_holds"), i + 1)
  let p := list tSel x.p
  let pr := list tPri x.pr
  let W : Expr := .bvar 0
  let mut proofs := #[]
  let mut j := i
  for y in x.kids, k in [0:1000] do
    let (e, j') ← assemble c y j (nm.appendAfter s!"_{k}")
    proofs := proofs.push (mkApp e W)
    j := j'
  let val ← match x.t with
    | N.cmp u v _ _ => pure (mkAppN (mkConst ``Holds.cmp)
        #[c.K, W, c.D, c.B, pr, p, u, v, proofs[0]!, proofs[1]!])
    | N.rot r _ =>
      let m := proofs.size
      let tru := mkConst ``Bool.true
      let refl := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) tru
      let mut e := mkAppN (mkConst ``Holds.nil) #[c.K, W, c.D, c.B, pr, p, r, nat m, refl]
      for k' in [0:m] do
        let k := m - 1 - k'
        e := mkAppN (mkConst ``Holds.cons) #[c.K, W, c.D, c.B, pr, p, r, nat k, proofs[k]!, e]
      pure (mkAppN (mkConst ``Holds.rot) #[c.K, W, c.D, c.B, pr, p, r, refl, e])
    | _ => throwError "leaf"
  addThm nm (.forallE `W (tW c) (holds c W noMode p pr) .default) (.lam `W (tW c) val .default)
  return (mkConst nm, j)

/-- `check_cases base "dir" m k` checks the subtrees in `dir/k.txt`. A rotation has `m` children. -/
elab "check_cases " base:ident dir:str m:num k:num : command => do
  let d := dir.getString
  let ps := Place.parts { t := parseTop (← IO.FS.readFile s!"{d}/top.txt") m.getNat }
  let (a, ts) := parsePart (← IO.FS.readFile s!"{d}/{k.getNat}.txt") m.getNat
  let mut i := a
  for t in ts do
    provePart { base := `MoserWorm.Polygon ++ base.getId } i { ps[i]! with t }
    i := i + 1

/-- `assemble_cases base "dir" m` proves `base.holds` from the checked subtrees. -/
elab "assemble_cases " base:ident dir:str m:num : command => do
  let t := parseTop (← IO.FS.readFile s!"{dir.getString}/top.txt") m.getNat
  let b := `MoserWorm.Polygon ++ base.getId
  discard <| assemble { base := b } { t } 0 (b ++ `holds)

end MoserWorm.Polygon.Load

end
