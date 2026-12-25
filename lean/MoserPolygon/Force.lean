module

public import MoserPolygon.Long
import Mathlib.Tactic

/-! # Adding inequalities -/

@[expose] public section

open Finset MoserWorm MoserWorm.UpperBound

namespace MoserWorm.Polygon

noncomputable section

/-! ## Contacts of a witness -/

section Contacts

variable {K : Set Plane} (W : NormalizedWitness K)

open Classical in
/-- The contact of a label. -/
def ct (u : V) : Fin (W.path.edges + 1) :=
  if u = ⟨0, 0, 0, 1⟩ then W.polygon.base
  else if u = ⟨0, 0, 0, 2⟩ then W.polygon.tip
  else if u = ⟨0, 0, 1, 0⟩ then W.top
  else (W.polygon.exists_support u.pl).choose

theorem ct_minus : ct W ⟨0, 0, 0, 1⟩ = W.polygon.base := by simp [ct]
theorem ct_plus : ct W ⟨0, 0, 0, 2⟩ = W.polygon.tip := by simp [ct]
theorem ct_top : ct W ⟨0, 0, 1, 0⟩ = W.top := by simp [ct]

theorem ct_supports (u : V) : W.polygon.Supports u.pl (ct W u) := by
  unfold ct
  split_ifs with h1 h2 h3
  · subst h1; intro j
    have := W.polygon.nonneg j
    have h0 : (W.polygon.vertex W.polygon.base).im = 0 := by rw [W.polygon.base_zero]; rfl
    simp only [V.pl, V.x, V.y, h0]; push_cast; linarith
  · subst h2; intro j
    have := W.polygon.nonneg j
    simp only [V.pl, V.x, V.y, W.polygon.tip_im]; push_cast; linarith
  · subst h3; intro j
    have := W.top_max j
    simp only [V.pl, V.x, V.y]; push_cast; linarith
  · exact (W.polygon.exists_support u.pl).choose_spec

/-- The contact point. -/
def cp (u : V) : Plane := W.polygon.vertex (ct W u)

theorem dot_le (u : V) (i : Fin (W.path.edges + 1)) :
    dot u (W.polygon.vertex i) ≤ dot u (cp W u) := ct_supports W u i

/-- The support value in direction `u`. -/
def hv (u : V) : ℝ := dot u (cp W u)

theorem hull_support (u : V) : support (convexHull ℝ W.vertices) u.pl = hv W u := by
  have hr : Set.range W.polygon.vertex = W.vertices := by
    refine Eq.trans ?_ W.path.range_eq
    congr 1; funext i; exact (W.vertex_eq i).symm
  have hne : W.vertices.Nonempty := hr ▸ Set.range_nonempty _
  have hC : IsCompact (convexHull ℝ W.vertices) := W.finite.isCompact_convexHull (𝕜 := ℝ)
  apply le_antisymm
  · rw [support_le_iff hC hne.convexHull]
    intro x hx
    have hs : W.vertices ⊆ {x | inner ℝ u.pl x ≤ hv W u} := by
      rw [← hr]
      rintro _ ⟨i, rfl⟩
      change inner ℝ u.pl _ ≤ _
      rw [inner_pl]; exact dot_le W u i
    have hc : Convex ℝ {x : Plane | inner ℝ u.pl x ≤ hv W u} :=
      convex_halfSpace_le ⟨fun a b => inner_add_right _ _ _, fun c a => inner_smul_right _ _ _⟩ _
    exact convexHull_min hs hc hx
  · rw [hv, ← inner_pl]
    refine le_support hC (subset_convexHull ℝ _ ?_) _
    rw [← hr]; exact ⟨_, rfl⟩

/-- A contact of `u` is also a contact of every vector in the same direction. -/
theorem par_value {x u : V} (h0 : crP x u = crN x u) (h : dtN x u < dtP x u) :
    dot x (cp W u) = hv W x := by
  have h0 : crR x u = 0 := by rw [← crP_sub, h0, sub_self]
  have h1 : 0 < x.x * u.x + x.y * u.y := by
    rw [← dtP_sub, sub_pos, Nat.cast_lt]; exact h
  have hu : 0 < u.x ^ 2 + u.y ^ 2 := by
    rcases eq_or_ne u.x 0 with hx | hx
    · rcases eq_or_ne u.y 0 with hy | hy
      · rw [hx, hy] at h1; simp at h1
      · positivity
    · positivity
  have hrel (p : Plane) : (u.x ^ 2 + u.y ^ 2) * dot x p = (x.x * u.x + x.y * u.y) * dot u p := by
    simp only [crR] at h0
    simp only [dot]
    linear_combination (u.y * p.re - u.x * p.im) * h0
  apply le_antisymm (dot_le W x _)
  have h2 := mul_le_mul_of_nonneg_left (dot_le W u (ct W x)) h1.le
  rw [← hrel, ← hrel] at h2
  exact le_of_mul_le_mul_left h2 hu

/-- The place of a contact on the path. -/
def rk (u : V) : ℕ := (ct W u).val

theorem rk_le (u : V) : rk W u ≤ W.path.edges := by
  have := (ct W u).isLt
  simp only [rk]; omega

end Contacts

/-! ## The state of a sum of inequalities -/

/-- a partial sum; the field `0` has no meaning -/
def val (q : ℕ → ℤ) (k : ℕ) : ℝ := if k = 0 then 0 else (q k : ℝ)

/-- `∑ force · contact` for forces with these partial sums -/
def ev (P : ℕ → Plane) (n : ℕ) (qx qy : ℕ → ℤ) : ℝ :=
  ∑ c ∈ range n, ((val qx (c + 1) - val qx c) * (P c).re + (val qy (c + 1) - val qy c) * (P c).im)

theorem val_add (q r : ℕ → ℤ) (k : ℕ) : val (fun k => q k + r k) k = val q k + val r k := by
  simp only [val]; split_ifs <;> simp
theorem val_mul (w : ℕ) (q : ℕ → ℤ) (k : ℕ) : val (fun k => w * q k) k = w * val q k := by
  simp only [val]; split_ifs <;> simp

theorem ev_step (P : ℕ → Plane) (n w : ℕ) (qx qy rx ry : ℕ → ℤ) :
    ev P n (fun k => qx k + w * rx k) (fun k => qy k + w * ry k) =
      ev P n qx qy + w * ev P n rx ry := by
  simp only [ev, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [val_add qx (fun k => w * rx k), val_add qx (fun k => w * rx k), val_mul, val_mul,
    val_add qy (fun k => w * ry k), val_add qy (fun k => w * ry k), val_mul, val_mul]
  ring

/-- partial sums for the force `(a - b)` on contact `z` -/
def cq (a b z k : ℕ) : ℤ := a * aftQ z k + b * negQ z k

theorem val_cq (a b z k : ℕ) : val (cq a b z) k = ((a : ℝ) - b) * if z < k then 1 else 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [val]
  · have : k ≠ 0 := by omega
    simp only [val, cq, aftQ, negQ, this, ite_false]
    split_ifs <;> push_cast <;> ring

theorem ev_cq (P : ℕ → Plane) {n z : ℕ} (hz : z < n) (v : V) :
    ev P n (cq v.a v.b z) (cq v.c v.d z) = dot v (P z) := by
  have hs (c : ℕ) : ((if z < c + 1 then 1 else 0 : ℝ) - if z < c then 1 else 0) =
      if c = z then 1 else 0 := by
    split_ifs <;> first | omega | norm_num
  simp only [ev, val_cq, ← mul_sub, hs]
  rw [sum_eq_single_of_mem z (Finset.mem_range.mpr hz) (fun c _ hc => by simp [hc])]
  simp [dot, V.x, V.y]

theorem cq_abs (a b z k : ℕ) : |cq a b z k| ≤ a + b := by
  have h1 : |aftQ z k| ≤ 1 := by simp only [aftQ]; split_ifs <;> simp
  have h2 : |negQ z k| ≤ 1 := by simp only [negQ]; split_ifs <;> simp
  calc |cq a b z k| ≤ |(a : ℤ) * aftQ z k| + |(b : ℤ) * negQ z k| := abs_add_le _ _
    _ = a * |aftQ z k| + b * |negQ z k| := by rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
    _ ≤ a * 1 + b * 1 := by gcongr
    _ = a + b := by ring

/-- The numbers `x`, `y`, `t` stand for a true inequality `E ≤ D ∑ force · contact`. -/
def State (P : ℕ → Plane) (n D x y t : ℕ) (E : ℝ) : Prop :=
  ∃ qx qy : ℕ → ℤ, Rep x qx ∧ Rep y qy ∧ (∀ k, |qx k| ≤ t ∧ |qy k| ≤ t) ∧ E ≤ D * ev P n qx qy

variable {P : ℕ → Plane} {n D x y t : ℕ} {E : ℝ}

theorem State.zero : State P n D 0 0 0 0 :=
  ⟨fun _ => 0, fun _ => 0, Rep.zero, Rep.zero, fun _ => by simp, by simp [ev, val]⟩

theorem State.mono {E' : ℝ} (h : State P n D x y t E) (hE : E' ≤ E) : State P n D x y t E' := by
  obtain ⟨qx, qy, h1, h2, h3, h4⟩ := h
  exact ⟨qx, qy, h1, h2, h3, hE.trans h4⟩

theorem State.add (h : State P n D x y t E) (hn : n < 63) {z : ℕ} (hz : z < n) (w : ℕ) (v : V) :
    State P n D (x + w * (v.a * aft z + v.b * neg z)) (y + w * (v.c * aft z + v.d * neg z))
      (t + w * (v.a + v.b + (v.c + v.d))) (E + w * (D * dot v (P z))) := by
  obtain ⟨qx, qy, h1, h2, h3, h4⟩ := h
  have ha := aft_rep z (by omega)
  have hb := neg_rep z (by omega)
  refine ⟨fun k => qx k + w * cq v.a v.b z k, fun k => qy k + w * cq v.c v.d z k,
    h1.add (((ha.mul v.a).add (hb.mul v.b)).mul w), h2.add (((ha.mul v.c).add (hb.mul v.d)).mul w),
    fun k => ?_, ?_⟩
  · have b1 := cq_abs v.a v.b z k
    have b2 := cq_abs v.c v.d z k
    have key (q c : ℤ) (s : ℕ) (hq : |q| ≤ t) (hc : |c| ≤ s) : |q + w * c| ≤ t + w * s :=
      calc |q + w * c| ≤ |q| + |(w : ℤ) * c| := abs_add_le _ _
        _ = |q| + w * |c| := by rw [abs_mul, Nat.abs_cast]
        _ ≤ t + w * s := by gcongr
    have p1 := Nat.cast_nonneg (α := ℤ) v.a
    have p2 := Nat.cast_nonneg (α := ℤ) v.b
    have p3 := Nat.cast_nonneg (α := ℤ) v.c
    have p4 := Nat.cast_nonneg (α := ℤ) v.d
    rw [Nat.cast_add, Nat.cast_mul]
    exact ⟨key _ _ _ (h3 k).1 (by push_cast; linarith), key _ _ _ (h3 k).2 (by push_cast; linarith)⟩
  · rw [ev_step, ev_cq P hz]
    linarith

def V.swap (v : V) : V := ⟨v.b, v.a, v.d, v.c⟩
theorem dot_swap (v : V) (p : Plane) : dot v.swap p = -dot v p := by
  simp only [dot, V.swap, V.x, V.y]; ring

/-! ## The loops of the checker -/

theorem supRow_spec (hn : n < 63) {i : ℕ} (hi : i < n) (v : V)
    (hv : ∀ j < n, dot v (P j) ≤ dot v (P i)) (l : List (ℕ × ℕ)) (f : ℕ → ℕ → ℕ → Bool)
    {x y t : ℕ} (h : State P n D x y t E) (hc : supRow n i v.a v.b v.c v.d l x y t f = true) :
    ∃ x y t, State P n D x y t E ∧ f x y t = true := by
  induction l generalizing x y t with
  | nil => exact ⟨x, y, t, h, hc⟩
  | cons q l ih =>
    obtain ⟨j, w⟩ := q
    have hc' : (Nat.blt j n && supRow n i v.a v.b v.c v.d l
      (x + w * (v.a * (aft i + neg j) + v.b * (neg i + aft j)))
      (y + w * (v.c * (aft i + neg j) + v.d * (neg i + aft j)))
      (t + 2 * (w * (v.a + v.b + (v.c + v.d)))) f) = true := by rw [← both_eq]; exact hc
    simp only [Bool.and_eq_true, Nat.blt_eq] at hc'
    refine ih ?_ hc'.2
    have h2 := (h.add hn hi w v).add hn hc'.1 w v.swap
    rw [dot_swap] at h2
    have e1 : x + w * (v.a * aft i + v.b * neg i) + w * (v.swap.a * aft j + v.swap.b * neg j) =
        x + w * (v.a * (aft i + neg j) + v.b * (neg i + aft j)) := by simp only [V.swap]; ring
    have e2 : y + w * (v.c * aft i + v.d * neg i) + w * (v.swap.c * aft j + v.swap.d * neg j) =
        y + w * (v.c * (aft i + neg j) + v.d * (neg i + aft j)) := by simp only [V.swap]; ring
    have e3 : t + w * (v.a + v.b + (v.c + v.d)) + w * (v.swap.a + v.swap.b + (v.swap.c + v.swap.d)) =
        t + 2 * (w * (v.a + v.b + (v.c + v.d))) := by simp only [V.swap]; ring
    rw [e1, e2, e3] at h2
    refine h2.mono ?_
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hv j hc'.1)
      (Nat.cast_nonneg (α := ℝ) D)) (Nat.cast_nonneg (α := ℝ) w)
    linarith

theorem supAll_spec (hn : n < 63) {f : ℕ → ℕ → ℕ → Bool} (A : List V) (i : ℕ)
    (hA : i + A.length = n)
    (hv : ∀ k < A.length, ∀ j < n, dot (nth A V.zero k) (P j) ≤ dot (nth A V.zero k) (P (i + k)))
    (ls : List (List (ℕ × ℕ))) {x y t : ℕ} (h : State P n D x y t E)
    (hc : supAll n A ls i x y t f = true) : ∃ x y t, State P n D x y t E ∧ f x y t = true := by
  induction A generalizing i ls x y t with
  | nil => exact ⟨x, y, t, h, hc⟩
  | cons v A ih => cases ls with
    | nil => exact ⟨x, y, t, h, hc⟩
    | cons l ls =>
      have hc' : supRow n i v.a v.b v.c v.d l x y t
        (fun x y t => supAll n A ls (i + 1) x y t f) = true := hc
      simp only [List.length_cons] at hA
      obtain ⟨x', y', t', h1, h2⟩ := supRow_spec hn (by omega) v
        (fun j hj => by have := hv 0 (by simp) j hj; exact this) l _ h hc'
      exact ih (i + 1) (by omega) (fun k hk j hj => by
        have := hv (k + 1) (by simpa using hk) j hj
        rwa [show i + (k + 1) = i + 1 + k by ring] at this) ls h1 h2

section Rows

variable {K : Set Plane} (W : NormalizedWitness K)

/-- The sum of the support values of some vectors. -/
def sumV (vs : List V) : ℝ := (vs.map (hv W)).sum

variable (A : List V) (hP : ∀ z, P z = cp W (nth A V.zero z))

include hP

theorem strictRow_spec (hn : n < 63) (w : ℕ) (vs : List V) (zs : List ℕ) {f : ℕ → ℕ → ℕ → Bool}
    {x y t : ℕ} {E : ℝ} (h : State P n D x y t E) (hc : strictRow A n w vs zs x y t f = true) :
    ∃ x y t, State P n D x y t (E + w * (D * sumV W vs)) ∧ f x y t = true := by
  induction vs generalizing zs x y t E with
  | nil => cases zs with
    | nil => exact ⟨x, y, t, h.mono (by simp [sumV]), hc⟩
    | cons z zs => exact absurd hc (by simp [strictRow])
  | cons v vs ih => cases zs with
    | nil => exact absurd hc (by simp [strictRow])
    | cons z zs =>
      have hc' : (Nat.blt z n && (Nat.beq (crN v (nth A V.zero z)) (crP v (nth A V.zero z)) &&
        (Nat.blt (dtN v (nth A V.zero z)) (dtP v (nth A V.zero z)) &&
        strictRow A n w vs zs (x + w * (v.a * aft z + v.b * neg z))
          (y + w * (v.c * aft z + v.d * neg z)) (t + w * (v.a + v.b + (v.c + v.d))) f))) = true := by
        rw [← both_eq, ← both_eq, ← both_eq]; exact hc
      simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hc'
      obtain ⟨hz, h1, h2, h3⟩ := hc'
      have h4 := h.add hn hz w v
      rw [hP, par_value W h1.symm h2] at h4
      obtain ⟨x', y', t', h5, h6⟩ := ih zs h4 h3
      refine ⟨x', y', t', h5.mono (le_of_eq ?_), h6⟩
      simp only [sumV, List.map_cons, List.sum_cons]; ring

theorem weakRow_spec (hn : n < 63) (w : ℕ) (vs : List V) (zs : List ℕ) {f : ℕ → ℕ → ℕ → Bool}
    {x y t : ℕ} {E : ℝ} (h : State P n D x y t E) (hc : weakRow n w vs zs x y t f = true) :
    ∃ x y t, State P n D x y t (E - w * (D * sumV W vs)) ∧ f x y t = true := by
  induction vs generalizing zs x y t E with
  | nil => cases zs with
    | nil => exact ⟨x, y, t, h.mono (by simp [sumV]), hc⟩
    | cons z zs => exact absurd hc (by simp [weakRow])
  | cons v vs ih => cases zs with
    | nil => exact absurd hc (by simp [weakRow])
    | cons z zs =>
      have hc' : (Nat.blt z n && weakRow n w vs zs (x + w * (v.a * neg z + v.b * aft z))
          (y + w * (v.c * neg z + v.d * aft z)) (t + w * (v.a + v.b + (v.c + v.d))) f) = true := by
        rw [← both_eq]; exact hc
      simp only [Bool.and_eq_true, Nat.blt_eq] at hc'
      have h4 := h.add hn hc'.1 w v.swap
      rw [dot_swap] at h4
      have e1 : x + w * (v.swap.a * aft z + v.swap.b * neg z) = x + w * (v.a * neg z + v.b * aft z) := by
        simp only [V.swap]; ring
      have e2 : y + w * (v.swap.c * aft z + v.swap.d * neg z) = y + w * (v.c * neg z + v.d * aft z) := by
        simp only [V.swap]; ring
      have e3 : t + w * (v.swap.a + v.swap.b + (v.swap.c + v.swap.d)) =
          t + w * (v.a + v.b + (v.c + v.d)) := by simp only [V.swap]; ring
      rw [e1, e2, e3] at h4
      obtain ⟨x', y', t', h5, h6⟩ := ih zs h4 hc'.2
      refine ⟨x', y', t', h5.mono ?_, h6⟩
      have h7 : dot v (P z) ≤ hv W v := by rw [hP]; exact dot_le W v _
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h7
        (Nat.cast_nonneg (α := ℝ) D)) (Nat.cast_nonneg (α := ℝ) w)
      simp only [sumV, List.map_cons, List.sum_cons]
      linarith

/-- The branch `e.s` is too wide, and the earlier branches `e.w` are not. -/
def EntOK (D : ℕ) (e : Ent) : Prop :=
  (e.s.G : ℝ) ≤ D * sumV W e.s.vs ∧ ∀ b ∈ e.w, D * sumV W b.vs ≤ (b.G : ℝ)

theorem strictAll_spec (hn : n < 63) {p : List Ent} (hp : ∀ e ∈ p, EntOK W D e)
    (l : List (ℕ × ℕ × List ℕ)) {f : ℕ → ℕ → ℕ → ℕ → Bool} {g x y t : ℕ} {E : ℝ}
    (h : State P n D x y t E) (hc : strictAll p A n l g x y t f = true) :
    ∃ g' x y t : ℕ, State P n D x y t (E + g' - g) ∧ f g' x y t = true := by
  induction l generalizing g x y t E with
  | nil => exact ⟨g, x, y, t, h.mono (by linarith), hc⟩
  | cons q l ih =>
    obtain ⟨e, he, h1⟩ := at'_spec hc
    obtain ⟨x', y', t', h2, h3⟩ := strictRow_spec W A hP hn q.2.1 e.s.vs q.2.2 h h1
    obtain ⟨g', x'', y'', t'', h4, h5⟩ := ih (g := g + q.2.1 * e.s.G) h2 h3
    refine ⟨g', x'', y'', t'', h4.mono ?_, h5⟩
    have := mul_le_mul_of_nonneg_left (hp e he).1 (Nat.cast_nonneg (α := ℝ) q.2.1)
    push_cast; linarith

theorem weakAll_spec (hn : n < 63) {p : List Ent} (hp : ∀ e ∈ p, EntOK W D e)
    (l : List (ℕ × ℕ × ℕ × List ℕ)) {f : ℕ → ℕ → ℕ → ℕ → Bool} {g x y t : ℕ} {E : ℝ}
    (h : State P n D x y t E) (hc : weakAll p n l g x y t f = true) :
    ∃ g' x y t : ℕ, State P n D x y t (E - g' + g) ∧ f g' x y t = true := by
  induction l generalizing g x y t E with
  | nil => exact ⟨g, x, y, t, h.mono (by linarith), hc⟩
  | cons q l ih =>
    obtain ⟨e, he, h1⟩ := at'_spec hc
    obtain ⟨b, hb, h1⟩ := at'_spec h1
    obtain ⟨x', y', t', h2, h3⟩ := weakRow_spec W A hP hn q.2.2.1 b.vs q.2.2.2 h h1
    obtain ⟨g', x'', y'', t'', h4, h5⟩ := ih (g := g + q.2.2.1 * b.G) h2 h3
    refine ⟨g', x'', y'', t'', h4.mono ?_, h5⟩
    have := mul_le_mul_of_nonneg_left ((hp e he).2 b hb) (Nat.cast_nonneg (α := ℝ) q.2.2.1)
    push_cast; linarith

end Rows

end

end MoserWorm.Polygon

end
