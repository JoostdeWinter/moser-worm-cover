module

public import MoserPolygon.Length
import Mathlib.Tactic

/-!
# Why a checked case tree is a proof

A curve that does not fit gives a `NormalizedWitness` (file `FiniteArcReduction`): a
convex polygon whose corners are visited by a shortest path of length at most one.
Every label gets a contact, which is a corner that is farthest in its direction.
-/

@[expose] public section

open Finset MoserWorm MoserWorm.UpperBound

namespace MoserWorm.Polygon

noncomputable section

/-! ## The visited contacts form an interval -/

theorem prefix_cases {kR kL : ℕ} (t : ContactIndex kR kL → ℕ)
    (hprefix : ∀ r, IsBoundaryInterval (completedPrefix t r))
    (hminus : t (floorMinus kR kL) < t (topIndex kR kL))
    (hplus : t (topIndex kR kL) < t (floorPlus kR kL)) (r : ℕ) :
    (∃ lo hi, kR + 3 ≤ lo ∧ lo ≤ hi ∧ hi ≤ kR + kL + 3 ∧
      ∀ x : ContactIndex kR kL, t x ≤ r ↔ lo ≤ x.val ∧ x.val < hi) ∨
    (∃ lo hi, 1 ≤ lo ∧ lo ≤ hi ∧ (hi ≤ kR + 2 ∨ lo = 1 ∧ hi ≤ kR + kL + 3) ∧
      ∀ x : ContactIndex kR kL, r < t x ↔ lo ≤ x.val ∧ x.val < hi) := by
  obtain ⟨p, q, hp, hq, hsR, hsL⟩ := exists_contact_split t hprefix hminus hplus
  obtain ⟨hR, hL⟩ := contact_rank_bounds t hprefix hminus hplus
  have hm (x : ContactIndex kR kL) : x ∈ completedPrefix t r ↔ t x ≤ r := Iff.rfl
  by_cases hne : (completedPrefix t r).Nonempty
  swap
  · refine Or.inl ⟨kR + 3, kR + 3, le_rfl, le_rfl, by omega, fun x => ?_⟩
    constructor
    · intro h; exact absurd ⟨x, h⟩ hne
    · intro h; omega
  by_cases hpr : (completedPrefix t r)ᶜ.Nonempty
  swap
  · refine Or.inr ⟨1, 1, le_rfl, le_rfl, Or.inl (by omega), fun x => ?_⟩
    constructor
    · intro h; exact absurd ⟨x, fun hx => absurd ((hm x).mp hx) (by omega)⟩ hpr
    · intro h; omega
  have hfour := completedPrefix_four_families t hprefix hminus hplus (p := p) (q := q)
    (pLo := 0) (pHi := kR) (qLo := 0) (qHi := kL) hp hq (Nat.zero_le _) hp (Nat.zero_le _) hq
    hsR hsL r hne hpr
  have v0 : (floorMinus kR kL).val = 0 := rfl
  have v1 : (floorPlus kR kL).val = 1 := rfl
  have vt : (topIndex kR kL).val = kR + 2 := rfl
  rcases hfour with h | h
  · have hS (x : ContactIndex kR kL) := (hm x).symm
    rcases h with ⟨a, b, ha, hab, hb, he⟩ | ⟨j, hj, he⟩ | ⟨s, _, hs, he⟩ | ⟨a, b, hab, hb, he⟩
    · refine Or.inl ⟨kR + 3 + a, kR + 3 + b, by omega, by omega, by omega, fun x => ?_⟩
      rw [hS, he]; rfl
    · refine Or.inr ⟨1, kR + 3 + j, le_rfl, by omega, Or.inr ⟨rfl, by omega⟩, fun x => ?_⟩
      rw [← not_le, hS, he]
      change ¬(x.val = 0 ∨ kR + 3 + j ≤ x.val) ↔ _
      omega
    · exfalso
      have h1 : t (floorPlus kR kL) ≤ r := by
        rw [hS, he]; exact Or.inl v1
      have h0 : ¬ t (floorMinus kR kL) ≤ r := by
        rw [hS, he]; change ¬((floorMinus kR kL).val = 1 ∨ 2 ≤ (floorMinus kR kL).val ∧ _); omega
      omega
    · exfalso
      obtain ⟨x, hx⟩ := hne
      have hx' : 2 + a ≤ x.val ∧ x.val < 2 + b := by rw [he] at hx; exact hx
      have hxr : t x ≤ r := (hm x).mp hx
      have hge := hR ⟨x.val - 2, by omega⟩
      have hxe : rightIndex kL (⟨x.val - 2, by omega⟩ : Fin kR) = x :=
        Fin.ext (by change x.val - 2 + 2 = x.val; omega)
      rw [hxe] at hge
      have htop : t (topIndex kR kL) ≤ r := hge.trans hxr
      rw [hS, he] at htop
      have : 2 + a ≤ (topIndex kR kL).val ∧ (topIndex kR kL).val < 2 + b := htop
      omega
  · have hS (x : ContactIndex kR kL) : r < t x ↔ x ∈ (completedPrefix t r)ᶜ := by
      rw [Set.mem_compl_iff, hm, not_le]
    rcases h with ⟨a, b, ha, hab, hb, he⟩ | ⟨j, hj, he⟩ | ⟨s, _, hs, he⟩ | ⟨a, b, hab, hb, he⟩
    · exfalso
      obtain ⟨x, hx⟩ := hpr
      have hx' : kR + 3 + a ≤ x.val ∧ x.val < kR + 3 + b := by rw [he] at hx; exact hx
      have hxr : r < t x := (hS x).mpr hx
      have hle := hL ⟨x.val - (kR + 3), by omega⟩
      have hxe : leftIndex kR (⟨x.val - (kR + 3), by omega⟩ : Fin kL) = x :=
        Fin.ext (by change kR + 3 + (x.val - (kR + 3)) = x.val; omega)
      rw [hxe] at hle
      have htop : r < t (topIndex kR kL) := hxr.trans_le hle
      rw [hS, he] at htop
      have : kR + 3 + a ≤ (topIndex kR kL).val ∧ (topIndex kR kL).val < kR + 3 + b := htop
      omega
    · exfalso
      have h0 : r < t (floorMinus kR kL) := by
        rw [hS, he]; exact Or.inl v0
      have h1 : ¬ r < t (floorPlus kR kL) := by
        rw [hS, he]; change ¬((floorPlus kR kL).val = 0 ∨ _ ≤ (floorPlus kR kL).val); omega
      omega
    · refine Or.inr ⟨1, 2 + s, le_rfl, by omega, Or.inl (by omega), fun x => ?_⟩
      rw [hS, he]
      change (x.val = 1 ∨ 2 ≤ x.val ∧ x.val < 2 + s) ↔ _
      omega
    · refine Or.inr ⟨2 + a, 2 + b, by omega, by omega, Or.inl (by omega), fun x => ?_⟩
      rw [hS, he]; rfl

section Witness

variable {K : Set Plane} (W : NormalizedWitness K)

/-- At each moment the visited contacts, or the others, form an interval. -/
theorem visited_interval {R L : List V} (hR : Turns 1 R) (hL : Turns (-1) L) (r : ℕ) :
    let t : ContactIndex R.length L.length → ℕ := fun c => rk W (nth (labels R L) V.zero c.val)
    (∃ lo hi, R.length + 3 ≤ lo ∧ lo ≤ hi ∧ hi ≤ R.length + L.length + 3 ∧
      ∀ x, t x ≤ r ↔ lo ≤ x.val ∧ x.val < hi) ∨
    (∃ lo hi, 1 ≤ lo ∧ lo ≤ hi ∧ (hi ≤ R.length + 2 ∨ lo = 1 ∧ hi ≤ R.length + L.length + 3) ∧
      ∀ x, r < t x ↔ lo ≤ x.val ∧ x.val < hi) := by
  intro t
  have fR : ∀ v ∈ R, 0 < v.x := fun v hv => by simpa using hR.1 v hv
  have fL : ∀ v ∈ L, v.x < 0 := fun v hv => by have := hL.1 v hv; linarith
  let contact : ContactIndex R.length L.length → Fin (W.path.edges + 1) :=
    fun c => ct W (nth (labels R L) V.zero c.val)
  have c0 : contact (floorMinus _ _) = W.polygon.base := ct_minus W
  have c1 : contact (floorPlus _ _) = W.polygon.tip := ct_plus W
  have ctp : contact (topIndex _ _) = W.top := by
    change ct W (nth _ _ (R.length + 2)) = _
    rw [labels_top, ct_top]
  refine prefix_cases t (fun r => ?_) ?_ ?_ r
  · exact W.support_completed_prefix contact c0 c1 ctp
      (fun i => (R[i.val]).pl) (fun j => (L[j.val]).pl)
      (fun i => fR _ (List.getElem_mem _)) (fun j => fL _ (List.getElem_mem _))
      (fun i j hij => List.pairwise_iff_getElem.mp hR.2 _ _ i.isLt j.isLt hij)
      (fun i j hij => List.pairwise_iff_getElem.mp hL.2 _ _ i.isLt j.isLt hij)
      (fun i => by
        change W.polygon.Supports _ (ct W (nth _ _ (i.val + 2)))
        rw [labels_right _ _ _ _ i.isLt]; exact ct_supports W _)
      (fun j => by
        change W.polygon.Supports _ (ct W (nth _ _ (R.length + 3 + j.val)))
        rw [labels_left _ _ _ _ j.isLt]; exact ct_supports W _) r
  · change (contact _).val < (contact _).val
    rw [c0, ctp]; exact W.base_before_top
  · change (contact _).val < (contact _).val
    rw [c1, ctp]; exact W.top_before_tip

/-! ## A final case is impossible -/

theorem val_pos {q : ℕ → ℤ} {k : ℕ} (hk : 1 ≤ k) : val q k = q k := by
  simp only [val]; rw [ite_eq_right (by omega)]

theorem length_bound {n : ℕ} (hn : 1 ≤ n) (t : ℕ → ℕ) (P : ℕ → Plane) (qx qy : ℕ → ℤ)
    (hP : ∀ k < n, P k = natExt W.path.vertex (t k)) (ht : ∀ k < n, t k ≤ W.path.edges)
    (h0 : qx n = 0 ∧ qy n = 0) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hF : ∀ j, ∃ lo hi, 1 ≤ lo ∧ lo ≤ hi ∧ hi ≤ n ∧
      ((∀ k < n, t k ≤ j ↔ lo ≤ k ∧ k < hi) ∨ (∀ k < n, ¬ t k ≤ j ↔ lo ≤ k ∧ k < hi)) ∧
      ((qx hi : ℝ) - qx lo) ^ 2 + ((qy hi : ℝ) - qy lo) ^ 2 ≤ ρ ^ 2) :
    ev P n qx qy ≤ ρ := by
  let fo (q : ℕ → ℤ) (k : ℕ) : ℝ := val q (k + 1) - val q k
  let f : Fin n → Plane := fun k => ⟨fo qx k.val, fo qy k.val⟩
  let v := natExt W.path.vertex
  have hre (s : Finset (Fin n)) : (∑ k ∈ s, f k).re = ∑ k ∈ s, fo qx k.val := by
    rw [Complex.re_sum]
  have him (s : Finset (Fin n)) : (∑ k ∈ s, f k).im = ∑ k ∈ s, fo qy k.val := by
    rw [Complex.im_sum]
  have htot (q : ℕ → ℤ) (h : q n = 0) : ∑ k ∈ range n, fo q k = 0 := by
    simp only [fo]
    rw [sum_range_sub, val_pos hn, h]; simp [val]
  have hbal : ∑ k, f k = 0 := by
    apply Complex.ext
    · rw [hre, ← Finset.sum_range (fun k => fo qx k), htot qx h0.1]; rfl
    · rw [him, ← Finset.sum_range (fun k => fo qy k), htot qy h0.2]; rfl
  have hev : ev P n qx qy = ∑ k : Fin n, inner ℝ (f k) (v (t k.val)) := by
    rw [ev, Finset.sum_range]
    refine sum_congr rfl fun k _ => ?_
    rw [inner_plane, hP _ k.isLt]
  have hfil (g : ℕ → ℝ) (j : ℕ) : (∑ k : Fin n with t k.val ≤ j, g k.val) =
      ∑ k ∈ range n with t k ≤ j, g k := by
    rw [sum_filter, sum_filter, Finset.sum_range]
  -- the sum of the forces on an interval
  have hico (q : ℕ → ℤ) (lo hi : ℕ) (h1 : 1 ≤ lo) (hlo : lo ≤ hi) (hhi : hi ≤ n) (Q : ℕ → Prop)
      [DecidablePred Q] (hQ : ∀ k < n, Q k ↔ lo ≤ k ∧ k < hi) :
      (∑ k ∈ range n with Q k, fo q k) = (q hi : ℝ) - q lo := by
    have : (range n).filter Q = Ico lo hi := by
      ext k
      simp only [mem_filter, Finset.mem_range, mem_Ico]
      constructor
      · rintro ⟨hk, hq⟩; exact (hQ k hk).mp hq
      · intro hk; exact ⟨by omega, (hQ k (by omega)).mpr hk⟩
    rw [this]
    simp only [fo]
    rw [sum_Ico_sub (fun k => val q k) hlo, val_pos (by omega), val_pos h1]
  rw [hev, completed_prefix_telescope f (fun k => t k.val) v W.path.edges
    (fun k => ht _ k.isLt) hbal]
  have hstep (j : ℕ) : inner ℝ (-prefixForce f (fun k => t k.val) j) (v (j + 1) - v j) ≤
      ρ * dist (v j) (v (j + 1)) := by
    refine (real_inner_le_norm _ _).trans ?_
    rw [norm_neg, dist_comm, dist_eq_norm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (sq_le_sq₀ (norm_nonneg _) hρ).mp ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    have h1 : (prefixForce f (fun k => t k.val) j).re = _ := hre _
    have h2 : (prefixForce f (fun k => t k.val) j).im = _ := him _
    rw [h1, h2, hfil (fun k => fo qx k), hfil (fun k => fo qy k)]
    obtain ⟨lo, hi, a1, a2, a3, a4, a5⟩ := hF j
    rcases a4 with a4 | a4
    · rw [hico qx lo hi a1 a2 a3 _ a4, hico qy lo hi a1 a2 a3 _ a4]; nlinarith
    · have hneg (q : ℕ → ℤ) (h : q n = 0) :
          (∑ k ∈ range n with t k ≤ j, fo q k) = -((q hi : ℝ) - q lo) := by
        have h1 := sum_filter_add_sum_filter_not (range n) (fun k => t k ≤ j) (fo q)
        rw [htot q h, hico q lo hi a1 a2 a3 _ a4] at h1
        linarith
      rw [hneg qx h0.1, hneg qy h0.2]; nlinarith
  calc _ ≤ ∑ j ∈ range W.path.edges, ρ * dist (v j) (v (j + 1)) := sum_le_sum fun j _ => hstep j
    _ = ρ * pathLen v W.path.edges := by rw [← mul_sum]; rfl
    _ ≤ ρ * 1 := mul_le_mul_of_nonneg_left W.length_le hρ
    _ = ρ := mul_one ρ

set_option maxHeartbeats 1000000 in
theorem leaf_sound {D : ℕ} (hD : 0 < D) {p : List Ent} {prior : List (V × V)}
    {l : Leaf} (hp : ∀ e ∈ p, EntOK W D e) (hpr : ∀ x ∈ prior, rk W x.1 ≤ rk W x.2)
    (h : l.check D p prior = true) : False := by
  obtain ⟨R, L, sup, flo, st, wk, pr, fs⟩ := l
  simp only [Leaf.check, now_eq, both_eq, Bool.and_eq_true, len_eq, Nat.add_eq, Nat.mul_eq,
    Nat.sub_eq, Nat.blt_eq] at h
  set r := R.length with hr
  set n := r + L.length + 3 with hn
  obtain ⟨h1, hR, hL, h4, h⟩ := h
  have hR := right_spec hR
  have hL := left_spec hL
  set A := labels R L with hA
  have hAn : A.length = n := by rw [hA, labels_length]
  let P : ℕ → Plane := fun c => cp W (nth A V.zero c)
  let t : ℕ → ℕ := fun c => rk W (nth A V.zero c)
  obtain ⟨x, y, s, S1, h⟩ := supAll_spec (P := P) (D := D) h1 A 0 (by omega)
    (fun k _ j _ => by rw [zero_add]; exact dot_le W _ _) _ State.zero h
  -- the floor
  have hfl : (P 0).re ≤ (P 1).re := by
    change (W.polygon.vertex (ct W ⟨0, 0, 0, 1⟩)).re ≤ (W.polygon.vertex (ct W ⟨0, 0, 0, 2⟩)).re
    rw [ct_minus, ct_plus, W.polygon.base_zero]; exact W.polygon.tip_re.le
  have S2 : State P n D (x + flo * (aft 1 + neg 0)) y (s + 2 * flo) 0 := by
    have := (S1.add h1 (by omega : 1 < n) flo ⟨1, 0, 0, 0⟩).add h1 (by omega : 0 < n) flo ⟨0, 1, 0, 0⟩
    have e1 : x + flo * (1 * aft 1 + 0 * neg 1) + flo * (0 * aft 0 + 1 * neg 0) =
        x + flo * (aft 1 + neg 0) := by ring
    have e2 : y + flo * (0 * aft 1 + 0 * neg 1) + flo * (0 * aft 0 + 0 * neg 0) = y := by ring
    have e3 : s + flo * (1 + 0 + (0 + 0)) + flo * (0 + 1 + (0 + 0)) = s + 2 * flo := by ring
    simp only [e1, e2, e3] at this
    refine this.mono ?_
    have hd1 (q : Plane) : dot ⟨1, 0, 0, 0⟩ q = q.re := by simp [dot, V.x, V.y]
    have hd2 (q : Plane) : dot ⟨0, 1, 0, 0⟩ q = -q.re := by simp [dot, V.x, V.y]
    rw [hd1, hd2]
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfl
      (Nat.cast_nonneg (α := ℝ) D)) (Nat.cast_nonneg (α := ℝ) flo)
    linarith
  obtain ⟨g, x, y, s, S3, h⟩ := strictAll_spec W A (fun _ => rfl) h1 hp _ S2 h
  obtain ⟨g', x, y, s, S4, h⟩ := weakAll_spec W A (fun _ => rfl) h1 hp _ S3 h
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨h5, h6, h7, h8, h9, h10⟩ := h
  obtain ⟨qx, qy, r1, r2, hq, hE⟩ := S4
  have hoff : (s : ℤ) < off := by exact_mod_cast h5
  have bx (k : ℕ) : |qx k| < off := (hq k).1.trans_lt hoff
  have bY (k : ℕ) : |qy k| < off := (hq k).2.trans_lt hoff
  have sx : (x + off * ones).mod big = _ := r1.shifted bx
  have sy : (y + off * ones).mod big = _ := r2.shifted bY
  rw [sx, sy] at h10
  rw [sx] at h8
  rw [sy] at h9
  set f : ℕ → ℕ := fun k => ((off : ℤ) + qx k).toNat with hf
  set g₂ : ℕ → ℕ := fun k => ((off : ℤ) + qy k).toNat with hg
  have fz (k : ℕ) : (f k : ℤ) = off + qx k :=
    Int.toNat_of_nonneg (by have := abs_lt.mp (bx k); linarith)
  have gz (k : ℕ) : (g₂ k : ℤ) = off + qy k :=
    Int.toNat_of_nonneg (by have := abs_lt.mp (bY k); linarith)
  have fb (k : ℕ) : f k < 2 ^ 113 := by
    have h1 := abs_lt.mp (bx k)
    have h2 := fz k
    have h3 : (off : ℤ) = 2 ^ 112 := by rw [off_eq]; norm_num
    have : (f k : ℤ) < 2 ^ 113 := by rw [h2, h3]; rw [h3] at h1; linarith
    exact_mod_cast this
  have gb (k : ℕ) : g₂ k < 2 ^ 113 := by
    have h1 := abs_lt.mp (bY k)
    have h2 := gz k
    have h3 : (off : ℤ) = 2 ^ 112 := by rw [off_eq]; norm_num
    have : (g₂ k : ℤ) < 2 ^ 113 := by rw [h2, h3]; rw [h3] at h1; linarith
    exact_mod_cast this
  have hfl2 : 2 ^ 113 ≤ fld := by rw [fld_eq]; norm_num
  have z1 : f n = off := by
    have : (pack f 64 >>> (256 * n)) % fld = off := Nat.beq_eq.mp h8
    rwa [pack_field (fun k _ => (fb k).trans_le hfl2) (by omega)] at this
  have z2 : g₂ n = off := by
    have : (pack g₂ 64 >>> (256 * n)) % fld = off := Nat.beq_eq.mp h9
    rwa [pack_field (fun k _ => (gb k).trans_le hfl2) (by omega)] at this
  have z1' : qx n = 0 := by have := fz n; rw [z1] at this; linarith
  have z2' : qy n = 0 := by have := gz n; rw [z2] at this; linarith
  set M := Nat.div ((g - g') * (g - g') - 1) (D * D) with hM
  obtain ⟨c1, c2⟩ := lengthOK_spec fb gb (by omega) h1 h7 h10
  clear h10 h9 h8 h7 sx sy
  have dist (lo hi : ℕ) (h : ((f hi : ℝ) - f lo) ^ 2 + ((g₂ hi : ℝ) - g₂ lo) ^ 2 ≤ M) :
      ((qx hi : ℝ) - qx lo) ^ 2 + ((qy hi : ℝ) - qy lo) ^ 2 ≤ (Real.sqrt M) ^ 2 := by
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    have a (k : ℕ) : (f k : ℝ) = off + qx k := by exact_mod_cast fz k
    have b (k : ℕ) : (g₂ k : ℝ) = off + qy k := by exact_mod_cast gz k
    rw [a, a, b, b] at h
    calc _ = _ := by ring
      _ ≤ _ := h
  -- the comparisons
  have hprior (q : ℕ × ℕ) (hx : q ∈ pr) : q.1 < n ∧ q.2 < n ∧ t q.1 ≤ t q.2 := by
    have := (all_iff _ _).mp h4 q hx
    simp only [Bool.and_eq_true, Nat.blt_eq, both_eq] at this
    obtain ⟨ha, hb, hc⟩ := this
    obtain ⟨uv, hu, he⟩ := (any_iff _ _).mp hc
    simp only [Bool.and_eq_true] at he
    refine ⟨ha, hb, ?_⟩
    have := hpr uv hu
    rwa [beq_eq he.1, beq_eq he.2] at this
  have hfin := length_bound W (by omega) t P qx qy
    (fun k _ => by
      change W.polygon.vertex _ = _
      rw [← W.contact_point]; rfl)
    (fun k _ => rk_le W _) ⟨z1', z2'⟩ (Real.sqrt_nonneg M) (fun j => by
      rcases visited_interval W hR hL j with ⟨lo, hi, a1, a2, a3, a4⟩ | ⟨lo, hi, a1, a2, a3, a4⟩
      · have a4' : ∀ k < n, t k ≤ j ↔ lo ≤ k ∧ k < hi := fun k hk => a4 ⟨k, hk⟩
        refine ⟨lo, hi, by omega, a2, a3, Or.inl a4', ?_⟩
        rcases eq_or_lt_of_le a2 with rfl | hlt
        · simp
        rcases c2 lo hi hlt a1 a3 with hs | hs
        · exact dist lo hi hs
        · exfalso
          obtain ⟨q, hx, hq⟩ := excl_spec hs
          obtain ⟨hx1, hx2, hx3⟩ := hprior q hx
          simp only [Bool.false_eq_true, ite_false] at hq
          rw [← a4' _ hx1, ← a4' _ hx2] at hq
          omega
      · have a4' : ∀ k < n, ¬ t k ≤ j ↔ lo ≤ k ∧ k < hi := fun k hk => by
          rw [not_le]; exact a4 ⟨k, hk⟩
        have a5 : hi ≤ n := by
          clear_value M
          rcases a3 with h | h
          · exact h.trans (by omega)
          · exact h.2
        refine ⟨lo, hi, a1, a2, a5, Or.inr a4', ?_⟩
        rcases eq_or_lt_of_le a2 with rfl | hlt
        · simp
        rcases c1 lo hi hlt a1 a3 with hs | hs
        · exact dist lo hi hs
        · exfalso
          obtain ⟨q, hx, hq⟩ := excl_spec hs
          obtain ⟨hx1, hx2, hx3⟩ := hprior q hx
          simp only [ite_true] at hq
          rw [← a4' _ hx1, ← a4' _ hx2] at hq
          omega)
  -- the contradiction
  have hT : 0 < g - g' := by omega
  have hDr : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hTr0 : (0 : ℝ) < ((g - g' : ℕ) : ℝ) := Nat.cast_pos.mpr hT
  have hle : ((g - g' : ℕ) : ℝ) ≤ D * Real.sqrt M := by
    rw [Nat.cast_sub h6.le]
    refine le_trans ?_ (hE.trans (mul_le_mul_of_nonneg_left hfin hDr.le))
    push_cast; linarith
  have hsq : ((g - g' : ℕ) : ℝ) ^ 2 ≤ D ^ 2 * M := by
    have := pow_le_pow_left₀ hTr0.le hle 2
    rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at this
  have hnat : (g - g') * (g - g') ≤ D * D * M := by
    have : (((g - g') * (g - g') : ℕ) : ℝ) ≤ ((D * D * M : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]; nlinarith
    exact_mod_cast this
  have hdiv : D * D * M ≤ (g - g') * (g - g') - 1 := by
    rw [hM]; exact Nat.mul_div_le _ _
  have : 0 < (g - g') * (g - g') := Nat.mul_pos hT hT
  omega

/-! ## Rotated branches -/

def brAt (B : List Br) (k : ℕ) : Br := nth B ⟨0, []⟩ k

/-- The sum of the support values of the rotated vectors. -/
def sumH (R : Rot) (vs : List V) : ℝ := (vs.map fun v => hv W (R.ap v)).sum

/-- Branch `s.2` is the first balanced set that is too wide at the rotation `s.1`. -/
def SelOK (D : ℕ) (B : List Br) (s : Sel) : Prop :=
  s.2 < B.length ∧ (s.1.r * (brAt B s.2).G : ℝ) ≤ D * sumH W s.1 (brAt B s.2).vs ∧
  ∀ q < s.2, D * sumH W s.1 (brAt B q).vs ≤ (s.1.r * (brAt B q).G : ℝ)

/-- For every rotation some balanced set is too wide. -/
def Escapes (D : ℕ) (B : List Br) : Prop :=
  ∀ R : Rot, R.ok = true → ∃ k < B.length,
    (R.r * (brAt B k).G : ℝ) < D * sumH W R (brAt B k).vs

theorem exists_first {D : ℕ} {B : List Br} (hE : Escapes W D B) (R : Rot) (hR : R.ok = true) :
    ∃ k, SelOK W D B (R, k) := by
  classical
  have h := hE R hR
  refine ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2.le, fun q hq => ?_⟩
  have h1 := Nat.find_min h hq
  have h2 : Nat.find h < B.length := (Nat.find_spec h).1
  change q < Nat.find h at hq
  exact not_lt.mp fun h3 => h1 ⟨hq.trans h2, h3⟩

/-- the common part of two coordinates taken away -/
def V.red (v : V) : V := ⟨v.a - v.b, v.b - v.a, v.c - v.d, v.d - v.c⟩

theorem red_x (v : V) : v.red.x = v.x := by
  simp only [V.red, V.x]
  rcases le_total v.a v.b with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; push_cast; ring
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; push_cast; ring
theorem red_y (v : V) : v.red.y = v.y := by
  simp only [V.red, V.y]
  rcases le_total v.c v.d with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; push_cast; ring
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; push_cast; ring

theorem hv_congr {u v : V} (hx : u.x = v.x) (hy : u.y = v.y) : hv W u = hv W v := by
  have : u.pl = v.pl := by simp only [V.pl, hx, hy]
  rw [← hull_support, ← hull_support, this]

theorem nowVs_eq {α : Type} (R : Rot) (l : List V) (f : List V → α) :
    nowVs R l f = f (l.map fun v => (R.ap v).red) := by
  induction l generalizing f with
  | nil => rfl
  | cons v l ih =>
    have : nowVs R (v :: l) f = now ((R.ap v).a - (R.ap v).b) fun a' =>
      now ((R.ap v).b - (R.ap v).a) fun b' => now ((R.ap v).c - (R.ap v).d) fun c' =>
      now ((R.ap v).d - (R.ap v).c) fun d' => nowVs R l fun l => f (⟨a', b', c', d'⟩ :: l) := rfl
    rw [this]
    simp only [now_eq, ih]; rfl

/-- A rotated branch. -/
def turned (R : Rot) (b : Br) : Br := ⟨R.r * b.G, b.vs.map fun v => (R.ap v).red⟩

theorem nowB_eq {α : Type} (R : Rot) (l : List Br) (f : List Br → α) :
    nowB R l f = f (l.map (turned R)) := by
  induction l generalizing f with
  | nil => rfl
  | cons b l ih =>
    have : nowB R (b :: l) f = now (R.r * b.G) fun g => nowVs R b.vs fun vs =>
      nowB R l fun l => f (⟨g, vs⟩ :: l) := rfl
    rw [this]
    simp only [now_eq, nowVs_eq, ih]; rfl

theorem sumV_turned (R : Rot) (b : Br) : sumV W (turned R b).vs = sumH W R b.vs := by
  simp only [sumV, turned, sumH, List.map_map]
  congr 1
  refine List.map_congr_left fun v _ => ?_
  exact hv_congr W (red_x _) (red_y _)

/-! ## The case tree -/

/-- The meaning of a checked tree. In the middle of the list of children, `todo` holds the branches
that are still to come and `early` those before them. -/
def Good (D : ℕ) (B : List Br) (mode : Mode) (p : List Ent) (prior : List (V × V)) : Prop :=
  Escapes W D B → (∀ e ∈ p, EntOK W D e) → (∀ x ∈ prior, rk W x.1 ≤ rk W x.2) →
    match mode with
    | none => False
    | some (todo, early) => (∀ b ∈ early, D * sumV W b.vs ≤ (b.G : ℝ)) →
      ∀ k < todo.length, (((brAt todo k).G : ℝ) ≤ D * sumV W (brAt todo k).vs) →
        ¬ ∀ q < k, D * sumV W (brAt todo q).vs ≤ ((brAt todo q).G : ℝ)

variable {D : ℕ} {B : List Br} {prior : List (V × V)}

theorem brAt_map (R : Rot) (B : List Br) (k : ℕ) (hk : k < B.length) :
    brAt (B.map (turned R)) k = turned R (brAt B k) := by
  rw [brAt, brAt, nth_getElem _ _ _ (by simpa using hk), nth_getElem _ _ _ hk]; simp

theorem Good.of_check (hD : 0 < D) (T : Tree) {mode : Mode} {p : List Ent}
    (h : T.check D B mode p prior = true) : Good W D B mode p prior := by
  induction T generalizing mode p prior with
  | leaf l => cases mode with
    | none => exact fun _ hp hq => leaf_sound W hD hp hq h
    | some s => exact absurd h (by simp [Tree.check])
  | cmp u v a b iha ihb => cases mode with
    | none =>
      have h' : (a.check D B none p ((u, v) :: prior) && b.check D B none p ((v, u) :: prior)) = true := by
        rw [← both_eq]; exact h
      simp only [Bool.and_eq_true] at h'
      intro hE hp hq
      rcases le_total (rk W u) (rk W v) with h1 | h1
      · exact iha h'.1 hE hp (by simpa using ⟨h1, fun a b hab => hq (a, b) hab⟩)
      · exact ihb h'.2 hE hp (by simpa using ⟨h1, fun a b hab => hq (a, b) hab⟩)
    | some s => exact absurd h (by simp [Tree.check])
  | rot R kids ih => cases mode with
    | none =>
      have h' : (R.ok && nowB R B fun l => kids.check D B (some (l, [])) p prior) = true := by
        rw [← both_eq]; exact h
      rw [Bool.and_eq_true, nowB_eq] at h'
      intro hE hp hq
      obtain ⟨k, hk, h1, h2⟩ := exists_first W hE R h'.1
      change k < B.length at hk
      refine ih h'.2 hE hp hq (by simp) k (by simpa using hk) ?_ (fun q hqk => ?_)
      · rw [brAt_map R B k hk, sumV_turned]
        change ((R.r * (brAt B k).G : ℕ) : ℝ) ≤ _
        push_cast; exact h1
      · rw [brAt_map R B q (hqk.trans hk), sumV_turned]
        change _ ≤ ((R.r * (brAt B q).G : ℕ) : ℝ)
        push_cast; exact h2 q hqk
    | some s => exact absurd h (by simp [Tree.check])
  | cons a rest iha ihr => cases mode with
    | none => exact absurd h (by simp [Tree.check])
    | some s =>
      obtain ⟨todo, early⟩ := s
      cases todo with
      | nil => exact absurd h (by simp [Tree.check])
      | cons b todo =>
        have h' : (a.check D B none (⟨b, early⟩ :: p) prior &&
            rest.check D B (some (todo, b :: early)) p prior) = true := by
          rw [← both_eq]; exact h
        simp only [Bool.and_eq_true] at h'
        intro hE hp hq he k hk h1 h2
        cases k with
        | zero =>
          refine iha h'.1 hE (fun e hm => ?_) hq
          rcases List.mem_cons.mp hm with rfl | hm
          · exact ⟨h1, he⟩
          · exact hp e hm
        | succ k =>
          refine ihr h'.2 hE hp hq (fun c hc => ?_) k (by simpa using hk) h1
            (fun q hqk => h2 (q + 1) (by omega))
          rcases List.mem_cons.mp hc with rfl | hc
          · exact h2 0 (by omega)
          · exact he c hc
  | nil => cases mode with
    | none => exact absurd h (by simp [Tree.check])
    | some s =>
      obtain ⟨todo, early⟩ := s
      cases todo with
      | nil => intro _ _ _ _ k hk; exact absurd hk (by simp)
      | cons b todo => exact absurd h (by simp [Tree.check])

theorem pick_spec {f : Ent → Bool} (R : Rot) (l : List Br) (k : ℕ) (w : List Br)
    (h : pick (l.map (turned R)) k w f = true) (hk : k < l.length)
    (h1 : (R.r * (brAt l k).G : ℝ) ≤ D * sumH W R (brAt l k).vs)
    (h2 : ∀ q < k, D * sumH W R (brAt l q).vs ≤ (R.r * (brAt l q).G : ℝ))
    (hw : ∀ b ∈ w, D * sumV W b.vs ≤ (b.G : ℝ)) : ∃ e, EntOK W D e ∧ f e = true := by
  induction l generalizing k w with
  | nil => simp at hk
  | cons b l ih => cases k with
    | zero =>
      refine ⟨⟨turned R b, w⟩, ⟨?_, hw⟩, h⟩
      rw [sumV_turned]
      change ((R.r * b.G : ℕ) : ℝ) ≤ _
      push_cast; exact h1
    | succ k =>
      refine ih k (turned R b :: w) h (by simpa using hk) h1 (fun q hq => h2 (q + 1) (by omega)) ?_
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · rw [sumV_turned]
        change _ ≤ ((R.r * b.G : ℕ) : ℝ)
        push_cast; exact h2 0 (by omega)
      · exact hw c hc

theorem nowP_spec (p : List Sel) (hp : ∀ s ∈ p, SelOK W D B s) {f : List Ent → Bool}
    (h : nowP B p f = true) : ∃ q, (∀ e ∈ q, EntOK W D e) ∧ f q = true := by
  induction p generalizing f with
  | nil => exact ⟨[], by simp, h⟩
  | cons s p ih =>
    have h' : nowB s.1 B (fun l => pick l s.2 [] fun e => nowP B p fun p => f (e :: p)) = true := h
    rw [nowB_eq] at h'
    obtain ⟨hk, h1, h2⟩ := hp s (by simp)
    obtain ⟨e, he, h3⟩ := pick_spec W s.1 B s.2 [] h' hk h1 h2 (by simp)
    obtain ⟨q, hq, h4⟩ := ih (fun s hs => hp s (by simp [hs])) h3
    exact ⟨e :: q, by simpa using ⟨he, hq⟩, h4⟩

/-- The path `p` of rotations and the comparisons `prior` are impossible together. With a mode, the
same for a rotation and all its branches from a number on. -/
def Holds (D : ℕ) (B : List Br) (mode : Option Sel) (p : List Sel) (prior : List (V × V)) : Prop :=
  Escapes W D B → (∀ s ∈ p, SelOK W D B s) → (∀ x ∈ prior, rk W x.1 ≤ rk W x.2) →
    match mode with
    | none => False
    | some (R, k) => ∀ j, k ≤ j → ¬ SelOK W D B (R, j)

variable {p : List Sel}

theorem Holds.cmp {u v : V} (h1 : Holds W D B none p ((u, v) :: prior))
    (h2 : Holds W D B none p ((v, u) :: prior)) : Holds W D B none p prior := by
  intro hE hp hq
  rcases le_total (rk W u) (rk W v) with h | h
  · exact h1 hE hp (by simpa using ⟨h, fun a b hab => hq (a, b) hab⟩)
  · exact h2 hE hp (by simpa using ⟨h, fun a b hab => hq (a, b) hab⟩)

theorem Holds.rot {R : Rot} (hR : R.ok = true) (h : Holds W D B (some (R, 0)) p prior) :
    Holds W D B none p prior := by
  intro hE hp hq
  obtain ⟨k, hs⟩ := exists_first W hE R hR
  exact h hE hp hq k (Nat.zero_le _) hs

theorem Holds.cons {R : Rot} {k : ℕ} (h1 : Holds W D B none ((R, k) :: p) prior)
    (h2 : Holds W D B (some (R, k + 1)) p prior) : Holds W D B (some (R, k)) p prior := by
  intro hE hp hq j hj hs
  rcases eq_or_lt_of_le hj with rfl | hj
  · refine h1 hE (fun s hs' => ?_) hq
    rcases List.mem_cons.mp hs' with rfl | hs'
    · exact hs
    · exact hp s hs'
  · exact h2 hE hp hq j hj hs

theorem Holds.nil {R : Rot} {k : ℕ} (h : Nat.beq k B.length = true) :
    Holds W D B (some (R, k)) p prior := by
  intro _ _ _ j hj hs
  have := Nat.beq_eq.mp h
  have := hs.1
  change j < B.length at this
  omega

theorem Holds.of_check (hD : 0 < D) (T : Tree) (h : T.checkPart D B p prior = true) :
    Holds W D B none p prior := by
  intro hE hp hq
  obtain ⟨q, h1, h2⟩ := nowP_spec W p hp h
  exact Good.of_check W hD T h2 hE h1 hq

end Witness

end

end MoserWorm.Polygon

end
