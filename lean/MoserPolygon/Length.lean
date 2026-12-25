module

public import MoserPolygon.Force
import Mathlib.Tactic

/-! # The length test -/

@[expose] public section

open Finset

namespace MoserWorm.Polygon

noncomputable section

theorem take'_eq (l : List Pt) (i : ℕ) : take' l i = l.take i := by
  induction l generalizing i with
  | nil => simp [take']
  | cons x xs ih => cases i with
    | zero => rfl
    | succ j => exact congrArg (x :: ·) (ih j)

theorem drop'_eq (l : List Pt) (i : ℕ) : drop' l i = l.drop i := by
  induction l generalizing i with
  | nil => simp [drop']
  | cons x xs ih => cases i with
    | zero => rfl
    | succ j => exact ih j

section Points

variable (f g : ℕ → ℕ)

def nn (k : ℕ) : ℕ := f k * f k + g k * g k
def pt (k : ℕ) : Pt := ⟨f k, g k, nn f g k⟩

theorem points_eq (m s M : ℕ) (hm : m ≤ M) (hf : ∀ k, f k < fld) (hg : ∀ k, g k < fld) :
    points m (pack (fun k => f (s + k)) M) (pack (fun k => g (s + k)) M) =
      (List.range' s m).map (pt f g) := by
  induction m generalizing s M with
  | zero => rfl
  | succ m ih =>
    obtain ⟨M, rfl⟩ : ∃ N, M = N + 1 := ⟨M - 1, by omega⟩
    have h1 : pack (fun k => f (s + k)) (M + 1) % fld = f s := pack_mod (f := fun k => f (s + k)) (hf _)
    have h2 : pack (fun k => g (s + k)) (M + 1) % fld = g s := pack_mod (f := fun k => g (s + k)) (hg _)
    have h3 : pack (fun k => f (s + k)) (M + 1) >>> 256 = pack (fun k => f (s + 1 + k)) M := by
      rw [pack_shift (f := fun k => f (s + k)) (hf _)]
      exact pack_congr fun k _ => by rw [show s + (k + 1) = s + 1 + k by ring]
    have h4 : pack (fun k => g (s + k)) (M + 1) >>> 256 = pack (fun k => g (s + 1 + k)) M := by
      rw [pack_shift (f := fun k => g (s + k)) (hg _)]
      exact pack_congr fun k _ => by rw [show s + (k + 1) = s + 1 + k by ring]
    rw [List.range'_succ, List.map_cons, ← ih (s + 1) M (by omega), ← h3, ← h4]
    change _ :: _ = _ :: _
    congr 1
    simp only [Nat.add_eq, Nat.mul_eq]
    change Pt.mk (_ % fld) (_ % fld) ((_ % fld) * (_ % fld) + (_ % fld) * (_ % fld)) = _
    rw [h1, h2]; rfl

theorem norms_eq (m s : ℕ) :
    norms ((List.range' s m).map (pt f g)) = pack (fun k => nn f g (s + k)) m := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih =>
    rw [List.range'_succ, List.map_cons, pack_succ']
    change nn f g s + (norms _) <<< 256 = _
    rw [ih, Nat.shiftLeft_eq, ← fld_eq, mul_comm]
    congr 1
    congr 1
    exact pack_congr fun k _ => by rw [show s + 1 + k = s + (k + 1) by ring]

end Points

/-! ## Marks and tests -/

theorem shift_top_bit {j k : ℕ} (h : (top <<< (256 * j)).testBit (256 * k + 255) = true) : k = j := by
  rw [Nat.testBit_shiftLeft, top_eq, Nat.testBit_two_pow] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  omega

theorem marks_spec {pr : List (ℕ × ℕ)} {co : Bool} {i : ℕ} (l : List ℕ) {F : ℕ} {f : ℕ → Bool}
    (h : marks pr co i l F f = true) : ∃ F', f F' = true ∧
      ∀ k, F'.testBit (256 * k + 255) = true → F.testBit (256 * k + 255) = true ∨
        k ≤ i ∨ excl pr co i k = true := by
  induction l generalizing F with
  | nil => exact ⟨F, h, fun k hk => Or.inl hk⟩
  | cons j l ih =>
    have h' : ((Nat.ble j i || excl pr co i j) && marks pr co i l (F ||| top <<< (256 * j)) f) = true := by
      rw [← both_eq]; exact h
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at h'
    obtain ⟨F', h1, h2⟩ := ih h'.2
    refine ⟨F', h1, fun k hk => ?_⟩
    rcases h2 k hk with h3 | h3
    · rw [Nat.testBit_or, Bool.or_eq_true] at h3
      rcases h3 with h3 | h3
      · exact Or.inl h3
      · obtain rfl := shift_top_bit h3
        exact Or.inr h'.1
    · exact Or.inr h3

section Tests

variable {pr : List (ℕ × ℕ)} {co : Bool} {E X Y m : ℕ} (f g : ℕ → ℕ)

theorem tests_spec (N i : ℕ) (fs : List (List ℕ)) {k : List (List ℕ) → Bool}
    (h : tests pr co E X Y m ((List.range' i N).map (pt f g)) i fs k = true) :
    (∃ fs', k fs' = true) ∧ ∀ a, i ≤ a → a < i + N → ∃ F', F' &&& m = m ∧
      ∀ b, F'.testBit (256 * b + 255) = true →
        (E + 2 * (f a * X + g a * Y) - nn f g a * ones).testBit (256 * b + 255) = true ∨
          b ≤ a ∨ excl pr co a b = true := by
  induction N generalizing i fs with
  | zero => exact ⟨⟨fs, h⟩, fun a h1 h2 => by omega⟩
  | succ N ih => cases fs with
    | nil => exact absurd h (by simp [tests, List.range'_succ])
    | cons l fs =>
      rw [List.range'_succ, List.map_cons] at h
      have h' : marks pr co i l (E + 2 * (f i * X + g i * Y) - nn f g i * ones)
        (fun F => (Bool.rec (motive := fun _ => Bool) false
          (tests pr co E X Y m ((List.range' (i + 1) N).map (pt f g)) (i + 1) fs k)
          (Nat.beq (F &&& m) m))) = true := h
      obtain ⟨F', h1, h2⟩ := marks_spec l h'
      rw [both_eq, Bool.and_eq_true, Nat.beq_eq] at h1
      obtain ⟨h3, h4⟩ := ih (i + 1) fs h1.2
      refine ⟨h3, fun a ha hb => ?_⟩
      rcases eq_or_lt_of_le ha with rfl | ha
      · exact ⟨F', h1.1, h2⟩
      · exact h4 a ha (by omega)

end Tests

/-! ## Distances of partial sums -/

section Distances

variable {f g : ℕ → ℕ} (hf : ∀ k, f k < 2 ^ 113) (hg : ∀ k, g k < 2 ^ 113)
include hf hg

theorem nn_lt (k : ℕ) : nn f g k < 2 ^ 227 := by
  have h1 := Nat.mul_lt_mul'' (hf k) (hf k)
  have h2 := Nat.mul_lt_mul'' (hg k) (hg k)
  rw [← pow_add] at h1 h2
  simp only [nn]
  calc _ < 2 ^ (113 + 113) + 2 ^ (113 + 113) := by omega
    _ = 2 ^ 227 := by norm_num

theorem inner_lt (a k : ℕ) : f a * f k + g a * g k < 2 ^ 227 := by
  have h1 := Nat.mul_lt_mul'' (hf a) (hf k)
  have h2 := Nat.mul_lt_mul'' (hg a) (hg k)
  rw [← pow_add] at h1 h2
  calc _ < 2 ^ (113 + 113) + 2 ^ (113 + 113) := by omega
    _ = 2 ^ 227 := by norm_num

/-- The long number of one test. -/
theorem test_number {n M : ℕ} (hn : n < 63) (hM : M < 2 ^ 254) (a : ℕ) :
    ((top + M) * ones - pack (nn f g) (n + 1)) + 2 * (f a * pack f 64 + g a * pack g 64) -
      nn f g a * ones = pack (fun k => top + M - (if k < n + 1 then nn f g k else 0) +
        2 * (f a * f k + g a * g k) - nn f g a) 64 := by
  have hb := nn_lt hf hg
  have ht : 2 ^ 228 ≤ top := by rw [top_eq]; norm_num
  have h1 : pack (nn f g) (n + 1) = pack (fun k => if k < n + 1 then nn f g k else 0) 64 := by
    rw [pack, pack, ← sum_subset (range_mono (show n + 1 ≤ 64 by omega))]
    · exact sum_congr rfl fun k hk => by rw [ite_eq_left (Finset.mem_range.mp hk)]
    · intro k _ hk
      rw [ite_eq_right (fun h => hk (Finset.mem_range.mpr h)), zero_mul]
  have h2 : (top + M) * ones - pack (nn f g) (n + 1) =
      pack (fun k => top + M - (if k < n + 1 then nn f g k else 0)) 64 := by
    refine Nat.sub_eq_of_eq_add ?_
    rw [h1, ← pack_add, ← pack_const]
    exact pack_congr fun k _ => by
      have := hb k
      split_ifs <;> omega
  rw [h2]
  refine Nat.sub_eq_of_eq_add ?_
  rw [← pack_const, ← pack_add, ← pack_mul, ← pack_mul, ← pack_add, ← pack_mul, ← pack_add]
  exact pack_congr fun k _ => by
    have := hb k
    have := hb a
    split_ifs <;> omega

theorem near_of_bit {n M : ℕ} (hn : n < 63) (hM : M < 2 ^ 254) {a k : ℕ} (hk : k ≤ n)
    (h : (((top + M) * ones - pack (nn f g) (n + 1)) + 2 * (f a * pack f 64 + g a * pack g 64) -
      nn f g a * ones).testBit (256 * k + 255) = true) :
    ((f k : ℝ) - f a) ^ 2 + ((g k : ℝ) - g a) ^ 2 ≤ M := by
  have hb := nn_lt hf hg
  have hi := inner_lt hf hg a
  rw [test_number hf hg hn hM, pack_testBit (fun j _ => ?_) (by omega) (by norm_num)] at h
  · have h1 := top_le_of_bit h
    rw [ite_eq_left (by omega : k < n + 1)] at h1
    have ht : 2 ^ 227 ≤ top := by rw [top_eq]; norm_num
    have h2 : nn f g k + nn f g a ≤ M + 2 * (f a * f k + g a * g k) := by
      have := hb k
      have := hb a
      omega
    have h3 : (nn f g k : ℝ) + nn f g a ≤ M + 2 * (f a * f k + g a * g k) := by exact_mod_cast h2
    simp only [nn] at h3
    push_cast at h3
    nlinarith
  · have h1 := hi j
    have h2 : top + 2 ^ 254 + 2 ^ 228 ≤ fld := by rw [top_eq, fld_eq]; norm_num
    have h3 : 2 * (f a * f j + g a * g j) < 2 ^ 228 := by
      calc _ < 2 * 2 ^ 227 := by omega
        _ = _ := by norm_num
    omega

theorem lengthOK_spec {r n M : ℕ} {fs : List (List ℕ)} {pr : List (ℕ × ℕ)} (hr : r + 3 ≤ n)
    (hn : n < 63) (hM : M < 2 ^ 254)
    (h : lengthOK pr r n M (pack f 64) (pack g 64) fs
      (points (n + 1) (pack f 64) (pack g 64)) = true) :
    (∀ lo hi, lo < hi → 1 ≤ lo → (hi ≤ r + 2 ∨ lo = 1 ∧ hi ≤ n) →
      ((f hi : ℝ) - f lo) ^ 2 + ((g hi : ℝ) - g lo) ^ 2 ≤ M ∨ excl pr true lo hi = true) ∧
    (∀ lo hi, lo < hi → r + 3 ≤ lo → hi ≤ n →
      ((f hi : ℝ) - f lo) ^ 2 + ((g hi : ℝ) - g lo) ^ 2 ≤ M ∨ excl pr false lo hi = true) := by
  have hfl : 2 ^ 113 ≤ fld := by rw [fld_eq]; norm_num
  have hp : points (n + 1) (pack f 64) (pack g 64) = (List.range' 0 (n + 1)).map (pt f g) := by
    have := points_eq f g (n + 1) 0 64 (by omega) (fun k => (hf k).trans_le hfl)
      (fun k => (hg k).trans_le hfl)
    simpa only [zero_add] using this
  have hN : norms ((List.range' 0 (n + 1)).map (pt f g)) = pack (nn f g) (n + 1) := by
    rw [norms_eq]; simp only [zero_add]
  have sub (s k : ℕ) : drop' ((List.range' 0 (n + 1)).map (pt f g)) s =
      (List.range' s (n + 1 - s)).map (pt f g) := by
    rw [drop'_eq, ← List.map_drop, List.drop_range']; simp
  have tk (s c N : ℕ) (hc : c ≤ N) : take' ((List.range' s N).map (pt f g)) c =
      (List.range' s c).map (pt f g) := by
    rw [take'_eq, ← List.map_take, List.take_range'_of_length_ge hc]
  rw [hp, lengthOK, now_eq] at h
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at h
  rw [hN, sub 1 0, sub 2 0, sub (r + 3) 0, tk 1 1 _ (by omega), tk 2 (r + 1) _ (by omega)] at h
  obtain ⟨⟨fs1, h⟩, t1⟩ := tests_spec f g _ _ _ h
  obtain ⟨⟨fs2, h⟩, t2⟩ := tests_spec f g _ _ _ h
  obtain ⟨-, t3⟩ := tests_spec f g _ _ _ h
  have key {co : Bool} {a hi i j : ℕ} (hij : i ≤ j) (hj : j ≤ 64) (h1 : i ≤ hi) (h2 : hi < j)
      (hah : a < hi) (hh : hi ≤ n)
      (ht : ∃ F', F' &&& mask i j = mask i j ∧ ∀ b, F'.testBit (256 * b + 255) = true →
        (((top + M) * ones - pack (nn f g) (n + 1)) + 2 * (f a * pack f 64 + g a * pack g 64) -
          nn f g a * ones).testBit (256 * b + 255) = true ∨ b ≤ a ∨ excl pr co a b = true) :
      ((f hi : ℝ) - f a) ^ 2 + ((g hi : ℝ) - g a) ^ 2 ≤ M ∨ excl pr co a hi = true := by
    obtain ⟨F', e1, e2⟩ := ht
    have hbit : F'.testBit (256 * hi + 255) = true := by
      have := mask_bit hij hj h1 h2
      rw [← e1, Nat.testBit_and, Bool.and_eq_true] at this
      exact this.1
    rcases e2 hi hbit with h3 | h3 | h3
    · exact Or.inl (near_of_bit hf hg hn hM hh h3)
    · omega
    · exact Or.inr h3
  refine ⟨fun lo hi hlt hlo hc => ?_, fun lo hi hlt hlo hh => ?_⟩
  · by_cases h1 : lo = 1
    · subst h1
      have hh : hi ≤ n := by rcases hc with h | h <;> omega
      exact key (by omega) (by omega) (by omega : 1 ≤ hi) (by omega : hi < n + 1) hlt hh
        (t1 1 le_rfl (by omega))
    · have hh : hi ≤ r + 2 := by rcases hc with h | h <;> omega
      exact key (by omega) (by omega) (by omega : 2 ≤ hi) (by omega : hi < r + 3) hlt (by omega)
        (t2 lo (by omega) (by omega))
  · exact key (by omega) (by omega) (by omega : r + 3 ≤ hi) (by omega : hi < n + 1) hlt hh
      (t3 lo hlo (by omega))

end Distances

theorem excl_spec {pr : List (ℕ × ℕ)} {co : Bool} {i j : ℕ} (h : excl pr co i j = true) :
    ∃ x ∈ pr, if co then (i ≤ x.1 ∧ x.1 < j) ∧ ¬(i ≤ x.2 ∧ x.2 < j)
      else (i ≤ x.2 ∧ x.2 < j) ∧ ¬(i ≤ x.1 ∧ x.1 < j) := by
  obtain ⟨x, hx, h⟩ := (any_iff _ _).mp h
  refine ⟨x, hx, ?_⟩
  have e (y : ℕ) : (Nat.ble i y && Nat.blt y j) = decide (i ≤ y ∧ y < j) := by
    rw [Bool.eq_iff_iff]; simp [Nat.ble_eq, Nat.blt_eq]
  simp only [e] at h
  cases co <;> simp at h ⊢ <;> omega

end

end MoserWorm.Polygon

end
