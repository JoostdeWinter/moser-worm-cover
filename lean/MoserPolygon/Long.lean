module

public import MoserPolygon.Lists
import Mathlib.Tactic

/-! # Long numbers -/

@[expose] public section

open Finset

namespace MoserWorm.Polygon

noncomputable section

/-- The long number with the fields `f 0, …, f (m - 1)`. -/
def pack (f : ℕ → ℕ) (m : ℕ) : ℕ := ∑ k ∈ range m, f k * fld ^ k

theorem fld_pos : 0 < fld := by rw [fld_eq]; positivity
theorem fld_pow (k : ℕ) : fld ^ k = 2 ^ (256 * k) := by rw [fld_eq, ← pow_mul]

theorem ones_eq : ones = ∑ k ∈ range 64, fld ^ k := by
  rw [Nat.geomSum_eq (by rw [fld_eq]; norm_num) 64, ← big_eq, ones_def]

theorem pack_succ' (f : ℕ → ℕ) (m : ℕ) :
    pack f (m + 1) = f 0 + fld * pack (fun k => f (k + 1)) m := by
  rw [pack, sum_range_succ', pack, mul_sum, add_comm]
  congr 1
  · simp
  · refine sum_congr rfl fun k _ => ?_
    rw [pow_succ]; ring

theorem pack_lt {f : ℕ → ℕ} {m : ℕ} (hf : ∀ k < m, f k < fld) : pack f m < fld ^ m := by
  induction m generalizing f with
  | zero => simp [pack]
  | succ m ih =>
    have h1 := ih (f := fun k => f (k + 1)) (fun k hk => hf (k + 1) (by omega))
    have h0 := hf 0 (by omega)
    rw [pack_succ', pow_succ]
    have : fld * (pack (fun k => f (k + 1)) m + 1) ≤ fld * fld ^ m := Nat.mul_le_mul_left _ h1
    calc _ < fld * (pack (fun k => f (k + 1)) m + 1) := by rw [mul_add]; omega
      _ ≤ _ := by rw [mul_comm (fld ^ m)]; exact this

theorem pack_mod {f : ℕ → ℕ} {m : ℕ} (hf : f 0 < fld) : pack f (m + 1) % fld = f 0 := by
  rw [pack_succ', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hf]

theorem pack_shift {f : ℕ → ℕ} {m : ℕ} (hf : f 0 < fld) :
    pack f (m + 1) >>> 256 = pack (fun k => f (k + 1)) m := by
  rw [Nat.shiftRight_eq_div_pow, ← fld_eq, pack_succ', Nat.add_mul_div_left _ _ fld_pos,
    Nat.div_eq_of_lt hf, zero_add]

theorem pack_field {f : ℕ → ℕ} {m k : ℕ} (hf : ∀ j < m, f j < fld) (hk : k < m) :
    (pack f m >>> (256 * k)) % fld = f k := by
  induction m generalizing f k with
  | zero => omega
  | succ m ih => cases k with
    | zero => rw [Nat.mul_zero, Nat.shiftRight_zero, pack_mod (hf 0 (by omega))]
    | succ k =>
      rw [show 256 * (k + 1) = 256 + 256 * k by ring, Nat.shiftRight_add,
        pack_shift (hf 0 (by omega))]
      exact ih (f := fun k => f (k + 1)) (fun j hj => hf (j + 1) (by omega)) (by omega)

theorem pack_testBit {f : ℕ → ℕ} {m k b : ℕ} (hf : ∀ j < m, f j < fld) (hk : k < m) (hb : b < 256) :
    (pack f m).testBit (256 * k + b) = (f k).testBit b := by
  rw [← pack_field hf hk, fld_eq, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp [hb]

theorem pack_add (f g : ℕ → ℕ) (m : ℕ) : pack (fun k => f k + g k) m = pack f m + pack g m := by
  simp only [pack, add_mul, sum_add_distrib]
theorem pack_mul (c : ℕ) (f : ℕ → ℕ) (m : ℕ) : pack (fun k => c * f k) m = c * pack f m := by
  simp only [pack, mul_sum, mul_assoc]
theorem pack_const (c : ℕ) : pack (fun _ => c) 64 = c * ones := by
  rw [ones_eq, pack, mul_sum]
theorem pack_congr {f g : ℕ → ℕ} {m : ℕ} (h : ∀ k < m, f k = g k) : pack f m = pack g m :=
  sum_congr rfl fun k hk => by rw [h k (Finset.mem_range.mp hk)]

/-! ## Signed fields -/

def packZ (q : ℕ → ℤ) : ℤ := ∑ k ∈ range 64, q k * (fld : ℤ) ^ k

/-- `x` is the long number with the signed fields `q`, modulo `big`. -/
def Rep (x : ℕ) (q : ℕ → ℤ) : Prop := (x : ℤ) ≡ packZ q [ZMOD (big : ℤ)]

theorem Rep.add {x y : ℕ} {q r : ℕ → ℤ} (h : Rep x q) (h' : Rep y r) :
    Rep (x + y) (fun k => q k + r k) := by
  have : packZ (fun k => q k + r k) = packZ q + packZ r := by
    simp only [packZ, add_mul, sum_add_distrib]
  rw [Rep, this, Nat.cast_add]; exact Int.ModEq.add h h'

theorem Rep.mul {x : ℕ} {q : ℕ → ℤ} (c : ℕ) (h : Rep x q) : Rep (c * x) (fun k => c * q k) := by
  have : packZ (fun k => c * q k) = c * packZ q := by simp only [packZ, mul_sum, mul_assoc]
  rw [Rep, this, Nat.cast_mul]; exact Int.ModEq.mul_left _ h

theorem Rep.zero : Rep 0 (fun _ => 0) := by simp [Rep, packZ]

/-- `1` after field `z`, and in field `0` -/
def aftQ (z k : ℕ) : ℤ := if k = 0 then 1 else if z < k then 1 else 0
def negQ (z k : ℕ) : ℤ := if k = 0 then 1 else if z < k then -1 else 0

theorem packZ_after (z : ℕ) (hz : z < 63) :
    packZ (fun k => if z < k then 1 else 0) = ∑ k ∈ Ico (z + 1) 64, (fld : ℤ) ^ k := by
  rw [packZ, range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le (z + 1)) (by omega : z + 1 ≤ 64)]
  rw [sum_eq_zero, zero_add]
  · refine sum_congr rfl fun k hk => ?_
    rw [ite_eq_left (by have := mem_Ico.mp hk; omega), one_mul]
  · intro k hk
    rw [ite_eq_right (by have := mem_Ico.mp hk; omega), zero_mul]

theorem shift_ones (z : ℕ) (hz : z < 63) :
    ((Nat.shiftLeft ones (Nat.mul 256 (Nat.succ z)) % big : ℕ) : ℤ) ≡
      packZ (fun k => if z < k then 1 else 0) [ZMOD (big : ℤ)] := by
  rw [packZ_after z hz, Int.natCast_mod]
  refine (Int.mod_modEq _ _).trans ?_
  have h1 : Nat.shiftLeft ones (Nat.mul 256 (Nat.succ z)) = ∑ k ∈ range 64, fld ^ (k + (z + 1)) := by
    change ones <<< (256 * (z + 1)) = _
    rw [Nat.shiftLeft_eq, ← fld_pow, ones_eq, sum_mul]
    exact sum_congr rfl fun k _ => (pow_add _ _ _).symm
  rw [h1]
  push_cast
  have h2 : ∑ k ∈ range 64, (fld : ℤ) ^ (k + (z + 1)) = ∑ k ∈ Ico (z + 1) (64 + (z + 1)), (fld : ℤ) ^ k := by
    rw [range_eq_Ico, sum_Ico_add' (fun k => (fld : ℤ) ^ k) 0 64 (z + 1), zero_add]
  rw [h2, ← sum_Ico_consecutive _ (by omega : z + 1 ≤ 64) (by omega : 64 ≤ 64 + (z + 1))]
  have h3 : (big : ℤ) ∣ ∑ k ∈ Ico 64 (64 + (z + 1)), (fld : ℤ) ^ k := by
    refine dvd_sum fun k hk => ?_
    rw [big_eq]; push_cast
    exact pow_dvd_pow _ (mem_Ico.mp hk).1
  calc _ ≡ ∑ k ∈ Ico (z + 1) 64, (fld : ℤ) ^ k + 0 [ZMOD (big : ℤ)] :=
        Int.ModEq.add_left _ (Int.modEq_zero_iff_dvd.mpr h3)
    _ = _ := add_zero _

theorem packZ_first (c : ℤ) (q : ℕ → ℤ) (h0 : q 0 = 0) :
    packZ (fun k => if k = 0 then c else q k) = c + packZ q := by
  rw [packZ, packZ, sum_range_succ', sum_range_succ' (fun k => q k * (fld : ℤ) ^ k)]
  simp [h0, add_comm]

theorem aft_rep (z : ℕ) (hz : z < 63) : Rep (aft z) (aftQ z) := by
  have h : packZ (aftQ z) = 1 + packZ (fun k => if z < k then 1 else 0) :=
    packZ_first 1 (fun k => if z < k then 1 else 0) (by simp)
  rw [Rep, h]
  change ((Nat.succ (_ % big) : ℕ) : ℤ) ≡ _ [ZMOD _]
  rw [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, add_comm]
  exact Int.ModEq.add_left _ (shift_ones z hz)

theorem neg_rep (z : ℕ) (hz : z < 63) : Rep (neg z) (negQ z) := by
  have h : packZ (negQ z) = 1 + -packZ (fun k => if z < k then 1 else 0) := by
    have h1 := packZ_first 1 (fun k => -(if z < k then 1 else 0)) (by simp)
    have h2 : packZ (fun k => -(if z < k then 1 else 0)) = -packZ (fun k => if z < k then 1 else 0) := by
      simp only [packZ, neg_mul, sum_neg_distrib]
    rw [h2] at h1
    rw [← h1]
    congr 1
    funext k
    simp only [negQ]
    split_ifs <;> simp
  have hle : Nat.shiftLeft ones (Nat.mul 256 (Nat.succ z)) % big < big :=
    Nat.mod_lt _ (by rw [big_eq]; exact pow_pos fld_pos _)
  rw [Rep, h]
  change ((big + 2 - Nat.succ (_ % big) : ℕ) : ℤ) ≡ _ [ZMOD _]
  rw [Nat.cast_sub (by omega)]
  push_cast
  have := (shift_ones z hz).neg
  push_cast at this
  calc _ = (big : ℤ) + (1 + -(((Nat.shiftLeft ones (Nat.mul 256 (Nat.succ z)) : ℕ) : ℤ) % (big : ℤ))) := by
        ring
    _ ≡ 0 + (1 + -packZ (fun k => if z < k then 1 else 0)) [ZMOD (big : ℤ)] :=
        Int.ModEq.add (by simp [Int.ModEq]) (Int.ModEq.add_left _ this)
    _ = _ := zero_add _

/-- Shifted by `off`, all fields are natural numbers again. -/
theorem Rep.shifted {x : ℕ} {q : ℕ → ℤ} (h : Rep x q) (hq : ∀ k, |q k| < off) :
    (x + off * ones) % big = pack (fun k => ((off : ℤ) + q k).toNat) 64 := by
  have hf (k : ℕ) : (((off : ℤ) + q k).toNat : ℤ) = off + q k :=
    Int.toNat_of_nonneg (by have := abs_lt.mp (hq k); linarith)
  have hoff : (off : ℕ) + off < fld := by
    rw [fld_eq, off_eq]; norm_num
  have hlt : pack (fun k => ((off : ℤ) + q k).toNat) 64 < big := by
    rw [big_eq]
    refine pack_lt fun k _ => ?_
    have h1 := abs_lt.mp (hq k)
    have : (((off : ℤ) + q k).toNat : ℤ) < fld := by
      rw [hf]
      have : ((off + off : ℕ) : ℤ) < fld := by exact_mod_cast hoff
      push_cast at this; linarith
    exact_mod_cast this
  rw [← Nat.mod_eq_of_lt hlt]
  refine (Int.natCast_modEq_iff).mp ?_
  have h2 : ((pack (fun k => ((off : ℤ) + q k).toNat) 64 : ℕ) : ℤ) = packZ q + off * ones := by
    rw [pack, ones_eq]
    push_cast
    rw [packZ, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [hf]; ring
  rw [h2]
  push_cast
  exact Int.ModEq.add_right _ h

/-! ## Masks -/

theorem ones_mod (j : ℕ) (hj : j ≤ 64) : ones % 2 ^ (256 * j) = ∑ k ∈ range j, fld ^ k := by
  have h1 : ones = ∑ k ∈ range j, fld ^ k + fld ^ j * ∑ k ∈ range (64 - j), fld ^ k := by
    rw [ones_eq, ← Nat.sub_add_cancel hj, add_comm (64 - j) j, sum_range_add, mul_sum]
    simp only [pow_add, Nat.add_sub_cancel_left]
  have h2 : ∑ k ∈ range j, fld ^ k < fld ^ j := by
    have := pack_lt (f := fun _ => 1) (m := j) (fun _ _ => by rw [fld_eq]; norm_num)
    simpa [pack] using this
  rw [h1, ← fld_pow, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]

theorem mask_eq (i j : ℕ) (hij : i ≤ j) (hj : j ≤ 64) :
    mask i j = pack (fun k => if i ≤ k ∧ k < j then top else 0) 64 := by
  change top * (ones % 2 ^ (256 * j) - ones % 2 ^ (256 * i)) = _
  rw [ones_mod j hj, ones_mod i (by omega), ← sum_range_add_sum_Ico _ hij, Nat.add_sub_cancel_left,
    mul_sum, pack]
  have hsub : Ico i j ⊆ range 64 := fun k hk => by
    have := mem_Ico.mp hk; exact Finset.mem_range.mpr (by omega)
  rw [← sum_subset hsub]
  · refine sum_congr rfl fun k hk => ?_
    rw [ite_eq_left (mem_Ico.mp hk)]
  · intro k _ hk
    rw [ite_eq_right (fun h => hk (mem_Ico.mpr h)), zero_mul]

theorem top_bit : Nat.testBit top 255 = true := by
  rw [top_eq]; exact Nat.testBit_two_pow_self
theorem top_lt : top < fld := by rw [fld_eq, top_eq]; norm_num

theorem mask_bit {i j k : ℕ} (hij : i ≤ j) (hj : j ≤ 64) (h1 : i ≤ k) (h2 : k < j) :
    (mask i j).testBit (256 * k + 255) = true := by
  rw [mask_eq i j hij hj, pack_testBit (fun k _ => by split_ifs; exacts [top_lt, fld_pos]) (by omega)
    (by norm_num), ite_eq_left ⟨h1, h2⟩]
  exact top_bit

theorem top_le_of_bit {x : ℕ} (h : x.testBit 255 = true) : top ≤ x := by
  by_contra hlt
  have : x < 2 ^ 255 := top_eq ▸ not_le.mp hlt
  rw [Nat.testBit_lt_two_pow this] at h
  exact absurd h (by simp)

end

end MoserWorm.Polygon

end
