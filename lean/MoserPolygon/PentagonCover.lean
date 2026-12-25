module

public import MoserPolygon.Pentagon
import Mathlib.Tactic

/-! # The pentagon covers every curve of length one -/

@[expose] public section

open MeasureTheory MoserWorm

namespace MoserWorm.Polygon

theorem Pentagon.B_eq : pentagon.B = Pentagon.B := rfl

/-- Every curve of length one fits in the pentagon after a rotation and a translation. -/
theorem pentagon_covers : IsConvexRigidUniversalCover pentagon.K :=
  Shape.covers pentagon_ok fun W => Pentagon.B_eq ▸ Pentagon.holds W

/-- The area of the pentagon. -/
theorem pentagon_area : volume pentagon.K = ENNReal.ofReal (166545946981 / 663650000000) := by
  have h := Shape.K_area pentagon_ok 166545946981 663650000000 (by norm_num) (by decide +kernel)
  exact_mod_cast h

theorem optimalRigidArea_le_pentagon :
    optimalRigidArea ≤ ENNReal.ofReal (166545946981 / 663650000000) :=
  pentagon_area ▸ optimalRigidArea_le pentagon_covers

/-- The pentagon in plain inequalities. -/
theorem pentagon_K_eq : pentagon.K = {z : ℂ |
    -z.re - 761 / 1000 * z.im ≤ 0 ∧
    z.re - 13 / 50 * z.im ≤ 51739 / 100000 ∧
    z.re ≤ 46335 / 100000 ∧
    z.re + 13 / 50 * z.im ≤ 51739 / 100000 ∧
    -z.re + 761 / 1000 * z.im ≤ 0} := by
  have key (i : ℕ) (a b c d h : ℕ) (hn : pentagon.n i = ⟨a, b, c, d⟩) (hc : pentagon.c i = h) (z : ℂ) :
      ((pentagon.D : ℝ) * dot (pentagon.n i) z ≤ pentagon.c i ↔
        20000 * (((a : ℝ) - b) * z.re + ((c : ℝ) - d) * z.im) ≤ h) := by
    rw [hn, hc]; exact Iff.rfl
  ext z
  constructor
  · intro H
    have h0 := (key 0 _ _ _ _ 0 rfl rfl z).mp (H 0 (by decide))
    have h1 := (key 1 _ _ _ _ 517390 rfl rfl z).mp (H 1 (by decide))
    have h2 := (key 2 _ _ _ _ 9267 rfl rfl z).mp (H 2 (by decide))
    have h3 := (key 3 _ _ _ _ 517390 rfl rfl z).mp (H 3 (by decide))
    have h4 := (key 4 _ _ _ _ 0 rfl rfl z).mp (H 4 (by decide))
    push_cast at h0 h1 h2 h3 h4
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h0, h1, h2, h3, h4⟩ i hi
    have hi' : i < 5 := hi
    interval_cases i
    · refine (key 0 _ _ _ _ 0 rfl rfl z).mpr ?_; push_cast; linarith
    · refine (key 1 _ _ _ _ 517390 rfl rfl z).mpr ?_; push_cast; linarith
    · refine (key 2 _ _ _ _ 9267 rfl rfl z).mpr ?_; push_cast; linarith
    · refine (key 3 _ _ _ _ 517390 rfl rfl z).mpr ?_; push_cast; linarith
    · refine (key 4 _ _ _ _ 0 rfl rfl z).mpr ?_; push_cast; linarith

/-- **Main result for the pentagon**, stated without the definitions of this project except for
`IsConvexRigidUniversalCover`: convex, and every curve of length one fits after a rotation and a
translation. -/
theorem pentagon_main : ∃ K : Set ℂ, K = {z : ℂ |
      -z.re - 761 / 1000 * z.im ≤ 0 ∧
      z.re - 13 / 50 * z.im ≤ 51739 / 100000 ∧
      z.re ≤ 46335 / 100000 ∧
      z.re + 13 / 50 * z.im ≤ 51739 / 100000 ∧
      -z.re + 761 / 1000 * z.im ≤ 0} ∧
    IsConvexRigidUniversalCover K ∧ volume K = ENNReal.ofReal (166545946981 / 663650000000) :=
  ⟨pentagon.K, pentagon_K_eq, pentagon_covers, pentagon_area⟩

end MoserWorm.Polygon

end
