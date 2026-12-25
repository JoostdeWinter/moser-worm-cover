module

public import MoserPolygon.Octagon.Part00
public import MoserPolygon.Octagon.Part01
public import MoserPolygon.Octagon.Part02
public import MoserPolygon.Octagon.Part03
public import MoserPolygon.Octagon.Part04
public import MoserPolygon.Octagon.Part05
public import MoserPolygon.Octagon.Part06
public import MoserPolygon.Octagon.Part07
public import MoserPolygon.Octagon.Part08
public import MoserPolygon.Octagon.Part09
public import MoserPolygon.Octagon.Part10
public import MoserPolygon.Octagon.Part11
public import MoserPolygon.Octagon.Part12
public import MoserPolygon.Octagon.Part13
public import MoserPolygon.Octagon.Part14
public import MoserPolygon.Octagon.Part15
public import MoserPolygon.Octagon.Part16
public import MoserPolygon.Octagon.Part17
public import MoserPolygon.Octagon.Part18
public import MoserPolygon.Octagon.Part19
public import MoserPolygon.Octagon.Part20
public import MoserPolygon.Octagon.Part21
public import MoserPolygon.Octagon.Part22
public import MoserPolygon.Octagon.Part23
import MoserPolygon.Load
import Mathlib.Tactic

/-! # The eight-sided shape covers every curve of length one -/

@[expose] public section

open MeasureTheory MoserWorm

namespace MoserWorm.Polygon

assemble_cases Octagon "data/octagon" 10

/-- Every curve of length one fits in the shape after a rotation and a translation. -/
theorem octagon_covers : IsConvexRigidUniversalCover octagon.K :=
  Shape.covers octagon_ok fun W => Octagon.B_eq ▸ Octagon.holds W

/-- The area of the shape. -/
theorem octagon_area : volume octagon.K = ENNReal.ofReal
    (6904434120858907849280850330945750058482408537 /
      27773628828406650464181228220407711814625000000) := by
  have h := Shape.K_area octagon_ok 6904434120858907849280850330945750058482408537
    27773628828406650464181228220407711814625000000 (by norm_num) (by decide +kernel)
  exact_mod_cast h

theorem optimalRigidArea_le_octagon : optimalRigidArea ≤ ENNReal.ofReal
    (6904434120858907849280850330945750058482408537 /
      27773628828406650464181228220407711814625000000) :=
  octagon_area ▸ optimalRigidArea_le octagon_covers

/-- The shape in plain inequalities. -/
theorem octagon_K_eq : octagon.K = {z : ℂ |
    z.re + 3041 / 10000 * z.im ≤ 34293 / 100000 ∧
    z.re + 5651 / 10000 * z.im ≤ 35379 / 125000 ∧
    z.re + 9093 / 10000 * z.im ≤ 1387 / 5000 ∧
    8623 / 10000 * z.re + z.im ≤ 12369 / 40000 ∧
    1893 / 2500 * z.re + z.im ≤ 20251 / 62500 ∧
    -z.re - 17 / 400 * z.im ≤ 51357 / 250000 ∧
    -(2307 / 5000) * z.re - z.im ≤ 14127 / 62500 ∧
    -(1377 / 10000) * z.re - z.im ≤ 210321 / 1000000} := by
  have key (i : ℕ) (a b c d h : ℕ) (hn : octagon.n i = ⟨a, b, c, d⟩) (hc : octagon.c i = h) (z : ℂ) :
      ((octagon.D : ℝ) * dot (octagon.n i) z ≤ octagon.c i ↔
        2500 * (((a : ℝ) - b) * z.re + ((c : ℝ) - d) * z.im) ≤ h) := by
    rw [hn, hc]; exact Iff.rfl
  ext z
  constructor
  · intro H
    have h0 := (key 0 _ _ _ _ 8573250 rfl rfl z).mp (H 0 (by decide))
    have h1 := (key 1 _ _ _ _ 7075800 rfl rfl z).mp (H 1 (by decide))
    have h2 := (key 2 _ _ _ _ 6935000 rfl rfl z).mp (H 2 (by decide))
    have h3 := (key 3 _ _ _ _ 7730625 rfl rfl z).mp (H 3 (by decide))
    have h4 := (key 4 _ _ _ _ 2025100 rfl rfl z).mp (H 4 (by decide))
    have h5 := (key 5 _ _ _ _ 205428 rfl rfl z).mp (H 5 (by decide))
    have h6 := (key 6 _ _ _ _ 2825400 rfl rfl z).mp (H 6 (by decide))
    have h7 := (key 7 _ _ _ _ 5258025 rfl rfl z).mp (H 7 (by decide))
    push_cast at h0 h1 h2 h3 h4 h5 h6 h7
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ i hi
    have hi' : i < 8 := hi
    interval_cases i
    · refine (key 0 _ _ _ _ 8573250 rfl rfl z).mpr ?_; push_cast; linarith
    · refine (key 1 _ _ _ _ 7075800 rfl rfl z).mpr ?_; push_cast; linarith
    · refine (key 2 _ _ _ _ 6935000 rfl rfl z).mpr ?_; push_cast; linarith
    · refine (key 3 _ _ _ _ 7730625 rfl rfl z).mpr ?_; push_cast; linarith
    · refine (key 4 _ _ _ _ 2025100 rfl rfl z).mpr ?_; push_cast; linarith
    · refine (key 5 _ _ _ _ 205428 rfl rfl z).mpr ?_; push_cast; linarith
    · refine (key 6 _ _ _ _ 2825400 rfl rfl z).mpr ?_; push_cast; linarith
    · refine (key 7 _ _ _ _ 5258025 rfl rfl z).mpr ?_; push_cast; linarith

/-- **Main result for the eight-sided shape**, stated without the definitions of this project except
for `IsConvexRigidUniversalCover`: convex, and every curve of length one fits after a rotation and a
translation. -/
theorem octagon_main : ∃ K : Set ℂ, K = {z : ℂ |
      z.re + 3041 / 10000 * z.im ≤ 34293 / 100000 ∧
      z.re + 5651 / 10000 * z.im ≤ 35379 / 125000 ∧
      z.re + 9093 / 10000 * z.im ≤ 1387 / 5000 ∧
      8623 / 10000 * z.re + z.im ≤ 12369 / 40000 ∧
      1893 / 2500 * z.re + z.im ≤ 20251 / 62500 ∧
      -z.re - 17 / 400 * z.im ≤ 51357 / 250000 ∧
      -(2307 / 5000) * z.re - z.im ≤ 14127 / 62500 ∧
      -(1377 / 10000) * z.re - z.im ≤ 210321 / 1000000} ∧
    IsConvexRigidUniversalCover K ∧ volume K = ENNReal.ofReal
      (6904434120858907849280850330945750058482408537 /
        27773628828406650464181228220407711814625000000) :=
  ⟨octagon.K, octagon_K_eq, octagon_covers, octagon_area⟩

end MoserWorm.Polygon

end
