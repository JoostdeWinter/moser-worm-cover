module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.MetricSpace.Isometry

/-!
# Two convex covers for Moser's worm problem

Moser's worm problem asks for the smallest area of a set in the plane that covers every curve of
length one. Here the set is convex and may be rotated and moved, without reflections. This is the
constant `13a` on the page "Optimization Constants in Mathematics".

* `moser_octagon`: a convex shape with eight sides and area `0.24859675930417513…`.
* `moser_pentagon`: a convex pentagon with area `0.25095448953665334…`.

The definitions are those of the formalizations by Ethan Keller and G. Du (Apache License 2.0):
a unit arc is a continuous curve on `[0, 1]` with length (total variation) one, and a rigid motion
is `z ↦ u z + t` with `‖u‖ = 1`.
-/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal

noncomputable section

namespace MoserWorm

/-- The Euclidean plane, with its usual norm and Lebesgue measure. -/
abbrev Plane := ℂ

/-- The closed unit interval `[0, 1] ⊂ ℝ` parametrizing planar unit arcs. -/
abbrev I01 : Set ℝ := Icc 0 1

/-- Euclidean arc length of `γ : ℝ → Plane` over `[0, 1]`, given by total variation `eVariationOn γ I01`. -/
def arcLength (γ : ℝ → Plane) : ℝ≥0∞ := eVariationOn γ I01

/-- Image (trace) `γ '' [0, 1]` of a parametrized planar curve `γ`. -/
def trace (γ : ℝ → Plane) : Set Plane := γ '' I01

/-- Predicate asserting that `γ` is continuous on `[0, 1]` with total Euclidean arc length `1`. -/
def IsUnitArc (γ : ℝ → Plane) : Prop :=
  ContinuousOn γ I01 ∧ arcLength γ = 1

/-- Orientation-preserving rigid motion of the plane: rotation + translation, no reflection. -/
def IsRigidMotion (g : Plane ≃ᵢ Plane) : Prop :=
  ∃ u t : ℂ, ‖u‖ = 1 ∧ ∀ z, g z = u * z + t

/-- Coverage by orientation-preserving rigid motions only (`C_13a` convention). -/
def CoversRigid (K : Set Plane) (γ : ℝ → Plane) : Prop :=
  ∃ g : Plane ≃ᵢ Plane, IsRigidMotion g ∧ g '' trace γ ⊆ K

/-- A subset `K ⊆ ℂ` is a rigid universal cover if it covers every unit-length planar arc by rigid motions. -/
def IsRigidUniversalCover (K : Set Plane) : Prop :=
  ∀ γ, IsUnitArc γ → CoversRigid K γ

/-- A convex rigid universal cover (Moser's convex worm cover problem, `C_13a`). -/
def IsConvexRigidUniversalCover (K : Set Plane) : Prop :=
  Convex ℝ K ∧ IsRigidUniversalCover K

end MoserWorm

end

/-- The shape with eight sides is convex, covers every curve of length one after a rotation and a
translation, and has this area. -/
theorem moser_octagon : ∃ K : Set ℂ, K = {z : ℂ |
      z.re + 3041 / 10000 * z.im ≤ 34293 / 100000 ∧
      z.re + 5651 / 10000 * z.im ≤ 35379 / 125000 ∧
      z.re + 9093 / 10000 * z.im ≤ 1387 / 5000 ∧
      8623 / 10000 * z.re + z.im ≤ 12369 / 40000 ∧
      1893 / 2500 * z.re + z.im ≤ 20251 / 62500 ∧
      -z.re - 17 / 400 * z.im ≤ 51357 / 250000 ∧
      -(2307 / 5000) * z.re - z.im ≤ 14127 / 62500 ∧
      -(1377 / 10000) * z.re - z.im ≤ 210321 / 1000000} ∧
    MoserWorm.IsConvexRigidUniversalCover K ∧ MeasureTheory.volume K = _root_.ENNReal.ofReal
      (6904434120858907849280850330945750058482408537 /
        27773628828406650464181228220407711814625000000) := by sorry

/-- The same for the pentagon. -/
theorem moser_pentagon : ∃ K : Set ℂ, K = {z : ℂ |
      -z.re - 761 / 1000 * z.im ≤ 0 ∧
      z.re - 13 / 50 * z.im ≤ 51739 / 100000 ∧
      z.re ≤ 46335 / 100000 ∧
      z.re + 13 / 50 * z.im ≤ 51739 / 100000 ∧
      -z.re + 761 / 1000 * z.im ≤ 0} ∧
    MoserWorm.IsConvexRigidUniversalCover K ∧ MeasureTheory.volume K = _root_.ENNReal.ofReal (166545946981 / 663650000000) := by sorry
