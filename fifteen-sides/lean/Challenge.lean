module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.MetricSpace.Isometry

/-!
# A convex cover for Moser's worm problem, without reflections

Moser's worm problem asks for the smallest area of a set in the plane that covers every curve of
length one. Here the set is convex, and a curve may be rotated and translated but not reflected. This
is constant 13a on the page "Optimization constants in mathematics".

The theorem `moser_fifteen` gives a convex polygon with fifteen sides that covers every such curve. Its
area is `0.24736251572…`, so the constant is at most this number. The theorem does not say that this is
the smallest possible area. If reflections are allowed, a smaller cover is known (Ethan Keller,
arXiv:2609.21968, area `0.24633…`).

The definitions are those of the formalizations by Ethan Keller and G. Du (Apache License 2.0). A unit
arc is a continuous curve on `[0, 1]` with length (total variation) one. A rigid motion is a map
`z ↦ u z + t` with `‖u‖ = 1`.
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

/-- The set `K` given by these fifteen inequalities is convex, every curve of length one fits in it after
a rotation and a translation, and its area is this fraction. -/
theorem moser_fifteen : ∃ K : Set ℂ, K = {z : ℂ |
      -z.re - 423 / 5000 * z.im ≤ 174023 / 500000 ∧
      -(2639 / 5000) * z.re - z.im ≤ 249063 / 1000000 ∧
      -(4617 / 10000) * z.re - z.im ≤ 232367 / 1000000 ∧
      -(173 / 500) * z.re - z.im ≤ 41347 / 200000 ∧
      -(311 / 1250) * z.re - z.im ≤ 94047 / 500000 ∧
      z.re + 3581 / 10000 * z.im ≤ 178047 / 1000000 ∧
      z.re + 12 / 25 * z.im ≤ 6049 / 40000 ∧
      z.re + 2543 / 5000 * z.im ≤ 593 / 4000 ∧
      z.re + 1557 / 2500 * z.im ≤ 2308 / 15625 ∧
      z.re + 7163 / 10000 * z.im ≤ 30131 / 200000 ∧
      z.re + 561 / 625 * z.im ≤ 21693 / 100000 ∧
      z.re + 1937 / 2000 * z.im ≤ 248581 / 1000000 ∧
      1763 / 2000 * z.re + z.im ≤ 297207 / 1000000 ∧
      -z.re + 639 / 5000 * z.im ≤ 94229 / 250000 ∧
      -z.re + 871 / 10000 * z.im ≤ 179243 / 500000} ∧
    MoserWorm.IsConvexRigidUniversalCover K ∧ MeasureTheory.volume K = _root_.ENNReal.ofReal
      (144074466204751529338982688198378449093217520734385129829 /
      582442597590558689672175456270381596056470694764000000000) := by sorry
