module

public import MoserPolygon.Fifteen.Base
import MoserPolygon.Load

/-! Polygons inside the given one, with their balanced sets. -/

@[expose] public section

namespace MoserWorm.Polygon

load_polygons Fifteen "data/fifteen/inner4.txt"

namespace Fifteen

theorem ok_20 : ∀ I ∈ inner_20, I.OK fifteen := by decide +kernel
theorem eq_20 : inner_20.map (Shape.Inner.sets fifteen) = FL_20 := by decide +kernel
theorem small_20 : ∀ s ∈ FL_20, ∀ b ∈ s, b.Small := by decide +kernel
theorem ok_21 : ∀ I ∈ inner_21, I.OK fifteen := by decide +kernel
theorem eq_21 : inner_21.map (Shape.Inner.sets fifteen) = FL_21 := by decide +kernel
theorem small_21 : ∀ s ∈ FL_21, ∀ b ∈ s, b.Small := by decide +kernel
theorem ok_22 : ∀ I ∈ inner_22, I.OK fifteen := by decide +kernel
theorem eq_22 : inner_22.map (Shape.Inner.sets fifteen) = FL_22 := by decide +kernel
theorem small_22 : ∀ s ∈ FL_22, ∀ b ∈ s, b.Small := by decide +kernel
theorem ok_23 : ∀ I ∈ inner_23, I.OK fifteen := by decide +kernel
theorem eq_23 : inner_23.map (Shape.Inner.sets fifteen) = FL_23 := by decide +kernel
theorem small_23 : ∀ s ∈ FL_23, ∀ b ∈ s, b.Small := by decide +kernel
theorem ok_24 : ∀ I ∈ inner_24, I.OK fifteen := by decide +kernel
theorem eq_24 : inner_24.map (Shape.Inner.sets fifteen) = FL_24 := by decide +kernel
theorem small_24 : ∀ s ∈ FL_24, ∀ b ∈ s, b.Small := by decide +kernel

end Fifteen

end MoserWorm.Polygon

end
