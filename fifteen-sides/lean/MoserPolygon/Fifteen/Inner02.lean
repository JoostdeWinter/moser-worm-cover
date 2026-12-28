module

public import MoserPolygon.Fifteen.Base
import MoserPolygon.Load

/-! Polygons inside the given one, with their balanced sets. -/

@[expose] public section

namespace MoserWorm.Polygon

load_polygons Fifteen "data/fifteen/inner2.txt"

namespace Fifteen

theorem ok_10 : ∀ I ∈ inner_10, I.OK fifteen := by decide +kernel
theorem eq_10 : inner_10.map (Shape.Inner.sets fifteen) = FL_10 := by decide +kernel
theorem small_10 : ∀ s ∈ FL_10, ∀ b ∈ s, b.Small := by decide +kernel
theorem ok_11 : ∀ I ∈ inner_11, I.OK fifteen := by decide +kernel
theorem eq_11 : inner_11.map (Shape.Inner.sets fifteen) = FL_11 := by decide +kernel
theorem small_11 : ∀ s ∈ FL_11, ∀ b ∈ s, b.Small := by decide +kernel
theorem ok_12 : ∀ I ∈ inner_12, I.OK fifteen := by decide +kernel
theorem eq_12 : inner_12.map (Shape.Inner.sets fifteen) = FL_12 := by decide +kernel
theorem small_12 : ∀ s ∈ FL_12, ∀ b ∈ s, b.Small := by decide +kernel
theorem ok_13 : ∀ I ∈ inner_13, I.OK fifteen := by decide +kernel
theorem eq_13 : inner_13.map (Shape.Inner.sets fifteen) = FL_13 := by decide +kernel
theorem small_13 : ∀ s ∈ FL_13, ∀ b ∈ s, b.Small := by decide +kernel
theorem ok_14 : ∀ I ∈ inner_14, I.OK fifteen := by decide +kernel
theorem eq_14 : inner_14.map (Shape.Inner.sets fifteen) = FL_14 := by decide +kernel
theorem small_14 : ∀ s ∈ FL_14, ∀ b ∈ s, b.Small := by decide +kernel

end Fifteen

end MoserWorm.Polygon

end
