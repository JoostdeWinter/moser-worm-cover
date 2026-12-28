module

public import MoserPolygon.Fifteen.Base
import MoserPolygon.Load

/-! Polygons inside the given one, with their balanced sets. -/

@[expose] public section

namespace MoserWorm.Polygon

load_polygons Fifteen "data/fifteen/inner0.txt"

namespace Fifteen

theorem ok_0 : ∀ I ∈ inner_0, I.OK fifteen := by decide +kernel
theorem eq_0 : inner_0.map (Shape.Inner.sets fifteen) = FL_0 := by decide +kernel
theorem small_0 : ∀ s ∈ FL_0, ∀ b ∈ s, b.Small := by decide +kernel
theorem ok_1 : ∀ I ∈ inner_1, I.OK fifteen := by decide +kernel
theorem eq_1 : inner_1.map (Shape.Inner.sets fifteen) = FL_1 := by decide +kernel
theorem small_1 : ∀ s ∈ FL_1, ∀ b ∈ s, b.Small := by decide +kernel
theorem ok_2 : ∀ I ∈ inner_2, I.OK fifteen := by decide +kernel
theorem eq_2 : inner_2.map (Shape.Inner.sets fifteen) = FL_2 := by decide +kernel
theorem small_2 : ∀ s ∈ FL_2, ∀ b ∈ s, b.Small := by decide +kernel
theorem ok_3 : ∀ I ∈ inner_3, I.OK fifteen := by decide +kernel
theorem eq_3 : inner_3.map (Shape.Inner.sets fifteen) = FL_3 := by decide +kernel
theorem small_3 : ∀ s ∈ FL_3, ∀ b ∈ s, b.Small := by decide +kernel
theorem ok_4 : ∀ I ∈ inner_4, I.OK fifteen := by decide +kernel
theorem eq_4 : inner_4.map (Shape.Inner.sets fifteen) = FL_4 := by decide +kernel
theorem small_4 : ∀ s ∈ FL_4, ∀ b ∈ s, b.Small := by decide +kernel

end Fifteen

end MoserWorm.Polygon

end
