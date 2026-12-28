module

public import MoserPolygon.Fifteen.Base
import MoserPolygon.Load

/-! Polygons inside the given one, with their balanced sets. -/

@[expose] public section

namespace MoserWorm.Polygon

load_polygons Fifteen "data/fifteen/inner1.txt"

namespace Fifteen

theorem ok_5 : ∀ I ∈ inner_5, I.OK fifteen := by decide +kernel
theorem eq_5 : inner_5.map (Shape.Inner.sets fifteen) = FL_5 := by decide +kernel
theorem small_5 : ∀ s ∈ FL_5, ∀ b ∈ s, b.Small := by decide +kernel
theorem ok_6 : ∀ I ∈ inner_6, I.OK fifteen := by decide +kernel
theorem eq_6 : inner_6.map (Shape.Inner.sets fifteen) = FL_6 := by decide +kernel
theorem small_6 : ∀ s ∈ FL_6, ∀ b ∈ s, b.Small := by decide +kernel
theorem ok_7 : ∀ I ∈ inner_7, I.OK fifteen := by decide +kernel
theorem eq_7 : inner_7.map (Shape.Inner.sets fifteen) = FL_7 := by decide +kernel
theorem small_7 : ∀ s ∈ FL_7, ∀ b ∈ s, b.Small := by decide +kernel
theorem ok_8 : ∀ I ∈ inner_8, I.OK fifteen := by decide +kernel
theorem eq_8 : inner_8.map (Shape.Inner.sets fifteen) = FL_8 := by decide +kernel
theorem small_8 : ∀ s ∈ FL_8, ∀ b ∈ s, b.Small := by decide +kernel
theorem ok_9 : ∀ I ∈ inner_9, I.OK fifteen := by decide +kernel
theorem eq_9 : inner_9.map (Shape.Inner.sets fifteen) = FL_9 := by decide +kernel
theorem small_9 : ∀ s ∈ FL_9, ∀ b ∈ s, b.Small := by decide +kernel

end Fifteen

end MoserWorm.Polygon

end
