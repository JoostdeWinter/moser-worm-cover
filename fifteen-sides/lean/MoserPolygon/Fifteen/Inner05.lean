module

public import MoserPolygon.Fifteen.Base
import MoserPolygon.Load

/-! Polygons inside the given one, with their balanced sets. -/

@[expose] public section

namespace MoserWorm.Polygon

load_polygons Fifteen "data/fifteen/inner5.txt"

namespace Fifteen

theorem ok_25 : ∀ I ∈ inner_25, I.OK fifteen := by decide +kernel
theorem eq_25 : inner_25.map (Shape.Inner.sets fifteen) = FL_25 := by decide +kernel
theorem small_25 : ∀ s ∈ FL_25, ∀ b ∈ s, b.Small := by decide +kernel
theorem ok_26 : ∀ I ∈ inner_26, I.OK fifteen := by decide +kernel
theorem eq_26 : inner_26.map (Shape.Inner.sets fifteen) = FL_26 := by decide +kernel
theorem small_26 : ∀ s ∈ FL_26, ∀ b ∈ s, b.Small := by decide +kernel
theorem ok_27 : ∀ I ∈ inner_27, I.OK fifteen := by decide +kernel
theorem eq_27 : inner_27.map (Shape.Inner.sets fifteen) = FL_27 := by decide +kernel
theorem small_27 : ∀ s ∈ FL_27, ∀ b ∈ s, b.Small := by decide +kernel
theorem ok_28 : ∀ I ∈ inner_28, I.OK fifteen := by decide +kernel
theorem eq_28 : inner_28.map (Shape.Inner.sets fifteen) = FL_28 := by decide +kernel
theorem small_28 : ∀ s ∈ FL_28, ∀ b ∈ s, b.Small := by decide +kernel
theorem ok_29 : ∀ I ∈ inner_29, I.OK fifteen := by decide +kernel
theorem eq_29 : inner_29.map (Shape.Inner.sets fifteen) = FL_29 := by decide +kernel
theorem small_29 : ∀ s ∈ FL_29, ∀ b ∈ s, b.Small := by decide +kernel

end Fifteen

end MoserWorm.Polygon

end
