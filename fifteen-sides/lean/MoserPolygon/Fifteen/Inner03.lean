module

public import MoserPolygon.Fifteen.Base
import MoserPolygon.Load

/-! Polygons inside the given one, with their balanced sets. -/

@[expose] public section

namespace MoserWorm.Polygon

load_polygons Fifteen "data/fifteen/inner3.txt"

namespace Fifteen

theorem ok_15 : ∀ I ∈ inner_15, I.OK fifteen := by decide +kernel
theorem eq_15 : inner_15.map (Shape.Inner.sets fifteen) = FL_15 := by decide +kernel
theorem small_15 : ∀ s ∈ FL_15, ∀ b ∈ s, b.Small := by decide +kernel
theorem ok_16 : ∀ I ∈ inner_16, I.OK fifteen := by decide +kernel
theorem eq_16 : inner_16.map (Shape.Inner.sets fifteen) = FL_16 := by decide +kernel
theorem small_16 : ∀ s ∈ FL_16, ∀ b ∈ s, b.Small := by decide +kernel
theorem ok_17 : ∀ I ∈ inner_17, I.OK fifteen := by decide +kernel
theorem eq_17 : inner_17.map (Shape.Inner.sets fifteen) = FL_17 := by decide +kernel
theorem small_17 : ∀ s ∈ FL_17, ∀ b ∈ s, b.Small := by decide +kernel
theorem ok_18 : ∀ I ∈ inner_18, I.OK fifteen := by decide +kernel
theorem eq_18 : inner_18.map (Shape.Inner.sets fifteen) = FL_18 := by decide +kernel
theorem small_18 : ∀ s ∈ FL_18, ∀ b ∈ s, b.Small := by decide +kernel
theorem ok_19 : ∀ I ∈ inner_19, I.OK fifteen := by decide +kernel
theorem eq_19 : inner_19.map (Shape.Inner.sets fifteen) = FL_19 := by decide +kernel
theorem small_19 : ∀ s ∈ FL_19, ∀ b ∈ s, b.Small := by decide +kernel

end Fifteen

end MoserWorm.Polygon

end
