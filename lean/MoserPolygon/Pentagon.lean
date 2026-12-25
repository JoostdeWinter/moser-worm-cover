module

public import MoserPolygon.Shape
import MoserPolygon.Load

/-!
# The pentagon

The pentagon has the corners `(0, 0)`, `(a, ±b)`, `(c, ±d)` with `a ≈ 0.38564`,
`b ≈ 0.50675`, `c = 0.46335`, `d ≈ 0.20785`. Its area is
`166545946981 / 663650000000 = 0.25095…`.
-/

@[expose] public section

open MeasureTheory MoserWorm

namespace MoserWorm.Polygon

def pentagon : Shape where
  N := [⟨0, 1000, 0, 761⟩, ⟨50, 0, 0, 13⟩, ⟨1, 0, 0, 0⟩, ⟨50, 0, 13, 0⟩, ⟨0, 1000, 761, 0⟩]
  h := [0, 517390, 9267, 517390, 0]
  D := 20000
  P := [⟨0, 0, 0, 0⟩, ⟨511853927, 0, 0, 672607000⟩, ⟨615004455, 0, 0, 275874200⟩,
    ⟨615004455, 0, 275874200, 0⟩, ⟨511853927, 0, 672607000, 0⟩]
  e := 1327300000
  T := [⟨0, 1, 4, 501, 30440, 1021⟩, ⟨0, 3, 4, 1021, 30440, 501⟩, ⟨0, 2, 4, 1, 2000, 1⟩]
  dirs := [⟨0, 437, 899, 0⟩, ⟨0, 437, 0, 899⟩, ⟨1000, 0, 0, 0⟩]
  far := (1, 4)

theorem pentagon_ok : pentagon.OK := by decide +kernel

namespace Pentagon

def D : ℕ := 20000
def B : List Br := [⟨15749351600, ⟨0, 501000, 0, 381261⟩, ⟨1522000, 0, 0, 395720⟩,
    ⟨0, 1021000, 776981, 0⟩⟩,
  ⟨15749351600, ⟨0, 1021000, 0, 776981⟩, ⟨1522000, 0, 395720, 0⟩, ⟨0, 501000, 381261, 0⟩⟩,
  ⟨18534000, ⟨0, 1000, 0, 761⟩, ⟨2000, 0, 0, 0⟩, ⟨0, 1000, 761, 0⟩⟩]
noncomputable def K : Set Plane := pentagon.K
theorem D_pos : 0 < D := by decide
theorem B_small : ∀ b ∈ B, b.Small := by decide +kernel

check_cases Pentagon "data/pentagon/0.txt"
assemble_cases Pentagon

end Pentagon
end MoserWorm.Polygon

end
