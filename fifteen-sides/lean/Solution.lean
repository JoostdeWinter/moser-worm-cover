module

public import MoserWormCover.WormDefs
public import MoserPolygon.Fifteen.Cover

@[expose] public section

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
      582442597590558689672175456270381596056470694764000000000) := 
  MoserWorm.Polygon.fifteen_main

end
