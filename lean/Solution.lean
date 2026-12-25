module

public import MoserWormCover.WormDefs
public import MoserPolygon.Octagon.Cover
public import MoserPolygon.PentagonCover

@[expose] public section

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
        27773628828406650464181228220407711814625000000) :=
  MoserWorm.Polygon.octagon_main

theorem moser_pentagon : ∃ K : Set ℂ, K = {z : ℂ |
      -z.re - 761 / 1000 * z.im ≤ 0 ∧
      z.re - 13 / 50 * z.im ≤ 51739 / 100000 ∧
      z.re ≤ 46335 / 100000 ∧
      z.re + 13 / 50 * z.im ≤ 51739 / 100000 ∧
      -z.re + 761 / 1000 * z.im ≤ 0} ∧
    MoserWorm.IsConvexRigidUniversalCover K ∧ MeasureTheory.volume K = _root_.ENNReal.ofReal (166545946981 / 663650000000) :=
  MoserWorm.Polygon.pentagon_main

end
