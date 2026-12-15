import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MTorusLower
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MTorusUpper
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MFourierTests
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MTorusFormula

open MeasureTheory
open scoped ENNReal

namespace Geo05

variable (F : PlaneNorm) [m : MetricSpace (Flat F)] [CompactSpace (Flat F)]
  [BorelSpace (Flat F)] [IsProbabilityMeasure (flatMeasure F)]

private theorem cheegerEnergy_le_fieldEnergy_of_pullback (hm : m.toDist.dist = flatDist F)
    (u : Lp ℝ 2 (flatMeasure F)) (G : TorusVectorL2)
    (hG : HasDistributionalGradient ((flatL2Equiv F).symm u) G) :
    cheegerEnergy (flatMeasure F) u ≤ ENNReal.ofReal (fieldEnergy F G) := by
  have hupper := cheegerEnergy_le_fieldEnergy F hm ((flatL2Equiv F).symm u) G hG
  rw [(flatL2Equiv F).apply_symm_apply u] at hupper
  exact hupper.1

/-- Finite Cheeger energy on a flat normed torus characterizes periodic W¹,². -/
theorem cheegerEnergy_lt_top_iff_periodicSobolev (hm : m.toDist.dist = flatDist F)
    (u : Lp ℝ 2 (flatMeasure F)) :
    cheegerEnergy (flatMeasure F) u < ⊤ ↔ IsPeriodicSobolev ((flatL2Equiv F).symm u) := by
  constructor
  · intro hu
    obtain ⟨G, hG, _⟩ := exists_distributionalGradient_le_cheegerEnergy F hm u hu
    exact ⟨G, hG⟩
  · rintro ⟨G, hG⟩
    exact (cheegerEnergy_le_fieldEnergy_of_pullback F hm u G hG).trans_lt ENNReal.ofReal_lt_top

/-- The Cheeger energy is half the integral of the squared dual norm of the
unique periodic distributional gradient. -/
theorem cheegerEnergy_eq_fieldEnergy (hm : m.toDist.dist = flatDist F)
    (u : Lp ℝ 2 (flatMeasure F)) (G : TorusVectorL2)
    (hG : HasDistributionalGradient ((flatL2Equiv F).symm u) G) :
    cheegerEnergy (flatMeasure F) u = ENNReal.ofReal (fieldEnergy F G) := by
  have hupper := cheegerEnergy_le_fieldEnergy_of_pullback F hm u G hG
  obtain ⟨H, hH, hlower⟩ := exists_distributionalGradient_le_cheegerEnergy F hm u
    (hupper.trans_lt ENNReal.ofReal_lt_top)
  have heq : H = G := distributionalGradient_unique _ H G hH hG
  rw [heq] at hlower
  exact hupper.antisymm hlower

end Geo05
