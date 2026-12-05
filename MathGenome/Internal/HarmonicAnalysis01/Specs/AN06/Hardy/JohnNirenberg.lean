import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Hardy.BMOData
import Mathlib.Analysis.SpecialFunctions.Exp

/-! The two oscillation bounds in AN-06, Theorem 3.2. -/

open MeasureTheory

namespace Specs.AN06.Hardy

open Specs.AN06.Fourier (Euclidean)

/-- A dimension constant bounds the normalized moment for every real exponent `q ≥ 1`. -/
def johnNirenbergMomentBound : Prop :=
  ∀ d : ℕ, 0 < d → ∃ C : ℝ, 0 < C ∧
    ∀ (b : BMOFunction d) (c : Euclidean d) (r : ℝ), 0 < r →
      ∀ q : ℝ, 1 ≤ q →
        IntegrableOn (fun x => ‖b.val x - ballMean b.val c r‖ ^ q) (Metric.ball c r) volume ∧
        ((volume.real (Metric.ball c r))⁻¹ *
          ∫ x in Metric.ball c r, ‖b.val x - ballMean b.val c r‖ ^ q) ^ (1 / q) ≤
          C * q * bmoNorm (classOf b)

/-- Positive BMO seminorm gives a uniform normalized exponential moment. -/
def johnNirenbergExponentialBound : Prop :=
  ∀ d : ℕ, 0 < d → ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
    ∀ (b : BMOFunction d) (c : Euclidean d) (r : ℝ), 0 < r →
      0 < bmoNorm (classOf b) →
        IntegrableOn
          (fun x => Real.exp (a * ‖b.val x - ballMean b.val c r‖ / bmoNorm (classOf b)))
          (Metric.ball c r) volume ∧
        (volume.real (Metric.ball c r))⁻¹ *
          (∫ x in Metric.ball c r,
            Real.exp (a * ‖b.val x - ballMean b.val c r‖ / bmoNorm (classOf b))) ≤ C

end Specs.AN06.Hardy
