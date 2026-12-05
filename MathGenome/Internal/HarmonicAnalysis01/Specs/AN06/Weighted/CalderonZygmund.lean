import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Weighted.HomogeneousPrincipalValues
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Weighted.SingularMaximalTruncation

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Specs.AN06.Weighted

open Specs.AN06.Geometry (Point)
open Specs.AN06.SingularIntegrals

/-- Weighted bounds for the compatible extension and its maximal radial
truncation, with convergence of the truncations in the homogeneous mean-zero
case. Uniqueness of the compatible extension identifies the limit operator
in the homogeneous clause with the operator in the estimate. -/
def WeightedCalderonZygmund : Prop :=
  (∀ {d : ℕ}, 0 < d →
    ∀ (T : Operator d) (K : Kernel d) (α : ℝ) (A : ℝ≥0), StandardKernel T K α A →
    ∀ (p : ℝ) (w : Point d → ℝ) (hp : 1 < p), isApValue p w →
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using hp.le⟩
    ∃ S : WeightedComplexOperator p w,
      WeightedOperatorAgrees T S ∧
      (∀ R : WeightedComplexOperator p w, WeightedOperatorAgrees T R → R = S) ∧
      ∃ C : ℝ≥0, ∀ (f : Point d → ℂ)
        (hf : MemLp f (ENNReal.ofReal p) (weightMeasureValue w)),
        (∀ x : Point d,
          (∀ ε : ℝ, 0 < ε → IntegrableOn (fun y => K x y * f y)
            {y | ε < ‖x - y‖} volume) ∧
          ContinuousOn (fun ε => radialTruncation K f ε x) (Ioi 0)) ∧
        Measurable (maximalTruncation K f) ∧
        weightedLpNormValue p w (S (hf.toLp f) : Point d → ℂ) +
          weightedLpNormValue p w (maximalTruncation K f) ≤
          (C : ℝ≥0∞) * weightedLpNormValue p w f) ∧
  HomogeneousWeightedPrincipalValues

end Specs.AN06.Weighted
