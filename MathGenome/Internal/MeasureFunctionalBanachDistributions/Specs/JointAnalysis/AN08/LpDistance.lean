import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C05_BM_DEF
import Mathlib.Analysis.InnerProductSpace.PiL2

open scoped ENNReal
namespace JointAnalysis.AN08.BM.Spec

/-- The reciprocal exponent at infinity is zero by ENNReal.toReal_top. -/
def lpDistanceType : Prop :=
  ∀ (n : ℕ) [NeZero n] (p : ℝ≥0∞) [Fact (1 ≤ p)],
    distanceValue ℝ (PiLp p (fun _ : Fin n => ℝ)) (EuclideanSpace ℝ (Fin n)) =
      (n : ℝ) ^ |1 / p.toReal - 1 / 2|

end JointAnalysis.AN08.BM.Spec
