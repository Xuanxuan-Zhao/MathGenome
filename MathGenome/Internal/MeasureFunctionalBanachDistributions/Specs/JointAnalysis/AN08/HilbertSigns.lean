import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.D01_TYPE_DEF
import Mathlib.Analysis.InnerProductSpace.Basic

namespace Specs.JointAnalysis.AN08.Rademacher
universe u

def expectation_norm_signSum_sqType : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {N : ℕ} (x : Fin N → X),
    (SignLaw.expectation fun ω => ‖SignLaw.signSum x ω‖ ^ 2) = ∑ i, ‖x i‖ ^ 2

def hilbert_type_cotypeType : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [InnerProductSpace ℝ X],
    hasType X 2 1 ∧ hasCotype X 2 1

end Specs.JointAnalysis.AN08.Rademacher
