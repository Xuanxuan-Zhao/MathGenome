import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.SignLaw

namespace Specs.JointAnalysis.AN08.D01_KAHANE
open SignLaw
universe u

def kahaneType : Prop :=
  ∀ p q : ℝ, 0 < p → 0 < q → ∃ K : ℝ, 0 < K ∧
    ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (N : ℕ) (x : Fin N → E), moment q (signSum x) ≤ K * moment p (signSum x)

end Specs.JointAnalysis.AN08.D01_KAHANE
