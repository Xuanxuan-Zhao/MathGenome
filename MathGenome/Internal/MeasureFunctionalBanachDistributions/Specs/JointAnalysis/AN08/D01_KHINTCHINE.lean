import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.SignLaw

namespace Specs.JointAnalysis.AN08.D01_KHINTCHINE
open SignLaw

def moment_twoType : Prop :=
  ∀ (N : ℕ) (a : Fin N → ℝ),
    moment 2 (signSum a) = Real.sqrt (∑ i, a i ^ 2)

def khintchineType : Prop :=
  ∀ p : ℝ, 0 < p → ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
    ∀ (N : ℕ) (a : Fin N → ℝ),
      A * Real.sqrt (∑ i, a i ^ 2) ≤ moment p (signSum a) ∧
      moment p (signSum a) ≤ B * Real.sqrt (∑ i, a i ^ 2)

end Specs.JointAnalysis.AN08.D01_KHINTCHINE
