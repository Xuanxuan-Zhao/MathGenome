import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.FourierInterchange
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C03_01

namespace JointAnalysis.AN11.Expected
open P102.U4 P102.Specs.U3.TemperedFourier

/-- AN11-C03-03. The smooth dual acts on Schwartz functions by restriction.
The exponent is fixed before the choice of coordinate derivative. -/
def compactFourierRepresentation : Prop :=
  ∀ {d : ℕ} (u : DistributionSpace ℂ (Ambient d)) (h : IsCompact (relativeSupport u)),
    ∃ T : P102.Specs.U3.Tempered d,
      (∀ φ : WholeTests d ℂ, T (testToSchwartz d ℂ φ) = u φ) ∧
      (∀ ψ, T ψ = compactExtensionValue u h (schwartzToSmooth d ℂ ψ)) ∧
      Induces (fourierStrong_value d T) (compactFourierValue u h) ∧
      ContDiff ℝ (⊤ : ℕ∞) (compactFourierValue u h) ∧
      ∃ m : ℕ, ∀ l : List (Fin d), ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : Space d,
        ‖partialWord (compactFourierValue u h) l ξ‖ ≤ C * (1 + ‖ξ‖)^m

end JointAnalysis.AN11.Expected
