import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.Tests
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C02_03

open TopologicalSpace P102.U4 ExpandedFA.P1

namespace JointAnalysis.AN07.TestCompactnessSpec

def finiteNet : Prop :=
  ∀ (d : ℕ) (𝕜 : Type) [RCLike 𝕜] (K : Compacts (Space d))
    (A : Set (FixedSupport d 𝕜 K)), Bounded A →
    ∀ (m : ℕ) (ε : ℝ), 0 < ε →
      ∃ T : Set (FixedSupport d 𝕜 K), T.Finite ∧ T ⊆ A ∧
        ∀ f ∈ A, ∃ g ∈ T, coordinateSupSeminorm 𝕜 K m (f - g) < ε

end JointAnalysis.AN07.TestCompactnessSpec
