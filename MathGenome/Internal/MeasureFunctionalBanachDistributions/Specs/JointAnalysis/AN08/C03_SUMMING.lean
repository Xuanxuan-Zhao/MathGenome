import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C03_MULTIPLIERS
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C03_JAMES
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.Schur

open ExpandedFA.P1 C01SequenceSpaces DualBasisBasicity.Spec
namespace JointAnalysis.AN08.Bases.Spec

/-- Source term n+1 is the sum of unit vectors indexed 0 through n. -/
def summingType : Prop :=
  ∀ (𝕜 : Type*) [RCLike 𝕜],
    let s : ℕ → SequenceC0 𝕜 := fun n => Schur.c0PartialSums (n+1)
    IsSchauderBasisValue (𝕜 := 𝕜) s ∧
    ¬ IsUnconditionalBasisValue (𝕜 := 𝕜) s ∧
    ¬ IsBoundedlyComplete (𝕜 := 𝕜) s ∧
    ∀ b : SchauderBasis 𝕜 (SequenceC0 𝕜), b.basis = s → ¬ IsShrinking b

end JointAnalysis.AN08.Bases.Spec
