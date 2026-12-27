import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.D03_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C02_04

namespace JointAnalysis.AN11.Expected
open TopologicalSpace P102.U4 JointAnalysis.AN07

def tensorWavefront : Prop :=
  ∀ {a b : ℕ} {U : Opens (Space a)} {V : Opens (Space b)}
    {u : DistributionSpace ℂ U} {v : DistributionSpace ℂ V}
    {T : DistributionSpace ℂ (productOpen U V)},
    IteratedPairing (splitCoords a b).symm u v T →
    ∀ z ζ, (z, ζ) ∈ wavefrontSetValue T →
      ((splitCoords a b ζ).1 ≠ 0 ∨ (splitCoords a b ζ).2 ≠ 0) ∧
      ((splitCoords a b z).1, (splitCoords a b ζ).1) ∈ wavefrontSetZeroValue u ∧
      ((splitCoords a b z).2, (splitCoords a b ζ).2) ∈ wavefrontSetZeroValue v

end JointAnalysis.AN11.Expected
