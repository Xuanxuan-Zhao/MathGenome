import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.ProductTests
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TestOrder

open TopologicalSpace P102.U4 JointAnalysis.AN07
namespace JointAnalysis.AN11

def IteratedPairing {a b c : ℕ} {U : Opens (Space a)} {V : Opens (Space b)}
    {W : Opens (Space c)} (join : Space a × Space b → Space c)
    (u : DistributionSpace ℂ U) (v : DistributionSpace ℂ V)
    (T : DistributionSpace ℂ W) : Prop :=
  ∀ Φ : TestSpace ℂ W, ∃ ψ : TestSpace ℂ U, T Φ = u ψ ∧
    ∀ x : Space a, ∃ φ : TestSpace ℂ V, (∀ y, φ y = Φ (join (x,y))) ∧ ψ x = v φ

def Expected.tensorProduct : Prop :=
  ∀ (a b : ℕ) (U : Opens (Space a)) (V : Opens (Space b))
    (u : DistributionSpace ℂ U) (v : DistributionSpace ℂ V),
  ∃ T : DistributionSpace ℂ (productOpen U V),
    IteratedPairing (splitCoords a b).symm u v T ∧
    IteratedPairing (fun p => (splitCoords a b).symm p.swap) v u T ∧
    relativeSupport T = splitCoords a b ⁻¹' (relativeSupport u ×ˢ relativeSupport v)

end JointAnalysis.AN11
