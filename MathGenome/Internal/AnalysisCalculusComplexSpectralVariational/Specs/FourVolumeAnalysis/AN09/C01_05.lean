import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.Contours
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.BanachAlgebra.RieszSplitting

namespace Specs.FourVolumeAnalysis.AN09

open Set ExpandedFA.BanachAlgebra.RieszSplitting

universe u

/-- A common projection for all holomorphic cutoffs. SplittingData includes
both closed ranges, the projection/addition equivalence, and exact spectra
of the two restrictions, including on trivial summands. -/
def rieszLocalization : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (T : X →L[ℂ] X) (K₁ K₂ : Set ℂ),
    IsCompact K₁ → IsCompact K₂ → Disjoint K₁ K₂ → spectrum ℂ T = K₁ ∪ K₂ →
    ∃ P : X →L[ℂ] X,
      Spec.SplittingData T P K₁ K₂ ∧
      (∀ S : X →L[ℂ] X, Commute S T → Commute S P) ∧
      (∃ V₁ V₂ : Set ℂ, IsOpen V₁ ∧ IsOpen V₂ ∧ Disjoint V₁ V₂ ∧
        K₁ ⊆ V₁ ∧ K₂ ⊆ V₂ ∧
        DifferentiableOn ℂ (V₁.indicator (fun _ => (1 : ℂ))) (V₁ ∪ V₂) ∧
        holomorphicValue T (V₁ ∪ V₂) (V₁.indicator (fun _ => 1)) = P) ∧
      ∀ (U : Set ℂ) (f : ℂ → ℂ), IsOpen U → spectrum ℂ T ⊆ U →
        DifferentiableOn ℂ f U →
        (∃ U₁ U₂ : Set ℂ, IsOpen U₁ ∧ IsOpen U₂ ∧ Disjoint U₁ U₂ ∧
          K₁ ⊆ U₁ ∧ K₂ ⊆ U₂ ∧ EqOn f (fun _ => 1) U₁ ∧ EqOn f (fun _ => 0) U₂) →
        holomorphicValue T U f = P

end Specs.FourVolumeAnalysis.AN09
