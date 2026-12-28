import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.ContourOperators
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.BanachAlgebra.RieszSplitting

namespace FourVolumeAnalysis.AN09

open Set ExpandedFA.BanachAlgebra.RieszSplitting

universe u

/-- A common projection for all holomorphic cutoffs. SplittingData includes
both closed ranges, the projection/addition equivalence, and exact spectra
of the two restrictions, including on trivial summands. -/
theorem rieszLocalization :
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

 := by
  intro X _ _ _ T K₁ K₂ h₁ h₂ hd hK
  obtain ⟨V₁, V₂, o₁, o₂, dV, s₁, s₂, hg⟩ :=
    separating_neighborhoods K₁ K₂ h₁ h₂ hd
  let g := V₁.indicator (fun _ => (1 : ℂ))
  have g₁ : EqOn g (fun _ => 1) V₁ := fun _ hz => indicator_of_mem hz _
  have g₂ : EqOn g (fun _ => 0) V₂ := fun _ hz =>
    indicator_of_notMem (fun h => Set.disjoint_left.mp dV h hz) _
  have hV : spectrum ℂ T ⊆ V₁ ∪ V₂ := by
    rw [hK]
    exact union_subset_union s₁ s₂
  refine ⟨holomorphicValue T (V₁ ∪ V₂) g,
    riesz_splitting X T K₁ K₂ h₁ h₂ hd hK V₁ V₂ g o₁ o₂ dV s₁ s₂ g₁ g₂,
    ?_, ⟨V₁, V₂, o₁, o₂, dV, s₁, s₂, hg, rfl⟩, ?_⟩
  · intro S hS
    rcases subsingleton_or_nontrivial X with hX | hX
    · exact Subsingleton.elim _ _
    · exact ((contourOperators T _ (o₁.union o₂) hV).2.2.2 g hg).2.2.2.2 S hS
  · rintro U f oU hU hf ⟨U₁, U₂, a₁, a₂, _, b₁, b₂, f₁, f₂⟩
    rcases subsingleton_or_nontrivial X with hX | hX
    · exact Subsingleton.elim _ _
    -- Intersect the neighborhoods piece by piece so the values match.
    let W := U ∩ ((U₁ ∩ V₁) ∪ (U₂ ∩ V₂))
    have oW : IsOpen W := oU.inter ((a₁.inter o₁).union (a₂.inter o₂))
    have hW : spectrum ℂ T ⊆ W := by
      refine subset_inter hU ?_
      rw [hK]
      exact union_subset_union (subset_inter b₁ s₁) (subset_inter b₂ s₂)
    have hw : W ⊆ U ∩ (V₁ ∪ V₂) :=
      inter_subset_inter_right _ (union_subset_union inter_subset_right inter_subset_right)
    apply ((contourOperators T U oU hU).2.2.2 f hf).2.1 _ W g (o₁.union o₂) oW hW hw hg
    rintro z ⟨_, h | h⟩
    · exact (f₁ h.1).trans (g₁ h.2).symm
    · exact (f₂ h.1).trans (g₂ h.2).symm

end FourVolumeAnalysis.AN09
