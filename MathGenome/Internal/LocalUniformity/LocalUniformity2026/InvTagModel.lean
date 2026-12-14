import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvTagModel
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvTagModelRealization
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvTagModelDescent
import Batteries.Tactic.OpenPrivate

namespace LocalUniformity.InvTagModel

open InvTagModelSpec InvTagModelAlgebraSpec
open InvRankDataSpec.Filtration InvExtensionSpec InvMultidegreeDataSpec InvSizeSpec

open private controlledObservable_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvTagModelDescent
open private Q_mono power_mono height_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvGrid

universe u v

private theorem widenModelBound {N : NilpotentLieGroup.{u,v}} {t d : ℕ}
    {X : FilteredNilmanifold N t} {B : AdaptedIntegralBasis X d}
    {A : ℝ} {c C : ℕ} (hA : 2 ≤ A) (hc : c ≤ C) (h : ControlledModel B A c) :
    ControlledModel B A C := by
  refine ⟨h.1.trans (power_mono hA hc), h.2.imp ?_⟩
  exact fun _ ⟨hPositive, hBound, hBasis⟩ => ⟨hPositive, hBound.trans (Q_mono hA hc), hBasis⟩

/-- Restrict to the paired generators of Appendix S and divide out the last
bracket space on which the original and tagged frequencies coincide. -/
theorem rankReduction : rankReductionStatement.{u,v} := by
  intro t c
  obtain ⟨cModel, realize⟩ := InvTagModelRealization.realizePairedModel.{u,v} t c
  obtain ⟨C, descend⟩ := InvTagModelDescent.rankReduction_fromPairedModel.{u,v} t (max c cModel)
  refine ⟨C, ?_⟩
  intro A hA N d X B l η s ht hl hRank hB W L P hLW hPW hSpaces hPetal
    ηplus D b q G ξ r Θ hη hD hb hq hqBound hG hCoordinates hξ hΘ _hUnit hΘFrequency
  obtain ⟨H, Y, e, E, ι, f₁, f₂, hι, hImage, hf₁, hf₂, hΛ₁, hΛ₂, hE, hMatrix₁, hMatrix₂⟩ :=
    realize A hA N d X B l s ht hl hRank hB W L P hSpaces D b q G hD hb hq hqBound hG
      hCoordinates
  have hLayers (i : ℕ) (hi : 0 < i) :
      (lieLayerSpace Y.toFilteredLieGroup i).map ι.toLinearMap =
        generatedBracketSpan (pairedGenerators G hD s.lift W L P) 1 i := by
    apply SetLike.coe_injective
    change ι '' (lieLayerSpace Y.toFilteredLieGroup i : Set H.Algebra) = _
    rw [InvRankAlgebra.layer H t Y.toFilteredLieGroup i]
    exact hImage i hi
  have hc : c ≤ max c cModel := le_max_left _ _
  have hcModel : cModel ≤ max c cModel := le_max_right _ _
  have hΘ' : ControlledVectorObservable G.basis A (max c cModel) Θ :=
    ⟨hΘ.1.trans (Q_mono hA hc), controlledObservable_mono hA hc hΘ.2⟩
  intro m _hm constant amplitude β h petal hConstant hAmplitude hPetalValue
    original tagged F hOriginalZero hTaggedZero hOriginalCoeff hTaggedCoeff hF hFFrequency
  have hCoefficients := InvTagModelAlgebra.paired_model_coefficients_mem G hD s.lift s.rightInverse
    W L P β h constant petal amplitude hConstant hAmplitude hPetalValue
    original tagged hOriginalCoeff hTaggedCoeff
  exact descend A hA X B G hD s.lift W L P l η ηplus ξ hl hRank hη hξ hLW hPW hPetal
    (widenModelBound hA hc hB) (widenModelBound hA hc hG)
    Y E ι f₁ f₂ hΛ₁ hΛ₂ (widenModelBound hA hcModel hE) hι hf₁ hf₂ hLayers
    (fun j k => height_mono (hMatrix₁ j k) (Q_mono hA hcModel))
    (fun j k => height_mono (hMatrix₂ j k) (Q_mono hA hcModel))
    original tagged F Θ hOriginalZero hTaggedZero hCoefficients hFFrequency hΘFrequency
    (controlledObservable_mono hA hc hF) hΘ'

end LocalUniformity.InvTagModel
