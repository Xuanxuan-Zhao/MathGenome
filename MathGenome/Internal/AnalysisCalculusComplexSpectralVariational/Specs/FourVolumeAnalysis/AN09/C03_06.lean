import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C03_02
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.PvmTruncations

open ExpandedFA.SpectralMeasure
namespace FourVolumeAnalysis.AN09.PVMSpec
universe u v

/-- The ambient spectral measures act by preimage under the spectrum inclusions.
Ambient symbols are pulled back along those same inclusions. -/
def fugledePutnam : Prop :=
  ∀ {H : Type u} {K : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (N : H →L[ℂ] H) (M : K →L[ℂ] K) (S : H →L[ℂ] K),
    IsStarNormal N → IsStarNormal M → S.comp N = M.comp S →
    S.comp N.adjoint = M.adjoint.comp S ∧
    (∃ E, NormalPVM.Spec.Resolves N E) ∧
    (∃ F, NormalPVM.Spec.Resolves M F) ∧
    ∀ (E : ProjectionValuedMeasure (spectrum ℂ N) H)
      (F : ProjectionValuedMeasure (spectrum ℂ M) K),
      NormalPVM.Spec.Resolves N E → NormalPVM.Spec.Resolves M F →
      (∀ B : Set ℂ, MeasurableSet B →
        S.comp (E (Subtype.val ⁻¹' B)) = (F (Subtype.val ⁻¹' B)).comp S) ∧
      (∀ f : ℂ → ℂ, Spec.IsBoundedMeasurable f →
        S.comp (E.spectralIntegral (f ∘ Subtype.val)) =
          (F.spectralIntegral (f ∘ Subtype.val)).comp S) ∧
      ∀ f : ℂ → ℂ, Measurable f →
        ∀ x : (pvmIntegralValue E (f ∘ Subtype.val)).domain,
          ∃ hx : S x ∈ (pvmIntegralValue F (f ∘ Subtype.val)).domain,
            S (pvmIntegralValue E (f ∘ Subtype.val) x) =
              pvmIntegralValue F (f ∘ Subtype.val) ⟨S x, hx⟩

end FourVolumeAnalysis.AN09.PVMSpec
