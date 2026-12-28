import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.PvmTruncations

noncomputable section
open ExpandedFA.SpectralMeasure MeasureTheory
namespace FourVolumeAnalysis.AN09.PVMSpec
universe u w v

abbrev pvmImageType := ∀ {S : Type u} {T : Type w} {H : Type v}
    [MeasurableSpace S] [MeasurableSpace T]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    ProjectionValuedMeasure S H → ∀ f : S → T, Measurable f → ProjectionValuedMeasure T H

abbrev pvmImageValue : pvmImageType.{u,w,v} := fun E f hf =>
  { toFun := fun B => E (f ⁻¹' B)
    univ := E.univ
    selfAdjoint := fun B hB => E.selfAdjoint _ (hf hB)
    inter := fun B C hB hC => E.inter _ _ (hf hB) (hf hC)
    iUnion := by
      intro B hB hd x
      rw [Set.preimage_iUnion]
      exact E.iUnion (fun n => f ⁻¹' B n) (fun n => hf (hB n))
        (fun _ _ hij => (hd hij).preimage f) x }

def pvmImageLaws : Prop := ∀ {S : Type u} {T : Type w} {H : Type v}
    [MeasurableSpace S] [MeasurableSpace T]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : ProjectionValuedMeasure S H) (f : S → T) (hf : Measurable f),
    (∀ x, (pvmImageValue E f hf).diagonalMeasure x = (E.diagonalMeasure x).map f) ∧
    (∀ g, Spec.IsBoundedMeasurable g →
      (pvmImageValue E f hf).spectralIntegral g = E.spectralIntegral (g ∘ f)) ∧
    (∀ g : T → ℂ, Measurable g →
      pvmIntegralValue (pvmImageValue E f hf) g = pvmIntegralValue E (g ∘ f) ∧
      ∀ x, x ∈ (pvmIntegralValue (pvmImageValue E f hf) g).domain ↔
        (∫⁻ s, ENNReal.ofReal (‖g (f s)‖ ^ 2) ∂E.diagonalMeasure x) < ⊤) ∧
    ∀ k : S → T, ∀ hk : Measurable k, pvmAEValue E (fun s => f s = k s) →
      samePVMValue (pvmImageValue E f hf) (pvmImageValue E k hk)

def pvmIntegral_congr : Prop := ∀ {S : Type u} {H : Type v} [MeasurableSpace S]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : ProjectionValuedMeasure S H) (f g : S → ℂ), Measurable f → Measurable g →
    pvmAEValue E (fun s => f s = g s) → pvmIntegralValue E f = pvmIntegralValue E g

end FourVolumeAnalysis.AN09.PVMSpec
