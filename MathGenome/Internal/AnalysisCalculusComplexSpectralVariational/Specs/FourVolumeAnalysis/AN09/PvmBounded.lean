import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.PVM

noncomputable section
open ExpandedFA.SpectralMeasure MeasureTheory Filter
open scoped InnerProductSpace
namespace FourVolumeAnalysis.AN09.PVMSpec
universe u v

def boundedCalculus : Prop := ∀ {Ω : Type u} {H : Type v} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    Spec.SourceRealization (S := Ω) (H := H) ∧
    ∀ E : ProjectionValuedMeasure Ω H,
    BorelNormSpectrum.Spec.BorelCalculus E E.spectralIntegral ∧
    (∀ B : Set Ω, MeasurableSet B →
      E.spectralIntegral (B.indicator (fun _ => 1)) = E B) ∧
    (∀ x, E.diagonalMeasure x Set.univ = ENNReal.ofReal (‖x‖ ^ 2)) ∧
    (∀ x y, (E.coefficientMeasure y x).variation Set.univ ≤ ENNReal.ofReal (‖x‖ * ‖y‖)) ∧
    ∀ f, Spec.IsBoundedMeasurable f →
      ‖E.spectralIntegral f‖ = pvmEssentialSupValue E f ∧
      (Subsingleton H → pvmEssentialSupValue E f = 0) ∧
      (∀ x, ‖E.spectralIntegral f x‖ ^ 2 = ∫ s, ‖f s‖ ^ 2 ∂E.diagonalMeasure x) ∧
      (∀ x y, ⟪y, E.spectralIntegral f x⟫_ℂ =
        (E.coefficientMeasure y x).integral f (ContinuousLinearMap.mul ℝ ℂ)) ∧
      ∀ g, Spec.IsBoundedMeasurable g → pvmAEValue E (fun s => f s = g s) →
        E.spectralIntegral f = E.spectralIntegral g

def boundedStrong : Prop := ∀ {Ω : Type u} {H : Type v} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : ProjectionValuedMeasure Ω H) (f : ℕ → Ω → ℂ),
    (∀ n, Measurable (f n)) → (∃ C : ℝ, ∀ n s, ‖f n s‖ ≤ C) →
    ∀ g : Ω → ℂ, Spec.IsBoundedMeasurable g →
    pvmAEValue E (fun s => Tendsto (fun n => f n s) atTop (nhds (g s))) →
    ∀ x, Tendsto (fun n => E.spectralIntegral (f n) x) atTop (nhds (E.spectralIntegral g x))

def boundedLimit : Prop := ∀ {Ω : Type u} {H : Type v} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : ProjectionValuedMeasure Ω H) (f : ℕ → Ω → ℂ),
    (∀ n, Measurable (f n)) → (∃ C : ℝ, ∀ n s, ‖f n s‖ ≤ C) →
    pvmAEValue E (fun s => ∃ z, Tendsto (fun n => f n s) atTop (nhds z)) →
    ∃ g : Ω → ℂ, Spec.IsBoundedMeasurable g ∧
      pvmAEValue E (fun s => Tendsto (fun n => f n s) atTop (nhds (g s))) ∧
      ∀ x, Tendsto (fun n => E.spectralIntegral (f n) x) atTop (nhds (E.spectralIntegral g x))

end FourVolumeAnalysis.AN09.PVMSpec
