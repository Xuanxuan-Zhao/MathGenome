import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.PvmBounded
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C03_01

open ExpandedFA.SpectralMeasure MeasureTheory Filter
namespace FourVolumeAnalysis.AN09.PVMSpec
universe u

/-- The PVM structure includes normalization, self-adjointness, the intersection
law and strong countable additivity. Resolves uses all regular matrix measures,
with indices y,x for the source coefficient of x against y. -/
def projectionValuedSpectralTheorem : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] (N : H →L[ℂ] H), IsStarNormal N →
    ∃ E : ProjectionValuedMeasure (spectrum ℂ N) H,
      NormalPVM.Spec.Resolves N E ∧
      (∀ F : ProjectionValuedMeasure (spectrum ℂ N) H,
        NormalPVM.Spec.Resolves N F → samePVMValue F E) ∧
      E.spectralIntegral (fun z => (z : ℂ)) = N ∧
      BorelNormSpectrum.Spec.BorelCalculus E E.spectralIntegral ∧
      (∀ Φ : C(spectrum ℂ N, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H), Isometry Φ →
        Φ ((ContinuousMap.id ℂ).restrict (spectrum ℂ N)) = N →
        ∀ f : C(spectrum ℂ N, ℂ), E.spectralIntegral f = Φ f) ∧
      (∀ x B, MeasurableSet B →
        E.diagonalMeasure x B = ENNReal.ofReal (‖E B x‖ ^ 2)) ∧
      (∀ f, Spec.IsBoundedMeasurable f →
        (∀ x, ‖E.spectralIntegral f x‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂E.diagonalMeasure x) ∧
        ‖E.spectralIntegral f‖ = pvmEssentialSupValue E f ∧
        spectrum ℂ (E.spectralIntegral f) = pvmEssentialRangeValue E f) ∧
      (∀ a : ℕ → spectrum ℂ N → ℂ, (∀ n, Measurable (a n)) →
        (∃ C : ℝ, ∀ n z, ‖a n z‖ ≤ C) →
        pvmAEValue E (fun z => ∃ w, Tendsto (fun n => a n z) atTop (nhds w)) →
        (∃ g : spectrum ℂ N → ℂ, Spec.IsBoundedMeasurable g ∧
          ∃ B, MeasurableSet B ∧ E B = 0 ∧ (∀ z ∈ B, g z = 0) ∧
            ∀ z ∉ B, Tendsto (fun n => a n z) atTop (nhds (g z))) ∧
        ∀ g, Spec.IsBoundedMeasurable g →
          pvmAEValue E (fun z => Tendsto (fun n => a n z) atTop (nhds (g z))) →
          ∀ x, Tendsto (fun n => E.spectralIntegral (a n) x) atTop
            (nhds (E.spectralIntegral g x))) ∧
      ∀ T : H →L[ℂ] H, Commute T N → Commute T (star N) →
        ∀ B, MeasurableSet B → Commute T (E B)

end FourVolumeAnalysis.AN09.PVMSpec
