import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.PvmTruncations
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.PvmBounded
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Unbounded.MeasurableSpectralCalculus

noncomputable section
open ExpandedFA.SpectralMeasure ExpandedFA.Unbounded.MeasurableSpectralCalculus
open MeasureTheory Filter
namespace FourVolumeAnalysis.AN09
universe u v

abbrev pvmIntegral : PVMSpec.pvmIntegralType.{u,v} := @PVMSpec.pvmIntegralValue.{u,v}

theorem realizationLaws : PVMSpec.realizationLaws.{u,v} := by
  intro Ω H _ _ _ _ E
  refine ⟨exists_boundedRealization E, ?_⟩
  intro C
  have hi : ∀ f, ExpandedFA.SpectralMeasure.Spec.IsBoundedMeasurable f →
      C.integral f = E.spectralIntegral f := by
    intro f hf
    obtain ⟨⟨a, ha⟩, hlim⟩ := (boundedIntegral E).2 f hf
    exact tendsto_nhds_unique (C.uniform_limit f hf a ha) (hlim a ha)
  refine ⟨?_, hi, ?_⟩
  · funext x
    ext B hB
    exact (C.measure_apply x B hB).trans (E.diagonalMeasure_apply x B hB).symm
  · intro f hf
    exact congrArg limitOperator (funext fun n => hi _ (boundedMeasurable_truncation hf n))

theorem pvmIntegral_bounded {Ω : Type u} {H : Type v} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : ProjectionValuedMeasure Ω H) (f : Ω → ℂ)
    (hf : ExpandedFA.SpectralMeasure.Spec.IsBoundedMeasurable f) :
    pvmIntegral E f = (E.spectralIntegral f).toPMap ⊤ := by
  obtain ⟨C, hC⟩ := hf.2
  obtain ⟨N, hN⟩ := exists_nat_ge C
  have ht (x : H) : Tendsto (fun n => E.spectralIntegral (truncation f n) x)
      atTop (nhds (E.spectralIntegral f x)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    have he : truncation f n = f := by
      funext s
      exact Set.indicator_of_mem (show s ∈ {s | ‖f s‖ ≤ (n : ℝ)} from
        (hC s).trans (hN.trans (Nat.cast_le.mpr hn))) f
    rw [he]
  apply LinearPMap.ext
  · exact eq_top_iff.mpr fun x _ => ⟨_, ht x⟩
  · intro x _ _
    exact (ht x).limUnder_eq

theorem truncationLaws : PVMSpec.truncationLaws.{u,v} := by
  intro Ω H _ _ _ _ E f hf
  obtain ⟨⟨C⟩, h⟩ := realizationLaws E
  obtain ⟨hm, _, he⟩ := h C
  obtain ⟨hd, hden, hc, ha, _⟩ := measurable_spectral_calculus C f hf
  unfold SquareIntegrable at hd
  rw [hm, he f hf] at hd
  rw [he f hf] at hden hc ha
  rw [he (star f) ((continuous_star : Continuous (star : ℂ → ℂ)).measurable.comp hf)] at ha
  exact ⟨hd, hden, hc, ha, limitOperator_tendsto _, pvmIntegral_bounded E f⟩

end FourVolumeAnalysis.AN09
