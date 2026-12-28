import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.PvmLocal
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.PvmTruncations

noncomputable section
open ExpandedFA.SpectralMeasure ExpandedFA.Unbounded.MeasurableSpectralCalculus
open ExpandedFA.SpectralMeasure.BorelNormSpectrum
open MeasureTheory Filter
namespace FourVolumeAnalysis.AN09
universe u v

theorem projectionMeasure : PVMSpec.projectionMeasure.{u,v} := by
  intro Ω H _ _ _ _ E x B hB
  ext A hA
  rw [Measure.restrict_apply hA, E.diagonalMeasure_apply _ _ hA,
    E.diagonalMeasure_apply _ _ (hA.inter hB), ← E.inter A B hA hB]
  rfl

variable {Ω : Type u} {H : Type v} [MeasurableSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem pvmIntegral_norm_sq (E : ProjectionValuedMeasure Ω H)
    {f : Ω → ℂ} (hf : Measurable f) (x : (pvmIntegral E f).domain) :
    ENNReal.ofReal (‖pvmIntegral E f x‖ ^ 2) =
      ∫⁻ s, ENNReal.ofReal (‖f s‖ ^ 2) ∂E.diagonalMeasure x := by
  obtain ⟨⟨C⟩, hC⟩ := realizationLaws E
  obtain ⟨hm, hi, _⟩ := hC C
  have he (n : ℕ) :
      ENNReal.ofReal (‖E.spectralIntegral (truncation f n) x‖ ^ 2) =
      ∫⁻ s, ENNReal.ofReal (‖truncation f n s‖ ^ 2) ∂E.diagonalMeasure x := by
    have h := C.lintegral_norm_sq _ (boundedMeasurable_truncation hf n) x
    rw [hm, hi _ (boundedMeasurable_truncation hf n)] at h
    exact h.symm
  have ht := (truncationLaws E f hf).2.2.2.2.1 x
  refine tendsto_nhds_unique ((ENNReal.continuous_ofReal.tendsto _).comp
    (ht.norm.pow 2)) ?_
  simp only [Function.comp_def, he]
  apply lintegral_tendsto_of_tendsto_of_monotone
  · exact fun n => (ENNReal.measurable_ofReal.comp
      ((measurable_truncation hf n).norm.pow_const 2)).aemeasurable
  · exact Eventually.of_forall fun s _ _ h => ENNReal.ofReal_le_ofReal
      (truncation_norm_sq_mono f s h)
  · exact Eventually.of_forall fun s =>
      (ENNReal.continuous_ofReal.tendsto _).comp ((truncation_tendsto f s).norm.pow 2)

theorem localLaws : PVMSpec.localLaws.{u,v} := by
  intro Ω H _ _ _ _ E f hf x
  refine ⟨pvmIntegral_norm_sq E hf x, ?_⟩
  intro B hB
  have hcomm (n : ℕ) : E B * E.spectralIntegral (truncation f n) =
      E.spectralIntegral (truncation f n) * E B := by
    have hb := bounded_indicator B hB (bounded_const 1)
    have hn := boundedMeasurable_truncation hf n
    rw [← integral_indicator_one E B hB, ← E.spectralIntegral_mul _ _ hb hn,
      ← E.spectralIntegral_mul _ _ hn hb, mul_comm]
  have ht : Tendsto (fun n => E.spectralIntegral (truncation f n) (E B x))
      atTop (nhds (E B (pvmIntegral E f x))) := by
    apply (((E B).continuous.tendsto _).comp
      ((truncationLaws E f hf).2.2.2.2.1 x)).congr
    intro n
    exact congrArg (fun T : H →L[ℂ] H => T x) (hcomm n)
  have hx : E B x ∈ (pvmIntegral E f).domain := ⟨_, ht⟩
  have he : E B (pvmIntegral E f x) = pvmIntegral E f ⟨E B x, hx⟩ :=
    ht.limUnder_eq.symm
  refine ⟨⟨hx, he⟩, ?_⟩
  rw [E.diagonalMeasure_apply _ _ hB, he, pvmIntegral_norm_sq E hf]
  exact congrArg (fun μ : Measure Ω => ∫⁻ s, ENNReal.ofReal (‖f s‖ ^ 2) ∂μ)
    (projectionMeasure E x B hB)

end FourVolumeAnalysis.AN09
