import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.WeightedSampling
import MathGenome.Internal.ShiftLimits.ShiftLimits.Coding.Sampling
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped ENNReal MeasureTheory

namespace ComplexShiftLimits.Companion.WeightedSampling

open OrdinaryV89
open CodingModelSpec CodingCodeSpec CodingDescentSpec CodingSampleSpec
open WeightedSamplingSpec (RowWeightHypotheses phasesStatement pairedSamplingStatement)

noncomputable section
universe u

theorem phases : phasesStatement.{u} := ShiftLimits.Coding.Sampling.phases

open private real_version measurePreserving_uncomplete
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingSample

private theorem weight_version {Ω : Type*} [MeasurableSpace Ω]
    {P : PrefixModel Ω} {N : ℕ+} (D : Block P N) (p s : ℕ+)
    (F : Finset Nat.Primes) (d : ℝ)
    (w : Fin N.val → Ω → (F → Bool) → ℝ)
    (hw : RowWeightHypotheses D p s F d w) :
    ∃ g : Fin N.val → Ω → (F → Bool) → ℝ,
      ShiftLimits.Coding.SamplingSpec.RowWeightHypotheses D p s F d g ∧
      ∀ᵐ x ∂P.M (scaleCutoff p D.T), ∀ i b, w i x b = g i x b := by
  classical
  choose v hv hEq using fun i b => real_version (P.M (scaleCutoff p D.T))
    (background P N s) (fun x => w i x b) (hw.1 i b)
  have hAll : ∀ᵐ x ∂P.M (scaleCutoff p D.T), ∀ i b, w i x b = v i b x :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr (hEq i)
  have hAllCompleted : ∀ᵐ x ∂sampleMeasure D p, ∀ i b, w i x b = v i b x := by
    exact (measurePreserving_uncomplete (P.M (scaleCutoff p D.T))).quasiMeasurePreserving.ae hAll
  refine ⟨fun i x b => v i b x, ⟨hv, ?_⟩, hAll⟩
  filter_upwards [hw.2, hAllCompleted] with x hx heq i hi
  have hfun : (fun b => v i b x) = w i x := funext fun b => (heq i b).symm
  change (∀ b, 0 ≤ (fun b => v i b x) b) ∧
    (∫ b, (fun b => v i b x) b ∂hitLaw F) = 1 ∧
    (∫ b, ((fun b => v i b x) b)^2 ∂hitLaw F) ≤ d
  rw [hfun]
  exact hx i hi

private theorem entropy_congr {X : Type*} [mX : MeasurableSpace X] {k : ℕ}
    (ν : Measure X) (G : MeasurableSpace X) {C C₀ : X → Fin k}
    (hC : C =ᵐ[ν] C₀) :
    @ApEntropyDefsSpec.conditionalEntropyReal _ X mX ν G C =
      @ApEntropyDefsSpec.conditionalEntropyReal _ X mX ν G C₀ := by
  classical
  have hLaw (a : Fin k) :
      (fun x => @ApEntropyDefsSpec.conditionalLaw _ X mX ν G C x a) =ᵐ[ν]
        (fun x => @ApEntropyDefsSpec.conditionalLaw _ X mX ν G C₀ x a) := by
    have hAtom : (C ⁻¹' {a}).indicator (fun _ => (1 : ℝ≥0∞)) =ᵐ[ν]
        (C₀ ⁻¹' {a}).indicator (fun _ => (1 : ℝ≥0∞)) := by
      filter_upwards [hC] with x hx
      simp [Set.indicator_apply, hx]
    filter_upwards [condLExp_congr_ae (mΩ₀ := mX) (mΩ := G) hAtom] with x hx
    exact congrArg ENNReal.toReal hx
  unfold ApEntropyDefsSpec.conditionalEntropyReal ApEntropyDefsSpec.conditionalEntropy
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_all_iff.mpr hLaw] with x hx
  exact congrArg ApEntropyDefsSpec.entropy (funext hx)

theorem sampling : WeightedSamplingSpec.samplingStatement := by
  classical
  intro Ω X mΩ mX P N D p s c F hF hps hsc hpr ν hν y hy d w hw k C hC f hf hfBound K' hK'
  obtain ⟨g, hg, hEq⟩ := weight_version D p s F d w hw
  have hy₀ := (measurePreserving_uncomplete (P.M (scaleCutoff p D.T))).comp hy
  have hEq' : ∀ᵐ x ∂ν, ∀ i b, w i (y x) b = g i (y x) b :=
    hy₀.quasiMeasurePreserving.ae hEq
  have hCodeBound : ∀ᵐ x ∂ν, ∀ i, offset P s i (y x) < N.val * p.val →
      |f i (hC.mk C x) (y x)| ≤ 2 := by
    filter_upwards [hfBound, hC.ae_eq_mk] with x hx he
    simpa only [← he] using hx
  have hEntropy := entropy_congr ν ((background P N s).comap y) hC.ae_eq_mk
  refine le_trans (le_of_eq ?_) (ShiftLimits.Coding.Sampling.sampling D p s c F hF hps hsc hpr
    ν y hy d g hg (hC.mk C) hC.measurable_mk f hf hCodeBound K' (hEntropy ▸ hK'))
  apply integral_congr_ae
  filter_upwards [hEq', hC.ae_eq_mk] with x hx he
  simp only [hx, he]

theorem pairedSampling : pairedSamplingStatement := by
  classical
  intro Ω X mΩ mX P N D O p s c F hF hps hsc hpr ν hν y₁ y₂ hy₁ hy₂ hShare d w hw
  obtain ⟨g, hg, hEq⟩ := weight_version D p s F d w hw
  have hy₀ := (measurePreserving_uncomplete (P.M (scaleCutoff p D.T))).comp hy₁
  have hEq' : ∀ᵐ x ∂ν, ∀ i b, w i (y₁ x) b = g i (y₁ x) b :=
    hy₀.quasiMeasurePreserving.ae hEq
  refine le_trans (le_of_eq ?_) (ShiftLimits.Coding.Sampling.pairedSampling D O p s c F hF hps hsc hpr
    ν y₁ y₂ hy₁ hy₂ hShare d g hg)
  apply integral_congr_ae
  filter_upwards [hEq'] with x hx
  simp only [hx]

end
end ComplexShiftLimits.Companion.WeightedSampling
