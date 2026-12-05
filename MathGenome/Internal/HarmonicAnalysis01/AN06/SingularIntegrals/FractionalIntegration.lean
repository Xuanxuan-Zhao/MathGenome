import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.SingularIntegrals.FractionalIntegration
import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.Euclidean
import MathGenome.Internal.HarmonicAnalysis01.AN06.Interpolation.Rearrangement
import MathGenome.Internal.FourierSobolev.P102.U2.RieszPotentials
import MathGenome.Internal.RealAnalysis.D11.Ch03.EuclideanRegularity
import Mathlib.MeasureTheory.Function.LpSeminorm.Trim
import Mathlib.MeasureTheory.Integral.Prod

/-! Fractional integration on native Euclidean volume, transported from the
Riesz potential estimates for the completed Lebesgue measure. -/

open MeasureTheory
open scoped ENNReal NNReal

namespace AN06.SingularIntegrals.FractionalIntegration

open AN06.Fourier (Euclidean)
open AN06.Interpolation (weakSize)

noncomputable section

abbrev kernel := @Specs.AN06.SingularIntegrals.FractionalIntegration.kernelValue
abbrev potential := @Specs.AN06.SingularIntegrals.FractionalIntegration.potentialValue

variable {d : ℕ} {𝕜 : Type} [RCLike 𝕜]

private theorem integrand_congr_ae {f g : Euclidean d → 𝕜} (hfg : f =ᵐ[volume] g)
    (β : ℝ) (x : Euclidean d) :
    (fun y => kernel β (x - y) • f y) =ᵐ[volume] fun y => kernel β (x - y) • g y :=
  hfg.mono fun y hy => congrArg (fun v => kernel β (x - y) • v) hy

theorem representative_independence (β : ℝ) (f g : Euclidean d → 𝕜)
    (hfg : f =ᵐ[volume] g) : potential β f = potential β g :=
  funext fun x => integral_congr_ae (integrand_congr_ae hfg β x)

private theorem measurable_kernel (β : ℝ) : Measurable (kernel (d := d) β) :=
  measurable_norm.pow_const _

private theorem integrand_aestronglyMeasurable (β : ℝ) {f : Euclidean d → 𝕜}
    (hf : AEStronglyMeasurable f volume) (x : Euclidean d) :
    AEStronglyMeasurable (fun y => kernel β (x - y) • f y) volume :=
  ((measurable_kernel β).comp (measurable_const.sub measurable_id)).aestronglyMeasurable.smul hf

private theorem measurable_potential [MeasurableSpace 𝕜] [BorelSpace 𝕜] (β : ℝ) {f : Euclidean d → 𝕜}
    (hf : AEStronglyMeasurable f volume) : Measurable (potential β f) := by
  rw [representative_independence β f (hf.mk f) hf.ae_eq_mk]
  have hg := hf.stronglyMeasurable_mk.measurable
  have h : Measurable (fun z : Euclidean d × Euclidean d =>
      kernel β (z.1 - z.2) • hf.mk f z.2) :=
    ((measurable_kernel β).comp (measurable_fst.sub measurable_snd)).smul
      (hg.comp measurable_snd)
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

section Completion

open D11.Ch03.LebesgueMeasures

variable [NeZero d]

private abbrev completedSpace (d : ℕ) [NeZero d] :=
  Specs.D11.Ch03.LebesgueMeasures.lebesgueSpace_value d

private theorem native_le_completed (d : ℕ) [NeZero d] :
    (inferInstance : MeasurableSpace (Euclidean d)) ≤ completedSpace d :=
  native_borel_le d

private abbrev completedVolume (d : ℕ) [NeZero d] :=
  P102.U2.RieszPotentialsSpec.μ d

private theorem completedVolume_trim :
    (completedVolume d).trim (native_le_completed d) = volume :=
  borel_restriction d (native_le_completed d)

-- The outer evaluations agree on every set, including the failure set
-- of an arbitrary almost-everywhere predicate.
private theorem ae_completedVolume_iff {P : Euclidean d → Prop} :
    (∀ᵐ x ∂completedVolume d, P x) ↔ ∀ᵐ x ∂volume, P x := by
  simp only [ae_iff]
  rw [show completedVolume d {x | ¬P x} = volume {x | ¬P x} from
    D11.Ch03.EuclideanRegularity.lebesgue_eq_volume d _]

private theorem eLpNorm_completedVolume (p : ℝ≥0∞) {f : Euclidean d → 𝕜}
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm f p (completedVolume d) = eLpNorm f p volume := by
  have ht : AEStronglyMeasurable f ((completedVolume d).trim (native_le_completed d)) := by
    rwa [completedVolume_trim]
  simpa only [completedVolume_trim] using (eLpNorm_trim_ae (native_le_completed d) ht (p := p)).symm

private theorem memLp_completedVolume {p : ℝ≥0∞} {f : Euclidean d → 𝕜}
    (hf : MemLp f p volume) : MemLp f p (completedVolume d) := by
  apply memLp_of_memLp_trim (native_le_completed d)
  rwa [completedVolume_trim]

private theorem integrable_completedVolume_iff {f : Euclidean d → 𝕜}
    (hf : AEStronglyMeasurable f volume) :
    Integrable f (completedVolume d) ↔ Integrable f volume := by
  constructor
  · intro h
    have hm := memLp_one_iff_integrable.mpr h
    exact memLp_one_iff_integrable.mp
      ((eLpNorm_completedVolume 1 hf).symm.trans_lt hm.eLpNorm_lt_top)
  · intro h
    exact memLp_one_iff_integrable.mp (memLp_completedVolume (memLp_one_iff_integrable.mpr h))

private theorem ae_integrable_native (β : ℝ) {f : Euclidean d → 𝕜}
    (hf : AEStronglyMeasurable f volume)
    (h : ∀ᵐ x ∂completedVolume d,
      Integrable (fun y => P102.U2.RieszPotentialsSpec.kernelValue β (x - y) • f y)
        (completedVolume d)) :
    ∀ᵐ x ∂volume, Integrable (fun y => kernel β (x - y) • f y) volume := by
  apply (ae_completedVolume_iff.mp h).mono
  intro x hx
  exact (integrable_completedVolume_iff (integrand_aestronglyMeasurable β hf x)).mp hx

private theorem potential_completedVolume (β : ℝ) {f : Euclidean d → 𝕜}
    (hf : AEStronglyMeasurable f volume) :
    P102.U2.RieszPotentialsSpec.potentialValue β f = potential β f := by
  funext x
  have ht : AEStronglyMeasurable (fun y => kernel β (x - y) • f y)
      ((completedVolume d).trim (native_le_completed d)) := by
    rw [completedVolume_trim]
    exact integrand_aestronglyMeasurable β hf x
  have hi := integral_trim_ae (native_le_completed d) ht
  rw [completedVolume_trim] at hi
  exact hi

private theorem weakSize_completedVolume (q : ℝ) (g : Euclidean d → 𝕜) :
    @weakSize (Euclidean d) 𝕜 (completedSpace d) _ (completedVolume d) q g =
      weakSize volume q g := by
  have hD : @P102.U2.distribution (Euclidean d) 𝕜 (completedSpace d) _
      (completedVolume d) g = P102.U2.distribution volume g :=
    funext fun t => D11.Ch03.EuclideanRegularity.lebesgue_eq_volume d {x | t < ‖g x‖}
  change @P102.U2.weakSize (Euclidean d) 𝕜 (completedSpace d) _ (completedVolume d) q g =
    P102.U2.weakSize volume q g
  unfold P102.U2.weakSize
  rw [hD]

end Completion

open Specs.AN06.SingularIntegrals.FractionalIntegration
  (StrongBound EndpointAbsoluteExistence WeakEndpoint)

theorem strong_bound : StrongBound := by
  intro d _ β hβ hβd p q hp hpd hrel
  obtain ⟨C, hC⟩ := P102.U2.RieszPotentials.strong_bound d β hβ hβd p q hp hpd hrel
  refine ⟨C, ?_⟩
  intro 𝕜 _ _ _ f hf
  obtain ⟨ha, hq, hb⟩ := hC f (memLp_completedVolume hf)
  have heq := potential_completedVolume β hf.aestronglyMeasurable
  have hm : AEStronglyMeasurable (potential β f) volume :=
    (measurable_potential β hf.aestronglyMeasurable).aestronglyMeasurable
  rw [heq, eLpNorm_completedVolume _ hm,
    eLpNorm_completedVolume _ hf.aestronglyMeasurable] at hb
  refine ⟨ae_integrable_native β hf.aestronglyMeasurable ha, ?_, hb⟩
  rw [heq] at hq
  exact (eLpNorm_completedVolume _ hm).symm.trans_lt hq.eLpNorm_lt_top

theorem endpoint_absoluteExistence : EndpointAbsoluteExistence := by
  intro d _ 𝕜 _ _ _ β hβ hβd f hf
  have h := (integrable_completedVolume_iff hf.aestronglyMeasurable).mpr hf
  exact ae_integrable_native β hf.aestronglyMeasurable
    (P102.U2.RieszPotentials.endpoint_absoluteExistence β hβ hβd f h)

theorem weak_endpoint : WeakEndpoint := by
  intro d _ β hβ hβd
  obtain ⟨C, hC⟩ := P102.U2.RieszPotentials.weak_endpoint d β hβ hβd
  refine ⟨C, ?_⟩
  intro 𝕜 _ _ _ f hf
  have h := (integrable_completedVolume_iff hf.aestronglyMeasurable).mpr hf
  obtain ⟨ha, _, hb⟩ := hC f h
  change @weakSize (Euclidean d) 𝕜 (completedSpace d) _ (completedVolume d)
    ((d : ℝ) / ((d : ℝ) - β))
    (P102.U2.RieszPotentialsSpec.potentialValue β f) ≤ _ at hb
  rw [potential_completedVolume β hf.aestronglyMeasurable,
    weakSize_completedVolume, eLpNorm_completedVolume _ hf.aestronglyMeasurable] at hb
  exact ⟨ae_integrable_native β hf.aestronglyMeasurable ha,
    measurable_potential β hf.aestronglyMeasurable, hb⟩

end

end AN06.SingularIntegrals.FractionalIntegration
