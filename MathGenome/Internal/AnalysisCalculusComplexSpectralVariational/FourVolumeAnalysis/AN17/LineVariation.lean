import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.LineVariation
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.Fields
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.D02_07
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope

open MeasureTheory Filter Set
open scoped Topology
namespace FourVolumeAnalysis.AN17

private theorem integrateLine {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℝ → Ω → ℝ} {g M : Ω → ℝ} {r : ℝ}
    (hf : ∀ t, AEMeasurable (f t) μ) (h0 : Integrable (f 0) μ)
    (hM : Integrable M μ) (hr : 0 < r)
    (hd : ∀ᵐ x ∂μ, HasDerivAt (fun t => f t x) (g x) 0 ∧
      Differentiable ℝ (fun t => f t x))
    (hb : ∀ᵐ x ∂μ, ∀ t ∈ Ioo (-r) r, |deriv (fun s => f s x) t| ≤ M x) :
    (∀ t ∈ Ioo (-r) r, Integrable (f t) μ) ∧ Integrable g μ ∧
      HasDerivAt (fun t => ∫ x, f t x ∂μ) (∫ x, g x ∂μ) 0 := by
  have hz : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr, hr⟩
  have hg : AEMeasurable g μ := by
    apply aemeasurable_of_tendsto_metrizable_ae
      (f := fun t x => slope (fun s => f s x) 0 t) (𝓝[≠] (0 : ℝ))
    · intro t
      simp only [slope_def_field]
      exact ((hf t).sub (hf 0)).div_const _
    · exact hd.mono fun _ hx => hasDerivAt_iff_tendsto_slope.mp hx.1
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1
  have hm := L.continuous.comp_aestronglyMeasurable hg.aestronglyMeasurable
  have hinc : ∀ᵐ x ∂μ, 0 ≤ M x ∧ HasFDerivAt (fun t => f t x) ((L ∘ g) x) 0 ∧
      ∀ t ∈ Ioo (-r) r, ‖f t x - f 0 x‖ ≤ M x * ‖t - 0‖ := by
    filter_upwards [hd, hb] with x hx bx
    refine ⟨(abs_nonneg _).trans (bx 0 hz), hx.1.hasFDerivAt, fun t ht => ?_⟩
    exact (convex_Ioo (-r) r).norm_image_sub_le_of_norm_deriv_le
      (fun s _ => hx.2 s) (fun s hs => by rw [Real.norm_eq_abs]; exact bx s hs) hz ht
  obtain ⟨hi, hL, H⟩ := AN02.dominatedFDerivAt_integral μ _ 0 f (L ∘ g) M
    isOpen_Ioo hz hm (fun t _ => (hf t).aestronglyMeasurable) h0 hM hinc
  have ig : Integrable g μ := by
    apply hM.mono' hg.aestronglyMeasurable
    filter_upwards [hd, hb] with x hx bx
    rw [Real.norm_eq_abs, ← hx.1.deriv]
    exact bx 0 hz
  refine ⟨hi, ig, ?_⟩
  rw [hasDerivAt_iff_hasFDerivAt]
  simpa only [Function.comp_def, ContinuousLinearMap.integral_comp_comm _ ig] using! H

private theorem affinePathDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) (t : ℝ) : HasDerivAt (fun s : ℝ => a + s • b) b t := by
  simpa only [one_smul] using ((hasDerivAt_id' t).smul_const b).const_add a

theorem lineVariation :
  ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m d : ℕ}
    {F : Integrand Ω m d} {u φ : Ω → State m} {A B : Ω → Gradient m d}
    {M : Ω → ℝ} {r : ℝ},
    (∀ s C, AEMeasurable (fun x => F x s C) μ) →
    (∀ᵐ x ∂μ, ContDiff ℝ 1 (fun z : State m × Gradient m d => F x z.1 z.2)) →
    AEMeasurable u μ → AEMeasurable φ μ → AEMeasurable A μ → AEMeasurable B μ →
    Integrable (fun x => F x (u x) (A x)) μ → Integrable M μ → 0 < r →
    let f := fun (t : ℝ) x => F x (u x + t • φ x) (A x + t • B x)
    let D := fun x => fderiv ℝ (fun z : State m × Gradient m d => F x z.1 z.2) (u x, A x)
    let g := fun x => D x (φ x, 0) + D x (0, B x)
    (∀ᵐ x ∂μ, ∀ t ∈ Ioo (-r) r, |deriv (fun s => f s x) t| ≤ M x) →
    (∀ t ∈ Ioo (-r) r, Integrable (f t) μ) ∧ Integrable g μ ∧
      HasDerivAt (fun t => ∫ x, f t x ∂μ) (∫ x, g x ∂μ) 0 := by
  intro Ω _ μ m d F u φ A B M r hF hc hu hφ hA hB hi hM hr f D g hb
  have hcar : IsCaratheodory μ F := ⟨hF, hc.mono fun _ hx => hx.continuous⟩
  have hf : ∀ t, AEMeasurable (f t) μ := fun t =>
    substitution hcar (hu.add (hφ.const_smul t)) (hA.add (hB.const_smul t))
  refine integrateLine hf (by simpa [f] using hi) hM hr ?_ hb
  filter_upwards [hc] with x hx
  let z := fun t : ℝ => (u x + t • φ x, A x + t • B x)
  let H := fun p : State m × Gradient m d => F x p.1 p.2
  have hz (t : ℝ) : HasDerivAt z (φ x, B x) t :=
    (affinePathDeriv (u x) (φ x) t).prodMk (affinePathDeriv (A x) (B x) t)
  have h (t : ℝ) : HasDerivAt (fun s => f s x)
      (fderiv ℝ H (z t) (φ x, B x)) t :=
    ((hx.differentiable one_ne_zero) (z t)).hasFDerivAt.comp_hasDerivAt t (hz t)
  refine ⟨?_, fun t => (h t).differentiableAt⟩
  have he : g x = fderiv ℝ H (z 0) (φ x, B x) := by
    dsimp only [g]
    rw [← map_add]
    simp [D, H, z]
  rw [he]
  exact h 0

end FourVolumeAnalysis.AN17
