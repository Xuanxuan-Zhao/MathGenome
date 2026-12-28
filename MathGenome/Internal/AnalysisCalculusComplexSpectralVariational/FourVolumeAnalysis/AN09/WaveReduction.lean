import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.WaveReduction
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.WaveDefs
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C06_09

noncomputable section
open ExpandedFA.Unbounded ExpandedFA.SpectralMeasure Filter
open ExpandedFA.SpectralMeasure.BorelNormSpectrum
open scoped Topology InnerProductSpace
namespace FourVolumeAnalysis.AN09
open WaveSpec SymmetricSpec
universe u v
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (A : Operator ℂ H H) (h : selfAdjoint A)

private theorem acInvariant {f : ℝ → ℂ}
    (hf : ExpandedFA.SpectralMeasure.Spec.IsBoundedMeasurable f)
    {x : H} (hx : x ∈ acSpaceValue A h) :
    (realResolutionValue A h).spectralIntegral f x ∈ acSpaceValue A h := by
  unfold acSpaceValue at *
  rw [Submodule.mem_iInf] at hx ⊢
  intro N
  let E := realResolutionValue A h
  have hn : E N.val x = 0 := hx N
  have hc : E N.val * E.spectralIntegral f = E.spectralIntegral f * E N.val := by
    have hb := bounded_indicator N.val N.property.1 (bounded_const 1)
    rw [← integral_indicator_one E N.val N.property.1, ← E.spectralIntegral_mul _ _ hb hf,
      ← E.spectralIntegral_mul _ _ hf hb, mul_comm]
  change (E N.val * E.spectralIntegral f) x = 0
  rw [hc, mul_apply_eq_comp, hn, map_zero]

theorem acProjection_integral {f : ℝ → ℂ}
    (hf : ExpandedFA.SpectralMeasure.Spec.IsBoundedMeasurable f) (x : H) :
    acProjectionValue A h ((realResolutionValue A h).spectralIntegral f x) =
      (realResolutionValue A h).spectralIntegral f (acProjectionValue A h x) := by
  let := (acClosed A h).completeSpace_coe
  let M := acSpaceValue A h
  apply M.eq_starProjection_of_mem_of_inner_eq_zero
  · exact acInvariant A h hf (M.starProjection_apply_mem x)
  intro w hw
  rw [← map_sub, ← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.star_eq_adjoint, ← ProjectionValuedMeasure.spectralIntegral_star _ _ hf]
  exact M.starProjection_inner_eq_zero x _ (acInvariant A h hf.star hw)

theorem acReduction : WaveReductionSpec.reduction.{u} := by
  intro H _ _ _ A h
  refine ⟨?_, fun s => acProjection_integral A h (waveSymbol_bounded s)⟩
  intro B hB x
  rw [← integral_indicator_one _ B hB]
  exact acProjection_integral A h (bounded_indicator B hB (bounded_const 1)) x

theorem waveEvolution_add (s t : ℝ) (x : H) :
    waveEvolutionValue A h s (waveEvolutionValue A h t x) =
    waveEvolutionValue A h (s + t) x := by
  unfold waveEvolutionValue
  rw [← mul_apply_eq_comp, ← ProjectionValuedMeasure.spectralIntegral_mul _ _ _
    (waveSymbol_bounded s) (waveSymbol_bounded t)]
  congr 2
  funext r
  simp [Complex.exp_add, mul_add, add_mul]

theorem waveEvolution_norm (s : ℝ) (x : H) :
    ‖waveEvolutionValue A h s x‖ = ‖x‖ := by
  have he := (((boundedCalculus.2 (realResolutionValue A h)).2.2.2.2 _
    (waveSymbol_bounded s)).2.2.1 x)
  simp [Complex.norm_exp, MeasureTheory.measureReal_def] at he
  unfold waveEvolutionValue
  nlinarith [norm_nonneg x, norm_nonneg (waveEvolutionValue A h s x)]

variable {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

private theorem extendLimit (l : Filter ℝ) [l.NeBot] (F : ℝ → K →L[ℂ] H)
    (C : ℝ) (hc : 0 ≤ C) (hb : ∀ t x, ‖F t x‖ ≤ C * ‖x‖)
    (D : Set K) (hd : ∀ x ∈ D, ∃ y, Tendsto (fun t => F t x) l (𝓝 y))
    (x : K) (hx : x ∈ closure D) :
    ∃ y, Tendsto (fun t => F t x) l (𝓝 y) := by
  apply cauchy_iff_exists_le_nhds.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
  intro ε hε
  obtain ⟨z, hz, hxz⟩ := Metric.mem_closure_iff.mp hx (ε / 4 / (C + 1)) (by positivity)
  obtain ⟨y, hy⟩ := hd z hz
  refine ⟨Metric.ball y (ε / 2), ?_, fun a ha b hb' => ?_⟩
  · change ∀ᶠ t in l, dist (F t x) y < ε / 2
    filter_upwards [Metric.tendsto_nhds.mp hy (ε / 4) (by positivity)] with t ht
    have hdist : dist (F t x) (F t z) ≤ C * dist x z := by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact hb t _
    have he := (lt_div_iff₀ (by positivity : 0 < C + 1)).mp hxz
    linarith [dist_triangle (F t x) (F t z) y, dist_nonneg (x := x) (y := z)]
  · rw [Metric.mem_ball] at ha hb'
    linarith [dist_triangle_right a b y]

private theorem timeNeBot (plus : Bool) : (waveTimeValue plus).NeBot := by
  cases plus <;> simp [waveTimeValue] <;> infer_instance

theorem waveExists_of_dense : WaveReductionSpec.denseLimit.{u,v} := by
  intro H _ _ _ K _ _ _ plus A h A₀ h₀ J D hd ht
  have := timeNeBot plus
  let P := acProjectionValue A₀ h₀
  let F := fun t : ℝ => (waveEvolutionValue A h t).comp
    (J.comp (waveEvolutionValue A₀ h₀ (-t)))
  have hb : ∀ t x, ‖F t x‖ ≤ ‖J‖ * ‖x‖ := by
    intro t x
    have hj := J.le_opNorm (waveEvolutionValue A₀ h₀ (-t) x)
    rw [waveEvolution_norm A₀ h₀] at hj
    exact (waveEvolution_norm A h t _).le.trans hj
  have he : ∀ x, ∃ y, Tendsto (fun t => F t (P x)) (waveTimeValue plus) (𝓝 y) := by
    let := (acClosed A₀ h₀).completeSpace_coe
    exact fun x => extendLimit _ F _ (norm_nonneg J) hb D ht _ (hd
      ((acSpaceValue A₀ h₀).starProjection_apply_mem x))
  choose W hw using he
  let L : K →ₗ[ℂ] H := {
    toFun := W
    map_add' := by
      intro x y
      apply tendsto_nhds_unique (hw (x + y))
      simpa only [map_add] using (hw x).add (hw y)
    map_smul' := by
      intro c x
      apply tendsto_nhds_unique (hw (c • x))
      simpa only [map_smul, RingHom.id_apply] using (hw x).const_smul c }
  refine ⟨L.mkContinuous (‖J‖ * ‖P‖) ?_, hw⟩
  intro x
  apply le_of_tendsto (hw x).norm
  filter_upwards with t
  rw [mul_assoc]
  exact (hb t _).trans (mul_le_mul_of_nonneg_left (P.le_opNorm x) (norm_nonneg _))

theorem waveIntertwining : WaveReductionSpec.intertwining.{u,v} := by
  intro H _ _ _ K _ _ _ plus A h A₀ h₀ J W hw
  have := timeNeBot plus
  constructor
  · intro x
    let := (acClosed A₀ h₀).completeSpace_coe
    have hp : acProjectionValue A₀ h₀ (acProjectionValue A₀ h₀ x) =
        acProjectionValue A₀ h₀ x :=
      Submodule.starProjection_eq_self_iff.mpr
        ((acSpaceValue A₀ h₀).starProjection_apply_mem x)
    apply tendsto_nhds_unique (hw x)
    simpa only [hp] using hw (acProjectionValue A₀ h₀ x)
  intro s x
  have hs : Tendsto (fun t => t + s) (waveTimeValue plus) (waveTimeValue plus) := by
    cases plus
    · exact tendsto_atBot_add_const_right _ _ tendsto_id
    · exact tendsto_atTop_add_const_right _ _ tendsto_id
  apply tendsto_nhds_unique (((waveEvolutionValue A h s).continuous.tendsto (W x)).comp (hw x))
  apply ((hw (waveEvolutionValue A₀ h₀ s x)).comp hs).congr'
  filter_upwards with t
  simp only [Function.comp_apply]
  rw [(acReduction A₀ h₀).2 s x, waveEvolution_add A₀ h₀,
    show -(t + s) + s = -t by abel, waveEvolution_add A h, add_comm s t]

end FourVolumeAnalysis.AN09
