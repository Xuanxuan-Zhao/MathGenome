import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.ReverseWaves
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.WaveReduction
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.GroupIntertwining

open ExpandedFA.Unbounded Filter
open scoped InnerProductSpace Topology
namespace FourVolumeAnalysis.AN09
open WaveSpec SymmetricSpec
universe u v

theorem waveRangeAC : ReverseWavesSpec.rangeAC.{u,v} := by
  intro H _ _ _ K _ _ _ plus A h B k J W hw
  obtain ⟨hp, hg⟩ := waveIntertwining plus A h B k J W hw
  have he := (groupIntertwining B A k h _ _ (realResolution_integral B k)
    (realResolution_integral A h) W hg).1
  rintro _ ⟨x, rfl⟩
  change W x ∈ acSpaceValue A h
  rw [hp, acSpaceValue, Submodule.mem_iInf]
  intro N
  let := (acClosed B k).completeSpace_coe
  have hm : acProjectionValue B k x ∈ acSpaceValue B k :=
    (acSpaceValue B k).starProjection_apply_mem x
  rw [acSpaceValue, Submodule.mem_iInf] at hm
  have hz : realResolutionValue B k N.val (acProjectionValue B k x) = 0 := hm N
  change realResolutionValue A h N.val (W _) = 0
  rw [he _ N.property.1, hz, map_zero]

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem evolutionInner (A : Operator ℂ H H) (h : selfAdjoint A) (t : ℝ) (x y : H) :
    ⟪waveEvolutionValue A h t x, waveEvolutionValue A h t y⟫_ℂ = ⟪x,y⟫_ℂ :=
  (LinearMap.norm_map_iff_inner_map_map (waveEvolutionValue A h t)).mp
    (waveEvolution_norm A h t) x y

private theorem projectionInner (A : Operator ℂ H H) (h : selfAdjoint A) (x y : H) :
    ⟪acProjectionValue A h x,y⟫_ℂ = ⟪x,acProjectionValue A h y⟫_ℂ := by
  let := (acClosed A h).completeSpace_coe
  exact (acSpaceValue A h).inner_starProjection_left_eq_right x y

private theorem projectionFix (A : Operator ℂ H H) (h : selfAdjoint A) {x : H}
    (hx : x ∈ acSpaceValue A h) : acProjectionValue A h x = x := by
  let := (acClosed A h).completeSpace_coe
  exact Submodule.starProjection_eq_self_iff.mpr hx

theorem ordinaryWaveInitial : ReverseWavesSpec.initial.{u} := by
  intro H _ _ _ plus A h B k W hw
  have : (waveTimeValue plus).NeBot := by
    cases plus <;> simp [waveTimeValue] <;> infer_instance
  let := (acClosed B k).completeSpace_coe
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  change ⟪x, ContinuousLinearMap.adjoint W (W y)⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  apply tendsto_nhds_unique ((hw x).inner (𝕜 := ℂ) (hw y))
  apply tendsto_const_nhds.congr'
  filter_upwards with t
  simp only [ContinuousLinearMap.id_apply]
  have hy : acProjectionValue B k y ∈ acSpaceValue B k :=
    (acSpaceValue B k).starProjection_apply_mem y
  rw [evolutionInner A h t, evolutionInner B k (-t), projectionInner B k, projectionFix B k hy]

private theorem completeOfProduct (A : Operator ℂ H H) (h : selfAdjoint A)
    (W V : H →L[ℂ] H) (hr : Set.range W ⊆ (acSpaceValue A h : Set H))
    (hp : W * V = acProjectionValue A h) : WaveCompleteValue A h W := by
  refine Set.Subset.antisymm hr ?_
  intro x hx
  exact ⟨V x, (DFunLike.congr_fun hp x).trans (projectionFix A h hx)⟩

private theorem evolutionAdjoint (A : Operator ℂ H H) (h : selfAdjoint A) (t : ℝ) :
    ContinuousLinearMap.adjoint (waveEvolutionValue A h t) = waveEvolutionValue A h (-t) := by
  unfold waveEvolutionValue
  rw [← ContinuousLinearMap.star_eq_adjoint,
    ← ExpandedFA.SpectralMeasure.ProjectionValuedMeasure.spectralIntegral_star _ _ (waveSymbol_bounded t)]
  congr 1
  funext r
  simp [← Complex.exp_conj]

theorem reverseWaves : ReverseWavesSpec.reverse.{u} := by
  intro H _ _ _ plus A h B k W V hw hv
  have : (waveTimeValue plus).NeBot := by
    cases plus <;> simp [waveTimeValue] <;> infer_instance
  have rwave := waveRangeAC plus A h B k (ContinuousLinearMap.id ℂ H) W hw
  have rrev := waveRangeAC plus B k A h (ContinuousLinearMap.id ℂ H) V hv
  have had : V = ContinuousLinearMap.adjoint W := by
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_right]
    have hp : ⟪acProjectionValue B k x, V y⟫_ℂ = ⟪W x, acProjectionValue A h y⟫_ℂ := by
      apply tendsto_nhds_unique (tendsto_const_nhds.inner (𝕜 := ℂ) (hv y))
      apply ((hw x).inner (𝕜 := ℂ) tendsto_const_nhds).congr'
      filter_upwards with t
      simp only [ContinuousLinearMap.id_apply]
      rw [← ContinuousLinearMap.adjoint_inner_right (waveEvolutionValue A h t), evolutionAdjoint A h t,
        ← ContinuousLinearMap.adjoint_inner_left (waveEvolutionValue B k t), evolutionAdjoint B k t]
    rw [projectionInner B k x (V y), projectionFix B k (rrev ⟨y,rfl⟩),
      ← projectionInner A h, projectionFix A h (rwave ⟨x,rfl⟩)] at hp
    exact hp
  have hf := ordinaryWaveInitial plus B k A h V hv
  rw [had, ContinuousLinearMap.adjoint_adjoint] at hf
  refine ⟨had, hf, completeOfProduct A h W _ rwave hf, completeOfProduct B k V W rrev ?_⟩
  rw [had]
  exact ordinaryWaveInitial plus A h B k W hw

end FourVolumeAnalysis.AN09
