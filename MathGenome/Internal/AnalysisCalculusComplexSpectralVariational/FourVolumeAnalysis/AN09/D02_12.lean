import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D02_12
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.D02_05
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.D02_09
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.D04_01

import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.ResolventWaves
open ExpandedFA.Unbounded ExpandedFA.SpectralMeasure Filter
open ExpandedFA.SpectralMeasure.BorelNormSpectrum
open ExpandedFA.CompactSpectral.SingularApproximation
open scoped Topology InnerProductSpace
namespace FourVolumeAnalysis.AN09
open SymmetricSpec WaveSpec ResolventWaveSpec
universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem traceNeg (C : H →L[ℂ] H) (hc : Specs.MemSchattenValue 1 C) :
    Specs.MemSchattenValue 1 (-C) := by
  have bound (D : H →L[ℂ] H) (hd : IsCompactOperator D) (n : ℕ) :
      Specs.singularSeqValue (-D) n ≤ Specs.singularSeqValue D n := by
    rw [singularSeq_best D hd, singularSeq_best (-D) hd.neg]
    apply le_approximationNumber ℂ H H D (n+1) (Nat.succ_pos n)
    intro F hr
    have hr' : (-F).toLinearMap.rank < ((n+1 : ℕ) : Cardinal) :=
      rank_comp_lt F (-(ContinuousLinearMap.id ℂ H)) (ContinuousLinearMap.id ℂ H) hr
    simpa only [neg_sub_neg, norm_sub_rev F D] using
      approximationNumber_le_error ℂ H H (-D) (-F) _ hr'
  refine ⟨hc.1, hc.2.1.neg, hc.2.2.congr ?_⟩
  intro n
  have he : Specs.singularSeqValue C n = Specs.singularSeqValue (-C) n :=
    le_antisymm (by simpa only [neg_neg] using bound (-C) hc.2.1.neg n) (bound C hc.2.1 n)
  exact congrArg (fun r : ℝ => r ^ (1 : ℝ)) he

private theorem compactDecay (plus : Bool) (B : Operator ℂ H H) (k : selfAdjoint B)
    (C : H →L[ℂ] H) (hc : IsCompactOperator C) (x : H) (hx : x ∈ acSpaceValue B k) :
    Tendsto (fun t => C (waveEvolutionValue B k (-t) x)) (waveTimeValue plus) (𝓝 0) := by
  obtain ⟨K, hK, hsub⟩ := hc.image_closedBall_subset_compact ‖x‖
  apply hK.tendsto_nhds_of_unique_mapClusterPt
  · exact Eventually.of_forall fun t => hsub ⟨waveEvolutionValue B k (-t) x, by
      simp [Metric.mem_closedBall, waveEvolution_norm], rfl⟩
  intro y _ hy
  let L := innerSL ℂ y
  let f := fun t : ℝ => C (waveEvolutionValue B k (-t) x)
  have hw : Tendsto (L ∘ f) (waveTimeValue plus) (𝓝 0) := by
    have h := waveEvolution_weak_decay B k x hx (L.comp C)
    cases plus
    · exact h.2
    · exact h.1
  let l := 𝓝 y ⊓ map f (waveTimeValue plus)
  have : l.NeBot := hy
  have h₁ : Tendsto L l (𝓝 (L y)) := (L.continuous.tendsto y).mono_left inf_le_left
  have h₂ : Tendsto L l (𝓝 0) :=
    (show Tendsto L (map f (waveTimeValue plus)) (𝓝 0) by
      rw [tendsto_map'_iff]
      exact hw).mono_left inf_le_right
  exact (inner_self_eq_zero (𝕜 := ℂ)).mp (tendsto_nhds_unique h₁ h₂)

private theorem ordinaryFromResolvents (hm : multiplier.{u}) (hw : waves.{u})
    (B A : Operator ℂ H H) (k : selfAdjoint B) (h : selfAdjoint A)
    (z : ℂ) (hz : z.im ≠ 0) (S R : H →L[ℂ] H)
    (hs : inverseOnDomain B z S) (hr : inverseOnDomain A z R)
    (hc : Specs.MemSchattenValue 1 (R - S)) (plus : Bool) :
    WaveExistsValue plus A h B k (ContinuousLinearMap.id ℂ H) := by
  obtain ⟨hb, he, hmaps, hd⟩ := hm B k z hz S hs
  have comm (t : ℝ) (x : H) :
      S (waveEvolutionValue B k t x) = waveEvolutionValue B k t (S x) := by
    rw [he]
    unfold waveEvolutionValue
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp,
      ← ProjectionValuedMeasure.spectralIntegral_mul _ _ _ hb (waveSymbol_bounded t),
      ← ProjectionValuedMeasure.spectralIntegral_mul _ _ _ (waveSymbol_bounded t) hb, mul_comm]
  obtain ⟨_, hp, hn⟩ := hw B A k h z hz S R hs hr hc
  obtain ⟨W, hW⟩ : WaveExistsValue plus A h B k (R.comp S) := by
    cases plus
    · exact hn
    · exact hp
  apply waveExists_of_dense plus A h B k _ _ hd
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨W x, ?_⟩
  let := (acClosed B k).completeSpace_coe
  have fix : acProjectionValue B k x = x := Submodule.starProjection_eq_self_iff.mpr hx
  have ht := hW x
  simp only [fix, ContinuousLinearMap.comp_apply, comm] at ht
  have err : Tendsto (fun t => waveEvolutionValue A h t
      ((R - S) (waveEvolutionValue B k (-t) (S x)))) (waveTimeValue plus) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [waveEvolution_norm]
    exact tendsto_zero_iff_norm_tendsto_zero.mp
      (compactDecay plus B k (R - S) hc.2.1 (S x) (hmaps hx))
  simpa only [sub_apply, map_sub, comm, sub_sub_cancel,
    sub_zero, ContinuousLinearMap.id_apply] using ht.sub err

theorem traceClassResolventWaves_conditional.{v} (hm : multiplier.{v}) (hw : waves.{v}) :
    D02_12Spec.statement.{v} := by
  intro H _ _ _ B A k h z hz S R hs hr hc plus
  obtain ⟨W, hW⟩ := ordinaryFromResolvents hm hw B A k h z hz S R hs hr hc plus
  have rev : Specs.MemSchattenValue 1 (S - R) := by
    rw [← neg_sub]
    exact traceNeg _ hc
  obtain ⟨V, hV⟩ := ordinaryFromResolvents hm hw A B h k z hz R S hr hs rev plus
  exact ⟨W, hW, (reverseWaves plus A h B k W V hW hV).2.2.1⟩

end FourVolumeAnalysis.AN09

universe v8_closure_ebb4a7b99558930a_u0
theorem _root_.«FourVolumeAnalysis».«AN09».«traceClassResolventWaves» : _root_.«FourVolumeAnalysis».«AN09».«D02_12Spec».«statement».{v8_closure_ebb4a7b99558930a_u0} :=
  @_root_.«FourVolumeAnalysis».«AN09».«traceClassResolventWaves_conditional».{v8_closure_ebb4a7b99558930a_u0} (@_root_.«FourVolumeAnalysis».«AN09».«resolventMultiplier».{v8_closure_ebb4a7b99558930a_u0}) (@_root_.«FourVolumeAnalysis».«AN09».«resolventWaves».{v8_closure_ebb4a7b99558930a_u0})
