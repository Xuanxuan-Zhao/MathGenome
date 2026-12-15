import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApProjection

namespace OrdinaryV89.ApProjection

open Filter Submodule
open scoped Topology BigOperators ComplexConjugate

theorem midpointIdentity : Specs.MidpointIdentity := by
  intro 𝕜 E _ _ _ x a b
  have hmid : (x - a) + (x - b) = (2 : 𝕜) • (x - (2 : 𝕜)⁻¹ • (a + b)) := by
    rw [smul_sub, smul_inv_smul₀ (by norm_num : (2 : 𝕜) ≠ 0), two_smul]
    abel
  have hdiff : (x - a) - (x - b) = -(a - b) := by abel
  have h := parallelogram_law_with_norm 𝕜 (x - a) (x - b)
  rw [hmid, hdiff, norm_neg, norm_smul, RCLike.norm_two] at h
  nlinarith only [h]

theorem uniqueNearestPoint : Specs.UniqueNearestPoint := by
  intro 𝕜 E _ _ _ _ V x
  let S := V.toSubmodule
  have hdist : ‖x - S.starProjection x‖ = Metric.infDist x (V : Set E) := by
    simpa only [S, dist_eq_norm, ClosedSubmodule.coe_toSubmodule] using
      S.dist_starProjection_eq_infDist x
  refine ⟨S.starProjection_apply_mem x, hdist, ?_⟩
  intro v hv h
  apply (S.eq_starProjection_of_mem_of_inner_eq_zero hv ?_).symm
  apply (S.norm_eq_iInf_iff_inner_eq_zero hv).mp
  rw [h, ← hdist, S.starProjection_minimal]

private theorem distance_decomposition
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (V : Submodule 𝕜 E) [V.HasOrthogonalProjection] (x : E) {v : E} (hv : v ∈ V) :
    ‖x - v‖ ^ 2 = ‖x - V.starProjection x‖ ^ 2 + ‖v - V.starProjection x‖ ^ 2 := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (x - V.starProjection x) (V.starProjection x - v)
    (V.starProjection_inner_eq_zero x _ (V.sub_mem (V.starProjection_apply_mem x) hv))
  rw [sub_add_sub_cancel, norm_sub_rev (V.starProjection x) v] at h
  simpa only [pow_two] using h

theorem minimizingSequence : Specs.MinimizingSequence := by
  intro 𝕜 E _ _ _ _ V x v hv ht
  let S := V.toSubmodule
  let p := S.starProjection x
  have hd : ‖x - p‖ = Metric.infDist x (V : Set E) := (uniqueNearestPoint V x).2.1
  have ht' : Tendsto (fun n => ‖x - v n‖) atTop (𝓝 ‖x - p‖) := hd ▸ ht
  have hs : Tendsto (fun n => ‖v n - p‖ ^ 2) atTop (𝓝 0) := by
    have heq (n : ℕ) : ‖x - v n‖ ^ 2 - ‖x - p‖ ^ 2 = ‖v n - p‖ ^ 2 := by
      rw [distance_decomposition S x (hv n)]
      change ‖x - p‖ ^ 2 + ‖v n - p‖ ^ 2 - ‖x - p‖ ^ 2 = ‖v n - p‖ ^ 2
      abel
    have htSub : Tendsto (fun n => ‖x - v n‖ ^ 2 - ‖x - p‖ ^ 2)
        atTop (𝓝 (‖x - p‖ ^ 2 - ‖x - p‖ ^ 2)) :=
      (ht'.pow 2).sub_const (‖x - p‖ ^ 2)
    simpa only [heq, sub_self] using htSub
  have hlim : Tendsto v atTop (𝓝 p) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hs
  refine ⟨hlim, ?_⟩
  have hpair := ((hlim.comp tendsto_fst).sub (hlim.comp tendsto_snd)).norm.pow 2
  simpa only [Function.comp_def, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    using hpair

theorem residualOrthogonality : Specs.ResidualOrthogonality := by
  intro 𝕜 E _ _ _ _ V x v hv
  exact inner_eq_zero_symm.mp (V.toSubmodule.starProjection_inner_eq_zero x v hv)

theorem linearity : Specs.Linearity := by
  intro 𝕜 E _ _ _ _ V a b x y
  simp only [map_add, map_smul]

theorem pythagoras : Specs.Pythagoras := by
  intro 𝕜 E _ _ _ _ V x
  simpa [add_comm]
    using distance_decomposition V.toSubmodule x V.toSubmodule.zero_mem

theorem contractivity : Specs.Contractivity := by
  intro 𝕜 E _ _ _ _ V x
  exact V.toSubmodule.norm_starProjection_apply_le x

theorem finiteProjectionFormula : Specs.FiniteProjectionFormula := by
  classical
  intro 𝕜 E _ _ _ _ ι _ e he ho x
  let V := Submodule.span 𝕜 (Set.range e)
  let : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range e)
  let : CompleteSpace V := FiniteDimensional.complete 𝕜 V
  let c (i : ι) : 𝕜 := inner 𝕜 (e i) x / (‖e i‖ : 𝕜) ^ 2
  let p := ∑ i, c i • e i
  change V.starProjection x = p
  have hp : p ∈ V := V.sum_mem fun i _ =>
    V.smul_mem (c i) (Submodule.subset_span (Set.mem_range_self i))
  have hgen (i : ι) : inner 𝕜 (e i) (x - p) = 0 := by
    have hn : (‖e i‖ : 𝕜) ≠ 0 :=
      RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (he i))
    rw [inner_sub_right, show p = ∑ j, c j • e j from rfl, inner_sum]
    simp_rw [inner_smul_right]
    rw [Finset.sum_eq_single i]
    · rw [inner_self_eq_norm_sq_to_K, show c i = _ from rfl,
        div_mul_cancel₀ _ (pow_ne_zero _ hn), sub_self]
    · intro j _ hji
      rw [ho hji.symm, mul_zero]
    · simp
  apply V.eq_starProjection_of_mem_of_inner_eq_zero hp
  intro z hz
  have hspan : V ≤ (𝕜 ∙ (x - p))ᗮ := Submodule.span_le.mpr (by
    rintro _ ⟨i, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (hgen i))
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hspan hz)

theorem besselInequality : Specs.BesselInequality := by
  classical
  intro 𝕜 E _ _ _ _ ι _ e he ho x
  let V := Submodule.span 𝕜 (Set.range e)
  let : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range e)
  let : CompleteSpace V := FiniteDimensional.complete 𝕜 V
  have hf : V.starProjection x =
      ∑ i, (inner 𝕜 (e i) x / (‖e i‖ : 𝕜) ^ 2) • e i :=
    finiteProjectionFormula e he ho x
  have hnorm : ‖V.starProjection x‖ ^ 2 =
      ∑ i, ‖inner 𝕜 (e i) x‖ ^ 2 / ‖e i‖ ^ 2 := by
    rw [← show RCLike.re (inner 𝕜 (V.starProjection x) x) = ‖V.starProjection x‖ ^ 2
      from V.re_inner_starProjection_eq_normSq x, hf, sum_inner, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_smul_left]
    rw [RCLike.conj_div, ← RCLike.ofReal_pow,
      RCLike.conj_ofReal, div_mul_eq_mul_div, RCLike.conj_mul, ← RCLike.ofReal_pow,
      ← RCLike.ofReal_div, RCLike.ofReal_re]
  rw [← hnorm]
  exact pow_le_pow_left₀ (norm_nonneg _) (V.norm_starProjection_apply_le x) 2

end OrdinaryV89.ApProjection
