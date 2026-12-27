import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C06_06
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.PartitionOfUnity

namespace JointAnalysis.AN08

private theorem weighted_bound {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (v : ι → 𝕜) (c : 𝕜) (b : ℝ) (h : ∀ i, w i ≠ 0 → ‖v i - c‖ ≤ b) :
    ‖(∑ i, v i * (w i : 𝕜)) - c‖ ≤ b := by
  have he : ∑ i, c * (w i : 𝕜) = c := by
    rw [← Finset.mul_sum, ← RCLike.ofReal_sum, hs, RCLike.ofReal_one, mul_one]
  calc
    _ = ‖∑ i, (v i - c) * (w i : 𝕜)‖ := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, he]
    _ ≤ ∑ i, ‖(v i - c) * (w i : 𝕜)‖ := norm_sum_le _ _
    _ ≤ ∑ i, b * w i := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hw i)]
      by_cases hi : w i = 0
      · simp [hi]
      exact mul_le_mul_of_nonneg_right (h i hi) (hw i)
    _ = b := by rw [← Finset.mul_sum, hs, mul_one]

/-- AN08-C06-07 for continuous scalar functions on compact Hausdorff spaces. -/
theorem continuousMap_MAP (𝕜 K : Type*) [RCLike 𝕜] [TopologicalSpace K]
    [CompactSpace K] [T2Space K] : HasMetricApproximationProperty 𝕜 C(K, 𝕜) := by
  classical
  apply (hasLambdaBAP_iff_finite 𝕜 C(K, 𝕜) 1 le_rfl).mpr
  intro S hS ε hε
  let U (t : K) := ⋂ f ∈ S, {x : K | ‖f t - f x‖ < ε / 2}
  have ho (t : K) : IsOpen (U t) :=
    hS.isOpen_biInter fun f _ =>
      isOpen_lt (continuous_const.sub f.continuous).norm continuous_const
  have hc : Set.univ ⊆ ⋃ t, U t := by
    intro x _
    refine Set.mem_iUnion.mpr ⟨x, Set.mem_iInter₂.mpr ?_⟩
    intro f _
    change ‖f x - f x‖ < ε / 2
    simpa using half_pos hε
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U ho hc
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i : s => U i.val) (fun i => ho i.val) (by
      intro x hx
      obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.mp (hs hx)
      exact Set.mem_iUnion.mpr ⟨⟨t, ht⟩, hxt⟩)
  have hsum (x : K) : ∑ i : s, ρ i x = 1 := by
    rw [← finsum_eq_sum_of_fintype]
    exact ρ.sum_eq_one (Set.mem_univ x)
  let g (i : s) : C(K, 𝕜) :=
    ⟨fun x => (ρ i x : 𝕜), RCLike.continuous_ofReal.comp (ρ i).continuous⟩
  let F : C(K, 𝕜) →L[𝕜] C(K, 𝕜) :=
    ∑ i : s, (ContinuousMap.evalCLM 𝕜 (M := 𝕜) i.val).smulRight (g i)
  have hF (f : C(K, 𝕜)) : F f = ∑ i : s, f i.val • g i := by
    unfold F
    rw [sum_apply]
    rfl
  have hxF (f : C(K, 𝕜)) (x : K) : F f x = ∑ i : s, f i.val * (ρ i x : 𝕜) := by
    rw [hF, ContinuousMap.sum_apply]
    rfl
  refine ⟨F, ?_, ?_, ?_⟩
  · rw [mem_finiteRank_iff]
    let _ := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range g)
    apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span 𝕜 (Set.range g))
    rintro _ ⟨f, rfl⟩
    change F f ∈ _
    rw [hF]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  · apply F.opNorm_le_bound zero_le_one
    intro f
    rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg _)]
    intro x
    rw [hxF]
    simpa only [sub_zero] using weighted_bound (fun i => ρ i x)
      (fun i => ρ.nonneg i x) (hsum x) (fun i : s => f i.val) 0 ‖f‖
      (fun i _ => by simpa using f.norm_coe_le_norm i.val)
  · intro f hf
    refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos hε).le).mpr ?_) (half_lt_self hε)
    intro x
    change ‖F f x - f x‖ ≤ _
    rw [hxF]
    apply weighted_bound (fun i => ρ i x) (fun i => ρ.nonneg i x) (hsum x)
      (fun i : s => f i.val)
    intro i hi
    have hx : x ∈ U i.val := hρ i (subset_tsupport (ρ i) hi)
    exact le_of_lt (Set.mem_iInter₂.mp hx f hf)

end JointAnalysis.AN08
