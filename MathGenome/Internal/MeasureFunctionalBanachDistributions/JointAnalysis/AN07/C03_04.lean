import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C03_04
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C03_01
open Filter Topology ExpandedFA.P1
namespace JointAnalysis.AN07.C03_04
variable {𝕜 : Type*} [RCLike 𝕜]

private abbrev B (n : ℕ) := Metric.closedBall (0 : ℝ) (n : ℝ)

private noncomputable def res (n : ℕ) : C(ℝ, 𝕜) →ₗ[𝕜] C(↥(B n), 𝕜) where
  toFun f := f.restrict (B n)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def p (n : ℕ) : Seminorm 𝕜 C(ℝ, 𝕜) :=
  (normSeminorm 𝕜 C(↥(B n), 𝕜)).comp (res n)

private lemma covers {K : Set ℝ} (h : IsCompact K) : ∃ n, K ⊆ B n := by
  obtain ⟨r, hr⟩ := h.isBounded.subset_closedBall 0
  obtain ⟨n, hn⟩ := exists_nat_gt r
  exact ⟨n, hr.trans (Metric.closedBall_subset_closedBall hn.le)⟩

private lemma defining : WithSeminorms (p (𝕜 := 𝕜)) := by
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf]
  apply eq_of_forall_le_iff
  intro l
  rw [← tendsto_id', ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn,
    ← tendsto_id', tendsto_iInf]
  simp only [tendsto_comap_iff, Function.comp_id, Metric.tendsto_nhds, dist_zero_right,
    Real.norm_eq_abs, abs_of_nonneg (apply_nonneg (p _) _), Metric.tendstoUniformlyOn_iff,
    ContinuousMap.zero_apply, id_eq, dist_zero_left]
  constructor
  · intro h n ε he
    exact (h (B n) (isCompact_closedBall _ _) ε he).mono fun f hf =>
      ((res n f).norm_lt_iff he).mpr fun t => hf t t.property
  · intro h K hK ε he
    obtain ⟨n, hn⟩ := covers hK
    exact (h n ε he).mono fun f hf x hx =>
      ((res n f).norm_lt_iff he).mp hf ⟨x, hn hx⟩


private lemma complete : TranslationComplete C(ℝ, 𝕜) := by
  suffices h : IsTopologicalAddGroup.rightUniformSpace C(ℝ, 𝕜) =
      (inferInstance : UniformSpace C(ℝ, 𝕜)) by
    unfold TranslationComplete
    rw [h]
    infer_instance
  apply UniformSpace.ext
  rw [ExpandedFA.P1.translation_uniformity C(ℝ, 𝕜)]
  apply eq_of_forall_le_iff
  intro l
  rw [← tendsto_id', tendsto_comap_iff,
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn, ← tendsto_id',
    Metric.uniformity_basis_dist.compactConvergenceUniformity.tendsto_right_iff]
  simp only [Metric.tendstoUniformlyOn_iff, ContinuousMap.zero_apply, zero_sub, neg_sub,
    Function.comp_apply, id_eq, ContinuousMap.sub_apply, Set.mem_ofPred_eq, dist_eq_norm_sub]
  exact ⟨fun h i hi => h i.1 hi.1 i.2 hi.2, fun h K hk ε he => h (K, ε) ⟨hk, he⟩⟩

private lemma noNorm (q : Seminorm 𝕜 C(ℝ, 𝕜)) (hq : ∀ f, q f = 0 ↔ f = 0)
    (ht : WithSeminorms (fun _ : Unit => q)) : False := by
  let g : ℕ → C(ℝ, 𝕜) := fun n =>
    ⟨fun t => RCLike.ofReal (max (t - n) 0), by fun_prop⟩
  have ne (n : ℕ) : q (g n) ≠ 0 := by
    intro h
    have hv := DFunLike.congr_fun ((hq _).mp h) ((n : ℝ) + 1)
    simp [g] at hv
  let F := fun n => (RCLike.ofReal (q (g n)) : 𝕜)⁻¹ • g n
  have one (n : ℕ) : q (F n) = 1 := by
    unfold F
    rw [map_smul_eq_mul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (apply_nonneg q _),
      inv_mul_cancel₀ (ne n)]
  have hF : Tendsto F atTop (𝓝 0) := by
    rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
    intro K hK
    obtain ⟨m, hm⟩ := covers hK
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε he
    filter_upwards [eventually_ge_atTop m] with n hn t ht'
    have hm' := hm ht'
    rw [B, Metric.mem_closedBall, Real.dist_eq, sub_zero] at hm'
    have htn : t ≤ (n : ℝ) := (le_abs_self _).trans (hm'.trans (Nat.cast_le.mpr hn))
    simp [F, g, max_eq_right (sub_nonpos.mpr htn), he]
  have h := (ht.tendsto_nhds F 0).mp hF () 1 zero_lt_one
  obtain ⟨n, hn⟩ := h.exists
  simp [one] at hn

theorem compactOpen : C03_04Spec.CompactOpen := by
  intro 𝕜 _
  have hp := defining (𝕜 := 𝕜)
  have hl : LCS 𝕜 C(ℝ, 𝕜) := ⟨⟨inferInstance, inferInstance⟩, hp.toLocallyConvexSpace⟩
  have hm := (C03_01.criterion 𝕜 C(ℝ, 𝕜) hl).1.mpr ⟨_, hp⟩
  refine ⟨⟨_, fun n f => (res n f).norm_eq_iSup_norm, hp⟩,
    ⟨⟨hl.1.1, hl.1.2, hm, complete⟩, hl.2⟩,
    fun _ _ _ => ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn, ?_⟩
  rintro ⟨q, hq, ht⟩
  exact noNorm q hq ht

end JointAnalysis.AN07.C03_04
