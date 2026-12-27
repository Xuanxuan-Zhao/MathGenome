import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C05_LOCAL_REFLEXIVITY
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.NetBounds
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.NetLift
import Mathlib.Analysis.RCLike.Lemmas

namespace JointAnalysis.AN08
universe u v

variable (𝕜 : Type*) [RCLike 𝕜] {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]

private theorem unitFactor {x : V} (hx : x ≠ 0) :
    ∃ (c : 𝕜) (y : V), ‖y‖ = 1 ∧ x = c • y := by
  have hp := norm_pos_iff.mpr hx
  let c : 𝕜 := ↑‖x‖
  have hc : ‖c‖ = ‖x‖ := by simp [c]
  have hn : c ≠ 0 := norm_pos_iff.mp (hc.symm ▸ hp : 0 < ‖c‖)
  refine ⟨c, c⁻¹ • x, ?_, (smul_inv_smul₀ hn x).symm⟩
  rw [norm_smul, norm_inv, hc, inv_mul_cancel₀ hp.ne']

private theorem spanningNet (V : Type*) [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [FiniteDimensional 𝕜 V] {δ : ℝ} (hd : 0 < δ) :
    ∃ (n : ℕ) (ξ : Fin n → V), (∀ j, ‖ξ j‖ = 1) ∧
      Submodule.span 𝕜 (Set.range ξ) = ⊤ ∧
      ∀ x : V, ‖x‖ = 1 → ∃ y ∈ Set.range ξ, ‖x - y‖ ≤ δ := by
  classical
  have := FiniteDimensional.proper_rclike 𝕜 V
  let S := Metric.sphere (0 : V) 1
  have hs : Submodule.span 𝕜 S = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro x
    by_cases hx : x = 0
    · exact hx.symm ▸ (Submodule.zero_mem _)
    obtain ⟨c, y, hy, rfl⟩ := unitFactor 𝕜 hx
    exact Submodule.smul_mem _ c (Submodule.subset_span (mem_sphere_zero_iff_norm.mpr hy))
  have fg : (Submodule.span 𝕜 S).FG := hs.symm ▸ Module.Finite.fg_top
  obtain ⟨b, hb, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).mp fg
  obtain ⟨t, ht, hfin, hcov⟩ := finite_cover_balls_of_compact
    (isCompact_sphere (0 : V) 1) hd
  let U : Set V := t ∪ ↑b
  have hu : U ⊆ S := Set.union_subset ht hb
  let : Fintype U := (hfin.union b.finite_toSet).fintype
  let ξ : Fin (Fintype.card U) → V := fun i => ((Fintype.equivFin U).symm i).val
  have hr : Set.range ξ = U := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact ((Fintype.equivFin U).symm i).property
    · intro hy
      exact ⟨Fintype.equivFin U ⟨y, hy⟩, by simp [ξ]⟩
  refine ⟨_, ξ, fun i => mem_sphere_zero_iff_norm.mp (hu (hr ▸ Set.mem_range_self i)), ?_, ?_⟩
  · rw [hr]
    exact top_unique ((he.symm.trans hs).ge.trans (Submodule.span_mono Set.subset_union_right))
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hcov (mem_sphere_zero_iff_norm.mpr hx))
    rw [hr]
    exact ⟨y, Or.inl hy, by simpa [dist_eq_norm] using (Metric.mem_ball.mp hxy).le⟩

private theorem scaleBounds {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    (T : V →ₗ[𝕜] W) {a b : ℝ}
    (h : ∀ y : V, ‖y‖ = 1 → a ≤ ‖T y‖ ∧ ‖T y‖ ≤ b) (x : V) :
    a * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ b * ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨c, y, hy, rfl⟩ := unitFactor 𝕜 hx
  rw [map_smul, norm_smul, norm_smul, hy, mul_one, mul_comm ‖c‖]
  exact ⟨mul_le_mul_of_nonneg_right (h y hy).1 (norm_nonneg _),
    mul_le_mul_of_nonneg_right (h y hy).2 (norm_nonneg _)⟩

theorem localReflexivity : Spec.localReflexivity.{u,v} := by
  intro K X _ _ _ _ E F _ _ ε hε hε'
  let δ := ε / 4
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ < 1 := by unfold δ; linarith
  let D := (X →L[K] K) →L[K] K
  let : NormedAddCommGroup D := inferInstance
  let : SeminormedAddCommGroup D := inferInstance
  let : NormedSpace K D := inferInstance
  obtain ⟨n, ξ, hξ, hs, hcov⟩ := spanningNet K E hd
  obtain ⟨T, hfix, hpair, hb⟩ := netLift K X E F n ξ hξ hs δ hd hd'
  refine ⟨T, scaleBounds K T ?_, hfix, hpair⟩
  intro x hx
  have h := netBounds T (N := Set.range ξ) (a := 1 - δ) (b := 1 + δ) hd hd'
    (by rintro _ ⟨i, rfl⟩; exact hξ i) hcov (by rintro _ ⟨i, rfl⟩; exact hb i) x hx
  have herr : 2 * δ ≤ ε * (1 - δ) := by
    unfold δ
    nlinarith
  constructor
  · refine le_trans ?_ h.1
    rw [le_sub_comm, div_le_iff₀ (sub_pos.mpr hd')]
    linarith
  · refine h.2.trans ?_
    rw [div_le_iff₀ (sub_pos.mpr hd')]
    linarith

end JointAnalysis.AN08
