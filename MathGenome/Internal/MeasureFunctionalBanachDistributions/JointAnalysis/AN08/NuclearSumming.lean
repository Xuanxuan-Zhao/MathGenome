import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.NuclearNorm
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.D03_05
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.NuclearSumming

namespace JointAnalysis.AN08.Summing
open AN07 Filter Topology
universe u v
variable {𝕜 : Type} [RCLike 𝕜]
    {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]

omit [CompleteSpace X] in
private theorem functional_bound (φ : X →L[𝕜] 𝕜) {m : ℕ} (x : Fin m → X) :
    ∑ i, ‖φ (x i)‖ ≤ ‖φ‖ * weakNorm 𝕜 1 x := by
  by_cases hz : φ = 0
  · simp [hz]
  have hp := norm_pos_iff.mpr hz
  let ψ : X →L[𝕜] 𝕜 := ((‖φ‖ : 𝕜)⁻¹) • φ
  have hψ : ‖ψ‖ ≤ 1 := by
    simp [ψ, norm_smul, hp.ne']
  have hb : listNorm 1 (ψ ∘ x) ≤ weakNorm 𝕜 1 x :=
    (weakNorm_bounds 𝕜 le_rfl x).2.2.1.1 ⟨ψ, hψ, rfl⟩
  apply (inv_mul_le_iff₀ hp).mp
  simpa only [listNorm, one_div, inv_one, Real.rpow_one, Function.comp_apply, ψ,
    smul_apply, norm_smul, norm_inv, RCLike.norm_ofReal,
    abs_of_pos hp, Finset.mul_sum] using hb


theorem nuclearCost_mem_constants (T : X →L[𝕜] Y) (φ : ℕ → X →L[𝕜] 𝕜) (y : ℕ → Y)
    (h : IsNuclearRepresentation T φ y) : nuclearCost φ y ∈ constants 1 T := by
  refine ⟨tsum_nonneg fun j => mul_nonneg (norm_nonneg _) (norm_nonneg _), ?_⟩
  intro m x
  simp only [listNorm, one_div, inv_one, Real.rpow_one, Function.comp_apply]
  have hl := tendsto_finsetSum (f := fun i (s : Finset ℕ) =>
      ‖∑ j ∈ s, φ j (x i) • y j‖) Finset.univ
      (a := fun i => ‖T (x i)‖) (fun i _ => (h.2 (x i)).norm)
  refine le_of_tendsto_of_tendsto' hl (h.1.hasSum.mul_const (weakNorm 𝕜 1 x)) ?_
  intro s
  refine le_trans (Finset.sum_le_sum fun i _ => norm_sum_le s (fun j => φ j (x i) • y j)) ?_
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [norm_smul, ← Finset.sum_mul]
  rw [mul_right_comm ‖φ j‖]
  exact mul_le_mul_of_nonneg_right (functional_bound (φ j) x) (norm_nonneg _)

theorem nuclear_summing (T : X →L[𝕜] Y) (h : IsNuclearMap T) :
    AbsolutelySumming 1 T ∧ piNorm 1 T ≤ nuclearNorm ⟨T, h⟩ := by
  have hs : AbsolutelySumming 1 T := by
    obtain ⟨φ, y, hr⟩ := h
    exact ⟨_, nuclearCost_mem_constants T φ y hr⟩
  refine ⟨hs, (isGLB_nuclearNorm ⟨T, h⟩).2 ?_⟩
  rintro _ ⟨φ, y, hr, rfl⟩
  exact (isLeast_piNorm 1 T hs).2 (nuclearCost_mem_constants T φ y hr)

end JointAnalysis.AN08.Summing
