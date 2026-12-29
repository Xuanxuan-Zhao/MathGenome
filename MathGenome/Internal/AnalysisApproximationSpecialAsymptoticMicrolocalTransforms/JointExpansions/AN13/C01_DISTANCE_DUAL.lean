import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.Best
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C01_DISTANCE_DUAL
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

namespace JointExpansions.AN13

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private theorem dual_bound (V : Submodule 𝕜 X) (f : X) (φ : X →L[𝕜] 𝕜)
    (hV : ∀ v ∈ V, φ v = 0) :
    ‖φ f‖ ≤ ‖φ‖ * Metric.infDist f (V : Set X) := by
  by_cases hz : φ = 0
  · simp [hz]
  apply (div_le_iff₀' (norm_pos_iff.mpr hz)).mp
  apply (Metric.le_infDist ⟨0, V.zero_mem⟩).2
  intro v hv
  rw [dist_eq_norm]
  apply (div_le_iff₀' (norm_pos_iff.mpr hz)).2
  simpa only [map_sub, hV v hv, sub_zero] using φ.le_opNorm (f - v)

private theorem dual_witness (V : Submodule 𝕜 X) (f : X)
    (hd : 0 < Metric.infDist f (V : Set X)) :
    ∃ φ : X →L[𝕜] 𝕜, ‖φ‖ = 1 ∧ (∀ v ∈ V, φ v = 0) ∧
      φ f = (Metric.infDist f (V : Set X) : 𝕜) := by
  have hq : ‖V.mkQL f‖ = Metric.infDist f (V : Set X) :=
    QuotientAddGroup.norm_mk (S := V.toAddSubgroup) f
  obtain ⟨g, hg, he⟩ := exists_dual_vector 𝕜 (V.mkQL f) (by rw [hq]; exact hd.ne')
  let φ := g.comp V.mkQL
  have hV : ∀ v ∈ V, φ v = 0 := by
    intro v hv
    change g (Submodule.Quotient.mk v) = 0
    rw [(Submodule.Quotient.mk_eq_zero V).mpr hv, map_zero]
  have hf : φ f = (Metric.infDist f (V : Set X) : 𝕜) := by
    change g (V.mkQL f) = _
    rw [he, hq]
  refine ⟨φ, le_antisymm ?_ ?_, hV, hf⟩
  · apply φ.opNorm_le_bound zero_le_one
    intro x
    exact (g.le_opNorm (V.mkQL x)).trans (by
      rw [hg, one_mul, one_mul]
      exact Submodule.Quotient.norm_mk_le V x)
  · have h := dual_bound V f φ hV
    rw [hf, RCLike.norm_ofReal, abs_of_pos hd] at h
    exact one_le_of_le_mul_right₀ hd h

/-- The dual maximum, the normalized witness at positive distance, and the
best approximation certificate, for arbitrary linear subspaces. -/
theorem distanceDual : Specs.JointExpansions.AN13.distanceDual := by
  intro 𝕜 X _ _ _ V f
  have hd : 0 ≤ Metric.infDist f (V : Set X) := Metric.infDist_nonneg
  have bound (φ : X →L[𝕜] 𝕜) (hφ : ‖φ‖ ≤ 1) (hV : ∀ v ∈ V, φ v = 0) :
      ‖φ f‖ ≤ Metric.infDist f (V : Set X) :=
    (dual_bound V f φ hV).trans (mul_le_of_le_one_left hd hφ)
  refine ⟨⟨?_, ?_⟩, dual_witness V f, ?_⟩
  · rcases hd.eq_or_lt with h | h
    · exact ⟨0, by simp, by simp, by simpa using h⟩
    · obtain ⟨φ, hφ, hV, hf⟩ := dual_witness V f h
      exact ⟨φ, hφ.le, hV, by rw [hf, RCLike.norm_ofReal, abs_of_pos h]⟩
  · rintro _ ⟨φ, hφ, hV, rfl⟩
    exact bound φ hφ hV
  · intro v hv _ φ hφ hV he
    rw [map_sub, hV v hv, sub_zero] at he
    refine ⟨hv, le_antisymm (he.ge.trans (bound φ hφ.le hV)) ?_⟩
    rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hv

end JointExpansions.AN13
