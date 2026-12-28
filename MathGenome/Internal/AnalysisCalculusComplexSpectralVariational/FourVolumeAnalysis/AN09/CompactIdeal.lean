import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

namespace FourVolumeAnalysis.AN09

variable {𝕜 X Y Z H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

theorem compact_iff_unitBall :
  ∀ T : X →L[𝕜] Y, IsCompactOperator T ↔
    IsCompact (closure (T '' Metric.closedBall 0 1)) := by
  intro T
  exact isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap zero_lt_one

theorem compact_subspace :
  IsCompactOperator (0 : X →L[𝕜] Y) ∧
  ∀ T S : X →L[𝕜] Y, IsCompactOperator T → IsCompactOperator S →
    IsCompactOperator (T + S) ∧ ∀ c : 𝕜, IsCompactOperator (c • T) := by
  exact ⟨isCompactOperator_zero, fun _ _ hT hS => ⟨hT.add hS, fun c => hT.smul c⟩⟩

theorem compact_closed [CompleteSpace Y] :
  IsClosed {T : X →L[𝕜] Y | IsCompactOperator T} := by
  exact isClosed_setOfPred_isCompactOperator

theorem compact_compositions :
  ∀ (T : X →L[𝕜] Y) (S : Y →L[𝕜] Z),
    (IsCompactOperator T → IsCompactOperator (S.comp T)) ∧
    (IsCompactOperator S → IsCompactOperator (S.comp T)) := by
  exact fun T S => ⟨fun hT => hT.clm_comp S, fun hS => hS.comp_clm T⟩

theorem compact_approximation [CompleteSpace H] :
  ∀ T : X →L[𝕜] H, IsCompactOperator T →
    T ∈ closure {S : X →L[𝕜] H | FiniteDimensional 𝕜 (LinearMap.range S.toLinearMap)} := by
  intro T hT
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hK := (compact_iff_unitBall T).mp hT
  obtain ⟨s, _, hs, cover⟩ :=
    Metric.finite_approx_of_totallyBounded hK.totallyBounded (ε / 2) (half_pos hε)
  let V := Submodule.span 𝕜 s
  have : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 hs
  have : CompleteSpace V := FiniteDimensional.complete 𝕜 V
  let S := V.starProjection.comp T
  refine ⟨S, ?_, ?_⟩
  · apply Submodule.finiteDimensional_of_le (S₂ := V)
    rintro _ ⟨x, rfl⟩
    exact V.starProjection_apply_mem (T x)
  · rw [dist_eq_norm]
    refine lt_of_le_of_lt ?_ (half_lt_self hε)
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (half_pos hε).le
    intro x hx
    have hx' : x ∈ Metric.closedBall (0 : X) 1 := mem_closedBall_zero_iff.mpr hx.le
    have h := cover (subset_closure (Set.mem_image_of_mem T hx'))
    obtain ⟨y, hy, hdist⟩ := Set.mem_iUnion₂.mp h
    change ‖T x - V.starProjection (T x)‖ ≤ ε / 2
    rw [← dist_eq_norm, V.dist_starProjection_eq_infDist]
    have hyV : y ∈ V := Submodule.subset_span hy
    exact (Metric.infDist_le_dist_of_mem hyV).trans (Metric.mem_ball.mp hdist).le

end FourVolumeAnalysis.AN09
