import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C05_JOHN

open scoped Pointwise
namespace JointAnalysis.AN08.John

universe u
variable {n : ℕ} [NeZero n]

theorem unitBallBody {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : Space n ≃ₗ[ℝ] X) : IsSymmetricBody {x | ‖e x‖ ≤ 1} := by
  let : FiniteDimensional ℝ X := Module.Finite.of_surjective e.toLinearMap e.surjective
  have eq : {x | ‖e x‖ ≤ 1} = e ⁻¹' Metric.closedBall 0 1 := by
    ext x
    simp [Metric.mem_closedBall]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hi : {x | ‖e x‖ ≤ 1} = e.symm '' Metric.closedBall 0 1 := by
      ext x
      simp [LinearEquiv.symm_apply_eq, Metric.mem_closedBall]
    rw [hi]
    exact (isCompact_closedBall (0 : X) 1).image e.symm.continuous_of_finiteDimensional
  · rw [eq]
    exact (convex_closedBall (0 : X) 1).linear_preimage e.toLinearMap
  · refine ⟨0, mem_interior_iff_mem_nhds.mpr ?_⟩
    rw [eq]
    exact e.continuous_of_finiteDimensional.continuousAt
      (by simpa using Metric.closedBall_mem_nhds (0 : X) (show (0 : ℝ) < 1 by norm_num))
  · ext x
    simp

private theorem boundFromUnitBall {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E ≃ₗ[ℝ] F) (r : ℝ)
    (h : ∀ x, ‖x‖ ≤ 1 → ‖f x‖ ≤ r) (x : E) : ‖f x‖ ≤ r * ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hp := norm_pos_iff.mpr hx
  have ht := h (‖x‖⁻¹ • x) (by rw [norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ hp.ne'])
  rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hp,
    mul_comm] at ht
  exact ht

theorem existsJohnCoordinates (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (hd : Module.finrank ℝ X = n) :
    ∃ e : Space n ≃ₗ[ℝ] X, IsSymmetricBody {x | ‖e x‖ ≤ 1} ∧
      IsJohnPosition {x | ‖e x‖ ≤ 1} ∧
      ∀ x, (Real.sqrt n)⁻¹ * ‖x‖ ≤ ‖e x‖ ∧ ‖e x‖ ≤ ‖x‖ := by
  let f : Space n ≃ₗ[ℝ] X := LinearEquiv.ofFinrankEq _ _ (by
    rw [hd, finrank_euclideanSpace_fin])
  obtain ⟨A, _, _, _, _, hk, hj⟩ := existsUniqueJohnEllipsoid (unitBallBody f)
  let e := A.trans f
  have eq : A.symm '' {x | ‖f x‖ ≤ 1} = {x | ‖e x‖ ≤ 1} := by
    ext x
    simp [LinearEquiv.symm_apply_eq, e]
  rw [eq] at hk hj
  obtain ⟨_, hin, hout⟩ := johnBounds hk hj
  refine ⟨e, hk, hj, fun x => ⟨?_, ?_⟩⟩
  · have h : ∀ y, ‖y‖ ≤ 1 → ‖e.symm y‖ ≤ Real.sqrt n := by
      intro y hy
      simpa only [Metric.mem_closedBall, dist_zero_right] using
        hout (show ‖e (e.symm y)‖ ≤ 1 by simpa using hy)
    have hn : 0 < n := NeZero.pos n
    rw [inv_mul_le_iff₀ (by positivity : 0 < Real.sqrt n)]
    simpa using boundFromUnitBall e.symm _ h (e x)
  · have h : ∀ y, ‖y‖ ≤ 1 → ‖e y‖ ≤ 1 := by
      intro y hy
      exact hin (show y ∈ Metric.closedBall 0 1 by simpa [Metric.mem_closedBall] using hy)
    simpa using boundFromUnitBall e 1 h x

end JointAnalysis.AN08.John
