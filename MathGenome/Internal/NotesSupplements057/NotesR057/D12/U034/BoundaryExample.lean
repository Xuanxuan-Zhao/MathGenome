import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D12.U034.BoundaryExample
import Mathlib.Analysis.Calculus.TangentCone.DimOne

open Filter Topology Metric

namespace NotesR057.D12.U034

/-- R057-D12-034. A differentiable extension would have a square with
derivative zero at 1, whereas the interior determines that derivative as -1. -/
theorem boundaryExample : Specs.NotesR057.D12.U034.boundaryExample := by
  let f : ℂ → ℂ := fun z => Complex.sqrt (1 - z)
  have sq : ∀ z, f z ^ 2 = 1 - z := by simp [f, Complex.sqrt]
  have cont (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) : ContinuousAt f z := by
    rw [mem_closedBall, dist_zero_right] at hz
    have h : 0 ≤ (1 - z).re := by
      simpa using sub_nonneg.mpr ((Complex.re_le_norm z).trans hz)
    exact (Complex.continuousAt_sqrt (.inl h)).comp (continuousAt_const.sub continuousAt_id)
  have obstruction : ∀ g : ℂ → ℂ, g =ᶠ[𝓝[ball 0 1] 1] f → ¬ DifferentiableAt ℂ g 1 := by
    intro g he hg
    have hn : NeBot (𝓝[ball (0 : ℂ) 1] 1) := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_ball _ one_ne_zero]
      simp
    have hu : UniqueDiffWithinAt ℂ (ball (0 : ℂ) 1) 1 := by
      rw [uniqueDiffWithinAt_iff_accPt, accPt_principal_iff_nhdsWithin,
        Set.sdiff_singleton_eq_self (by simp)]
      exact hn
    have hv : g 1 = f 1 := tendsto_nhds_unique_of_eventuallyEq
      hg.continuousAt.continuousWithinAt (cont 1 (by simp)).continuousWithinAt he
    have hd : HasDerivWithinAt (fun z : ℂ => 1 - z) 0 (ball 0 1) 1 := by
      have h : HasDerivAt (fun z => g z * g z) 0 1 := by
        simpa [hv, f] using! hg.hasDerivAt.mul hg.hasDerivAt
      apply h.hasDerivWithinAt.congr_of_eventuallyEq
      · filter_upwards [he] with z hz
        rw [hz, ← pow_two, sq]
      · rw [hv, ← pow_two, sq]
    have bad := (hd.derivWithin hu).symm.trans
      (((hasDerivAt_id' (1 : ℂ)).const_sub 1).hasDerivWithinAt.derivWithin hu)
    simp at bad
  refine ⟨sq, by simp, ⟨isOpen_ball, ?_⟩, fun z hz => (cont z hz).continuousWithinAt,
    obstruction f .rfl, obstruction⟩
  intro z hz
  rw [mem_ball, dist_zero_right] at hz
  have h : 0 < (1 - z).re := by
    simpa using sub_pos.mpr ((Complex.re_le_norm z).trans_lt hz)
  exact (Complex.differentiableAt_sqrt (.inl h)).comp z
    (differentiableAt_const _ |>.sub differentiableAt_id)

end NotesR057.D12.U034
