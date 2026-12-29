import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.BoxIteration

noncomputable section
namespace FourVolumes.EQ02.BoxIteration

abbrev ClosedBox := @FourVolumes.EQ02.ClosedBox
abbrev BoxBound := @FourVolumes.EQ02.BoxBound
abbrev BoxLipschitz := @FourVolumes.EQ02.BoxLipschitz
abbrev BallPath := @FourVolumes.EQ02.BallPath
abbrev ballPathDist := @FourVolumes.EQ02.ballPathDist
abbrev ballPathFun := @FourVolumes.EQ02.ballPathFun
abbrev constantBallPath := @FourVolumes.EQ02.constantBallPath
abbrev picardValue := @FourVolumes.EQ02.picardValue
abbrev PicardPreserves := @FourVolumes.EQ02.PicardPreserves
abbrev picardMap := @FourVolumes.EQ02.picardMap
abbrev picardIterate := @FourVolumes.EQ02.picardIterate
abbrev picardFromInitial := @FourVolumes.EQ02.picardFromInitial

end FourVolumes.EQ02.BoxIteration

open Set MeasureTheory
namespace FourVolumes.EQ02
variable {E : Type*} [NormedAddCommGroup E] {J : Set ℝ} {c : E} {b : ℝ}

theorem ballPathDist_eq_sup [CompactSpace ↥J] (z w : BallPath J c b) :
    ballPathDist z w = ⨆ t : J, dist (z t : E) (w t : E) :=
  ContinuousMap.dist_eq_iSup

@[simp] theorem ballPathFun_apply (z : BallPath J c b) (t : J) :
    ballPathFun z t = (z t : E) := by
  simp [ballPathFun, t.property]

theorem ballPathFun_continuousOn (z : BallPath J c b) :
    ContinuousOn (ballPathFun z) J := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact (continuous_subtype_val.comp z.continuous).congr fun t => (ballPathFun_apply z t).symm

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : ℝ → E → E} {s₀ a M : ℝ} {s : J} {ξ : ↥(Metric.closedBall c b)}

/-- Pointwise room in the ball suffices, even without a state Lipschitz estimate. -/
theorem BoxBound.preserves (hf : BoxBound f s₀ a c b M)
    (hJ : OrdConnected J) (hsub : J ⊆ Icc (s₀ - a) (s₀ + a))
    (room : ∀ t ∈ J, ‖(ξ : E) - c‖ + M * |t - (s : ℝ)| ≤ b) :
    PicardPreserves f s ξ := by
  intro z
  let g := fun r => f r (ballPathFun z r)
  have graph : GraphIn (ClosedBox s₀ a c b) J (ballPathFun z) := by
    intro t ht
    refine ⟨hsub ht, ?_⟩
    change ballPathFun z t ∈ Metric.closedBall c b
    rw [show ballPathFun z t = _ from ballPathFun_apply z ⟨t, ht⟩]
    exact (z ⟨t, ht⟩).property
  have hg : ContinuousOn g J :=
    hf.2.2.2.1.comp (continuousOn_id.prodMk (ballPathFun_continuousOn z))
      (fun t ht => graph t ht)
  have hint : ∀ t ∈ J, IntervalIntegrable g volume (s : ℝ) t :=
    fun _ ht => (hg.mono (hJ.uIcc_subset s.property ht)).intervalIntegrable
  have est : ∀ x ∈ J, ∀ y ∈ J, ‖∫ r in y..x, g r‖ ≤ M * |x - y| := by
    intro x hx y hy
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro r hr
    exact hf.2.2.2.2 _ (graph r (hJ.uIcc_subset hy hx (uIoc_subset_uIcc hr)))
  constructor
  · suffices LipschitzOnWith ⟨M, hf.2.2.1⟩ (picardValue f s ξ z) J from this.continuousOn
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    change dist ((ξ : E) + ∫ r in (s : ℝ)..x, g r)
      ((ξ : E) + ∫ r in (s : ℝ)..y, g r) ≤ M * dist x y
    rw [dist_add_left, dist_eq_norm, intervalIntegral.integral_interval_sub_left
      (hint x hx) (hint y hy), Real.dist_eq]
    exact est x hx y hy
  · intro t ht
    rw [Metric.mem_closedBall]
    refine (dist_triangle_left _ _ (ξ : E)).trans ?_
    rw [dist_comm (ξ : E) (picardValue f s ξ z t), dist_eq_norm (ξ : E) c, add_comm]
    change ‖(ξ : E) - c‖ + dist ((ξ : E) + ∫ r in (s : ℝ)..t, g r) (ξ : E) ≤ b
    rw [dist_eq_norm, add_sub_cancel_left]
    exact (add_le_add le_rfl (est t ht s s.property)).trans (room t ht)

end FourVolumes.EQ02
