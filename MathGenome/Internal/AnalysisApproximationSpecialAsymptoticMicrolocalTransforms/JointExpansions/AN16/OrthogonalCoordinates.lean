import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.OrthogonalCoordinates
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.FiberVolume

noncomputable section
open MeasureTheory JointExpansions.AN19
open scoped ContDiff RealInnerProductSpace
namespace JointExpansions.AN16.OrthogonalCoordinates

theorem cover : Expected.cover := by
  intro n
  obtain ⟨t, -, ht, h⟩ := (isCompact_univ (X := Direction n)).finite_cover_balls
    (show (0 : ℝ) < 1 by norm_num)
  refine ⟨ht.toFinset, fun v => ?_, fun c _ => ⟨isClosed_closure.isCompact, ?_⟩⟩
  · simpa using h (Set.mem_univ v)
  · exact Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by norm_num))

theorem integrals : Expected.integrals := by
  intro m n V v e
  have h := FiberVolume.fiberIsometry e.toIsometryEquiv
  have he := e.toHomeomorph.measurableEmbedding
  constructor
  · intro B _ _ f
    exact h.integral_comp he f
  · intro f
    rw [← h.map_eq]
    exact (he.lintegral_map f).symm

private theorem unitNorm {n : ℕ} (v : Direction n) : ‖v.val‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using v.property

theorem frame : Expected.frame := by
  intro n c
  let A := fun u : E n => (Submodule.span ℝ {u + c.val}).reflection
  let F := fun p : E n × E n => A p.1 p.2
  have hs : ContDiffOn ℝ ∞ F {p | p.1 + c.val ≠ 0} := by
    simp only [F, A, Submodule.reflection_singleton_apply,
      RCLike.ofReal_real_eq_id, id_eq, two_smul]
    have hu : ContDiffOn ℝ ∞ (fun p : E n × E n => p.1 + c.val)
        {p | p.1 + c.val ≠ 0} := contDiffOn_fst.add contDiffOn_const
    have ht := ((hu.inner ℝ contDiffOn_snd).div (hu.norm_sq ℝ)
      (fun p hp => pow_ne_zero 2 (norm_ne_zero_iff.mpr hp))).smul hu
    exact (ht.add ht).sub contDiffOn_snd
  refine ⟨F, hs, ?_, ?_⟩
  · apply Continuous.measurable
    apply hs.continuousOn.comp_continuous
      (show Continuous (fun p : (↥(Metric.ball c 2)) × E n => (p.1.val.val, p.2)) by fun_prop)
    intro p
    change p.1.val.val + c.val ≠ 0
    intro he
    have hd : dist p.1.val.val c.val < 2 := p.1.property
    rw [dist_eq_norm, eq_neg_of_add_eq_zero_left he, show -c.val - c.val = -(c.val + c.val) by abel, ← two_smul ℝ,
      norm_neg, norm_smul, unitNorm] at hd
    norm_num at hd
  intro v _
  have hi : Function.Involutive (A v.val) := Submodule.reflection_involutive _
  have hc : A v.val c.val = v.val := by
    have h := Submodule.reflection_sub (v := v.val) (w := -c.val)
      (by rw [norm_neg, unitNorm, unitNorm])
    rw [sub_neg_eq_add, Submodule.reflection_orthogonal_apply, neg_inj] at h
    exact hi.eq_iff.mpr h.symm
  refine ⟨A v.val, hc, fun _ => rfl, hi, ?_⟩
  have hm : (perp c).map (A v.val).toLinearEquiv.toLinearMap = perp v := by
    unfold perp
    rw [Submodule.map_orthogonal_equiv, Submodule.map_span, Set.image_singleton]
    change (Submodule.span ℝ {A v.val c.val}).orthogonal = _
    rw [hc]
  exact ⟨((A v.val).submoduleMap (perp c)).trans
    (LinearIsometryEquiv.ofEq _ _ hm), fun _ => rfl⟩

end JointExpansions.AN16.OrthogonalCoordinates
