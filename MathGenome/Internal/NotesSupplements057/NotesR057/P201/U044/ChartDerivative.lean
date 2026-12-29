import MathGenome.Internal.LinearPDE.P201.Elliptic.ChartSchauder
import MathGenome.Internal.LinearPDE.P201.Common.SpatialInterfaces
import Mathlib.Analysis.Calculus.FDeriv.Extend

open P201 Set Metric Filter
open P201.Elliptic.ChartSchauder P201.Elliptic.HalfSpaceLift
open P201Specs.Elliptic.ConstantSchauder P201Specs.Elliptic.HalfSpaceLift
open scoped Topology

namespace NotesR057.P201.U044

/- R057-P2-01-044. Transport the convex extension lemma through a local
coordinate change. Only the restriction of the inverse to a patch is used. -/
private theorem transportDerivative {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : X → E} {J : X → X →L[ℝ] E} {U S V : Set X} {z : X}
    (hF : ContinuousOn F (closure U)) (hJ : ContinuousOn J (closure U))
    (hd : ∀ x ∈ U, HasFDerivAt F (J x) x)
    (e : X ≃ X) (hc : Convex ℝ S) (ho : IsOpen S)
    (he : ∀ x ∈ closure S, ContDiffAt ℝ 2 e x)
    (hi : DifferentiableAt ℝ e.symm z)
    (hm : MapsTo e S U) (hmc : MapsTo e (closure S) (closure U))
    (hv : V ∈ 𝓝[closure U] z) (hz : z ∈ V)
    (hb : MapsTo e.symm V (closure S)) :
    HasFDerivWithinAt F (J z) (closure U) z := by
  have hd' : ∀ x ∈ S, HasFDerivAt (F ∘ e) ((J (e x)).comp (fderiv ℝ e x)) x :=
    fun x hx => (hd _ (hm hx)).comp x
      ((he x (subset_closure hx)).differentiableAt (by norm_num)).hasFDerivAt
  have hec : ContinuousOn e (closure S) :=
    fun x hx => (he x hx).continuousAt.continuousWithinAt
  have hx := hb hz
  have hp : HasFDerivWithinAt (F ∘ e)
      ((J (e (e.symm z))).comp (fderiv ℝ e (e.symm z))) (closure S) (e.symm z) := by
    refine hasFDerivWithinAt_closure_of_tendsto_fderiv
      (fun y hy => (hd' y hy).differentiableAt.differentiableWithinAt) hc ho
      (fun y hy => ((hF.comp hec hmc) y hy).mono subset_closure) ?_
    have hlim := (((hJ.comp hec hmc) _ hx).mono subset_closure).clm_comp
      ((he _ hx).continuousAt_fderiv (by norm_num)).continuousWithinAt
    apply hlim.tendsto.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hd' y hy).fderiv.symm
  have hback := (hp.comp z hi.hasFDerivAt.hasFDerivWithinAt hb).mono_of_mem_nhdsWithin hv
  have hId : (e ∘ e.symm : X → X) = id := by funext x; simp
  have hcomp := fderiv_comp z ((he _ hx).differentiableAt (by norm_num)) hi
  rw [hId, fderiv_id] at hcomp
  rw [Function.comp_assoc, hId, Function.comp_id, ContinuousLinearMap.comp_assoc,
      ← hcomp, Equiv.apply_symm_apply, ContinuousLinearMap.comp_id] at hback
  exact hback

/-- R057-P2-01-044. A continuous extension of the interior derivative is a
derivative within the closure, including at the endpoints in dimension one. -/
theorem chartDerivative {m : ℕ} {Ω : Domain (m + 1)} (hΩ : HasCkBoundary Ω 2)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Space (m + 1) → E} {J : Space (m + 1) → Space (m + 1) →L[ℝ] E}
    (hF : ContinuousOn F (closure (Ω : Set (Space (m + 1)))))
    (hJ : ContinuousOn J (closure (Ω : Set (Space (m + 1)))))
    (hd : ∀ x ∈ Ω, HasFDerivAt F (J x) x)
    (z : Space (m + 1)) (hz : z ∈ closure (Ω : Set (Space (m + 1)))) :
    HasFDerivWithinAt F (J z) (closure (Ω : Set (Space (m + 1)))) z := by
  by_cases h : z ∈ Ω
  · exact (hd z h).hasFDerivWithinAt
  have hf : z ∈ frontier (Ω : Set (Space (m + 1))) := ⟨hz, fun hi => h (interior_subset hi)⟩
  let g := graphFrame m
  have hgf : g.symm z ∈ frontier (g.toHomeomorph ⁻¹' (Ω : Set _)) := by
    rw [← g.toHomeomorph.preimage_frontier]
    change g (g.symm z) ∈ frontier (Ω : Set _)
    rwa [g.apply_symm_apply]
  obtain ⟨C, hC, hγ⟩ := hΩ _ hgf
  have hcenter : chartPoint C = z := by
    unfold chartPoint
    rw [hC]
    exact g.apply_symm_apply z
  subst z
  change ContDiffOn ℝ 2 C.graphFunction (ball C.center C.radius) at hγ
  obtain ⟨ρ, R, r, hρ, _, _, _, _, hr, _, hregion, hm, hb⟩ :=
    exists_chart_scales C hγ isOpen_univ (mem_univ _)
  have hsub : closure (halfBall m r) ⊆ halfBallWithFace m (2 * r) := by
    intro x hx
    have ha : x ∈ closure (ball 0 r) ∩ closure (openHalfSpace m) :=
      closure_inter_subset hx
    rw [closure_ball _ hr.ne', closure_openHalfSpace] at ha
    exact ⟨closedBall_subset_ball (by linarith : r < 2 * r) ha.1, ha.2⟩
  have hface : halfBallWithFace m r ⊆ closure (halfBall m r) := by
    unfold halfBallWithFace halfBall
    rw [← closure_openHalfSpace]
    exact isOpen_ball.inter_closure
  have hi : (C.frame.symm ((graphFrame m).symm (chartPoint C))).ofLp.1 ∈
      ball C.center C.radius := by
    simp only [chartPoint, LinearIsometryEquiv.symm_apply_apply,
      AffineIsometryEquiv.symm_apply_apply, P102.U4.GraphPieces.graph, WithLp.ofLp_toLp]
    exact mem_ball_self C.radius_pos
  refine transportDerivative (S := halfBall m r)
    (V := closure (Ω : Set (Space (m + 1))) ∩ ball (chartPoint C) ρ)
    hF hJ hd (chartParametrization C)
    ((convex_ball _ _).inter (convex_openHalfSpace m))
    (isOpen_ball.inter (isOpen_openHalfSpace m))
    (fun x hx => chartParametrization_contDiffAt C hγ (hregion (hsub hx).1).1)
    ((chartParametrization_symm_contDiffAt C hγ hi).differentiableAt (by norm_num))
    ?_ (fun _ hx => (hm (hsub hx)).1)
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hρ)))
    ⟨hz, mem_ball_self hρ⟩ (fun _ hx => hface (hb hx))
  intro x hx
  exact (chartParametrization_mem_domain_iff C (hregion (hsub (subset_closure hx)).1)).mpr hx.2

end NotesR057.P201.U044
