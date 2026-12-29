import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.BoundedSeparate
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.BairePatch
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Analysis.Normed.Module.RCLike.Real

open Metric Set Filter
namespace FourVolumes.AN05

theorem bairePatch : Expected.bairePatch := by
  intro m z₀ δ W W₁ f hd ho ho₁ hc hsub hz hw
  have big : closedBall z₀ δ ⊆ ball z₀ (4 * δ) :=
    closedBall_subset_ball (by linarith)
  let S (k : ℕ) := {z ∈ closedBall z₀ δ | ∀ w ∈ closure W,
    ‖f (Fin.cons z w)‖ ≤ (k : ℝ)}
  have closed (k : ℕ) : IsClosed (S k) := by
    have eq : S k = closedBall z₀ δ ∩ ⋂ w ∈ closure W,
        {z ∈ closedBall z₀ δ | ‖f (Fin.cons z w)‖ ≤ (k : ℝ)} := by
      ext z
      simp only [S, mem_ofPred_eq, mem_inter_iff, mem_iInter]
      exact ⟨fun h => ⟨h.1, fun w h' => ⟨h.1, h.2 w h'⟩⟩,
        fun h => ⟨h.1, fun w h' => (h.2 w h').2⟩⟩
    rw [eq]
    exact isClosed_closedBall.inter (isClosed_biInter fun w h =>
      isClosed_closedBall.isClosed_le ((hz w (hsub h)).continuousOn.mono big).norm
        continuousOn_const)
  have cover : ball z₀ δ ⊆ ⋃ k, S k := by
    intro z h
    have h' := ball_subset_closedBall h
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn
      ((powerDifferentiable (hw z (big h'))).continuousOn.mono hsub)
    obtain ⟨k, hk⟩ := exists_nat_ge C
    exact mem_iUnion.mpr ⟨k, h', fun w h'' => (hC w h'').trans hk⟩
  have someInterior : ∃ k, (interior (S k)).Nonempty := by
    by_contra! hn
    have he := interior_iUnion_eq_empty_of_isClosed_nat closed (fun k => by
      rw [IsNowhereDense, (closed k).closure_eq]
      simpa using hn k)
    have h := interior_maximal cover isOpen_ball (mem_ball_self hd)
    rw [he] at h
    exact h
  obtain ⟨k, p, hp⟩ := someInterior
  obtain ⟨ε, he, hs⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  have small : ball p ε ⊆ ball z₀ δ := by
    rw [← interior_closedBall z₀ hd.ne']
    exact hs.trans (interior_mono (show S k ⊆ closedBall z₀ δ from fun _ h => h.1))
  refine ⟨p, small (mem_ball_self he), ε, he, small,
    ⟨k, fun _ h => (interior_subset (hs h)).2⟩, ?_⟩
  let U := {x : Cn (m+1) | x 0 ∈ ball p ε ∧ Fin.tail x ∈ W}
  have op : IsOpen U :=
    ((show IsOpen (ball p ε) from isOpen_ball).preimage
      (show Continuous (fun x : Cn (m+1) => x 0) from continuous_apply 0)).inter
      (ho.preimage (show Continuous (fun x : Cn (m+1) => Fin.tail x) from
        continuous_pi fun i => continuous_apply i.succ))
  apply holomorphicOfBoundedSeparate
  · intro x hx
    refine ⟨k, ?_⟩
    filter_upwards [op.mem_nhds hx] with y hy
    simpa only [Fin.cons_self_tail] using
      (interior_subset (hs hy.1)).2 (Fin.tail y) (subset_closure hy.2)
  refine ⟨op, ?_⟩
  intro x hx j
  have h₀ := big (ball_subset_closedBall (small hx.1))
  have ht := hsub (subset_closure hx.2)
  cases j using Fin.cases with
  | zero =>
    have h := (hz _ ht).differentiableAt (isOpen_ball.mem_nhds h₀)
    have eq (z : ℂ) : Function.update x 0 z = Fin.cons z (Fin.tail x) := by
      rw [← Fin.update_cons_zero (x := x 0), Fin.cons_self_tail]
    simp only [eq]
    exact h
  | succ i =>
    have h := (powerDifferentiable (hw _ h₀)).differentiableAt (ho₁.mem_nhds ht)
    have h' : DifferentiableAt ℂ (fun w : Cn m => f (Fin.cons (x 0) w))
        (Function.update (Fin.tail x) i (x i.succ)) := by
      change DifferentiableAt ℂ _ (Function.update (Fin.tail x) i (Fin.tail x i))
      rw [Function.update_eq_self]
      exact h
    simpa only [Function.comp_def, Fin.cons_update, Fin.cons_self_tail] using
      h'.comp (x i.succ) (hasDerivAt_update (Fin.tail x) i (x i.succ)).differentiableAt

end FourVolumes.AN05
