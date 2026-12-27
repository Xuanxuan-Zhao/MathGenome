import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.D02_05
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.Slices
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Operator.NNNorm

namespace JointAnalysis.AN08

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma hull_le {S : Set X} {φ : X →L[ℝ] ℝ} {α : ℝ}
    (h : ∀ y ∈ S, φ y ≤ α) : closedConvexHull ℝ S ⊆ {y | φ y ≤ α} :=
  closedConvexHull_min (fun y hy => h y hy)
    (convex_halfSpace_le φ.isLinear α) (isClosed_le φ.continuous continuous_const)

private lemma le_support {S : Set X} (hb : Bornology.IsBounded S)
    (φ : X →L[ℝ] ℝ) {x : X} (hx : x ∈ S) : φ x ≤ sSup (φ '' S) :=
  le_csSup (φ.lipschitzWith.isBounded_image hb).bddAbove (Set.mem_image_of_mem φ hx)

theorem dentableIffBall : Specs.JointAnalysis.AN08.DentableIffBall := by
  intro X _ _ S hn hb
  constructor
  · intro hd ε hε
    obtain ⟨φ, α, ha, hdia⟩ := hd.2.2 ε hε
    obtain ⟨_, ⟨x, hx, rfl⟩, hax⟩ := exists_lt_of_lt_csSup (hn.image φ) ha
    refine ⟨x, hx, fun h => hax.not_ge (hull_le (φ := φ) (α := α) ?_ h)⟩
    intro y hy
    apply le_of_not_gt
    intro hay
    have hbs : Bornology.IsBounded (sliceCut S φ α) := hb.subset fun _ hz => hz.1
    exact hy.2 (Metric.mem_ball.mpr
      ((Metric.dist_le_diam_of_mem hbs ⟨hy.1, hay⟩ ⟨hx, hax⟩).trans_lt hdia))
  · intro h
    refine ⟨hn, hb, ?_⟩
    intro ε hε
    obtain ⟨x, hx, hout⟩ := h (ε / 3) (by positivity)
    obtain ⟨φ, α, hsep, ha⟩ := geometric_hahn_banach_closed_point
      convex_closedConvexHull isClosed_closedConvexHull hout
    refine ⟨φ, α, ha.trans_le (le_support hb φ hx), ?_⟩
    have hs : sliceCut S φ α ⊆ Metric.ball x (ε / 3) := by
      intro y hy
      by_contra ho
      exact (hsep y (subset_closedConvexHull ⟨hy.1, ho⟩)).not_gt hy.2
    exact (Metric.diam_le_of_subset_closedBall (by positivity : 0 ≤ ε / 3)
      (hs.trans Metric.ball_subset_closedBall)).trans_lt (by linarith)

theorem dentableOfClosedConvex : Specs.JointAnalysis.AN08.DentableOfClosedConvex := by
  intro X _ _ h S hn hb
  obtain ⟨r, hr⟩ := hb.subset_closedBall (0 : X)
  have hbh : Bornology.IsBounded (closedConvexHull ℝ S) :=
    Metric.isBounded_closedBall.subset
      (closedConvexHull_min hr (convex_closedBall _ _) Metric.isClosed_closedBall)
  have hnh := hn.mono (subset_closedConvexHull (𝕜 := ℝ))
  have hd := h _ hnh hbh isClosed_closedConvexHull convex_closedConvexHull
  refine ⟨hn, hb, ?_⟩
  intro ε hε
  obtain ⟨φ, α, ha, hdia⟩ := hd.2.2 ε hε
  refine ⟨φ, α, ha.trans_le ?_, lt_of_le_of_lt (Metric.diam_mono ?_ ?_) hdia⟩
  · apply csSup_le (hnh.image φ)
    rintro _ ⟨y, hy, rfl⟩
    exact hull_le (fun _ hz => le_support hb φ hz) hy
  · exact fun _ hy => ⟨subset_closedConvexHull hy.1, hy.2⟩
  · exact hbh.subset fun _ hy => hy.1

end JointAnalysis.AN08
