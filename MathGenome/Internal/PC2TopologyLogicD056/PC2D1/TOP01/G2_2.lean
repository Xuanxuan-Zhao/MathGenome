import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.G2_2
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.DimTest
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.G1_6
import Mathlib.Tactic.Linarith

namespace PC2D1.TOP01
open Covers DimValue Metric
universe u

/-- TOP-01, Proposition 2.2. Small finite open covers characterize dimension bounds. -/
theorem dimLE_iff_small_open_covers (X : Type u) [MetricSpace X] [CompactSpace X] (n : ℕ) :
    DimLE X n ↔ ∀ ε : ℝ, 0 < ε →
      ∃ (m : ℕ) (V : Fin m → Set X),
        OpenCover V ∧ OrderLE V (n + 1) ∧ ∀ i, Metric.diam (V i) < ε := by
  constructor
  · intro h ε hε
    have hr : 0 < ε / 3 := by linarith
    have hc : OpenCover (fun x : X => ball x (ε / 3)) :=
      ⟨fun x => ⟨x, mem_ball_self hr⟩, fun _ => isOpen_ball⟩
    obtain ⟨m, V, hv, href, hord⟩ :=
      (DimTest.dimLE_iff_finite_refinements X n).mp h X _ hc
    refine ⟨m, V, hv, hord, fun i => ?_⟩
    obtain ⟨x, hx⟩ := href i
    exact (diam_le_of_subset_closedBall hr.le (hx.trans ball_subset_closedBall)).trans_lt
      (by linarith)
  · intro h
    apply (DimTest.dimLE_iff_refinements.{u,0,0} X n).mpr
    intro ι U hU
    obtain ⟨δ, hδ, hsub⟩ := lebesgueNumber U hU
    obtain ⟨m, V, hv, hord, hd⟩ := h δ hδ
    let e : {i : Fin m // (V i).Nonempty} ↪ Fin m := Function.Embedding.subtype _
    refine ⟨_, V ∘ e, ⟨?_, fun i => hv.2 (e i)⟩, ?_, hord.comp_embedding e⟩
    · intro x
      obtain ⟨i, hi⟩ := hv.1 x
      exact ⟨⟨i, x, hi⟩, hi⟩
    · exact fun i => hsub (V i.val) i.property (hd i.val)

end PC2D1.TOP01
