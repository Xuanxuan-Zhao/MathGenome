import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.AN18_C01_FIVE_BALLS
import Mathlib.MeasureTheory.Covering.Vitali

open Metric Set

namespace A056

/-- Selection with fivefold dilates, AN-18-01, Lemma 1.4. -/
theorem fiveBalls {d : ℕ} {ι : Type*} (t : Set ι) (x : ι → E d) (r : ι → ℝ) (R : ℝ)
    (hpos : ∀ i ∈ t, 0 < r i) (hbound : ∀ i ∈ t, r i ≤ R) :
    ∃ u ⊆ t, u.Countable ∧ (u.PairwiseDisjoint fun i => ball (x i) (r i)) ∧
      (⋃ i ∈ t, ball (x i) (r i)) ⊆ ⋃ i ∈ u, ball (x i) (5 * r i) := by
  obtain ⟨u, hut, hd, hc⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball t x r R hbound 5 (by norm_num)
  refine ⟨u, hut, hd.countable_of_isOpen (fun _ _ => isOpen_ball)
    (fun i hi => ⟨x i, mem_ball_self (hpos i (hut hi))⟩), hd, ?_⟩
  refine iUnion₂_subset fun i hi => ?_
  obtain ⟨j, hj, hij⟩ := hc i hi
  exact fun _ hy => mem_iUnion₂.mpr ⟨j, hj, hij hy⟩

end A056
