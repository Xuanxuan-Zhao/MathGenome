import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.G2_8
import Mathlib.Topology.MetricSpace.HausdorffDistance

namespace PC2D1.TOP01.G2_8
universe u v

theorem subordinate_weights {X : Type u} [MetricSpace X] [Nonempty X]
    {ι : Type v} [Fintype ι] (U : ι → Set X) (hU : Covers.OpenCover U) :
    ∃ w : ι → X → ℝ, (∀ i, Continuous (w i)) ∧
      (∀ i x, w i x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x, ∑ i, w i x = 1) ∧
      ∀ i x, 0 < w i x ↔ x ∈ U i := by
  classical
  have aux (i : ι) : ∃ f : X → ℝ, Continuous f ∧ (∀ x, 0 ≤ f x) ∧
      ∀ x, 0 < f x ↔ x ∈ U i := by
    by_cases h : (U i)ᶜ.Nonempty
    · refine ⟨fun x => Metric.infDist x (U i)ᶜ, Metric.continuous_infDist_pt _,
        fun _ => Metric.infDist_nonneg, fun x => ?_⟩
      rw [← (hU.2 i).isClosed_compl.notMem_iff_infDist_pos h]
      simp
    · have hall : ∀ x, x ∈ U i := fun x => by
        by_contra hx
        exact h ⟨x, hx⟩
      exact ⟨fun _ => 1, continuous_const, fun _ => zero_le_one,
        fun x => iff_of_true zero_lt_one (hall x)⟩
  choose a hc hn hp using aux
  let s (x : X) := ∑ i, a i x
  have hs : Continuous s := continuous_finsetSum _ fun i _ => hc i
  have hpos (x : X) : 0 < s x := by
    obtain ⟨i, hi⟩ := hU.1 x
    exact Finset.sum_pos' (fun j _ => hn j x) ⟨i, Finset.mem_univ _, (hp i x).2 hi⟩
  refine ⟨fun i x => a i x / s x, fun i => (hc i).div hs (fun x => (hpos x).ne'),
    fun i x => ?_, fun x => ?_, fun i x => (div_pos_iff_of_pos_right (hpos x)).trans (hp i x)⟩
  · exact ⟨div_nonneg (hn i x) (hpos x).le, (div_le_one (hpos x)).2
      (Finset.single_le_sum (f := fun j => a j x) (fun j _ => hn j x) (Finset.mem_univ i))⟩
  · simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [← div_eq_mul_inv]
    exact div_self (hpos x).ne'

end PC2D1.TOP01.G2_8
