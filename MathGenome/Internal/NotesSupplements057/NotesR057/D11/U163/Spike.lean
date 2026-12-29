import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D11.U163.Spike
import MathGenome.Internal.RealAnalysis.D11.Ch12.BvOneSided
import Mathlib.Tactic.NormNum

open Set Filter D11.Ch12
open scoped Topology
namespace NotesR057.D11.U163

/-- R057-D11-163. The partition -1, 0, 1 sees both unit changes. -/
private theorem spike_lower : 2 ≤ eVariationOn spike univ := by
  let u : ℕ → ℝ := fun i => (i : ℝ) - 1
  have hu : Monotone u := fun _ _ h => sub_le_sub (Nat.cast_le.mpr h) le_rfl
  have h := eVariationOn.sum_le_of_monotoneOn_Iic (f := spike)
    (hu.monotoneOn (Iic 2)) (fun i _ => mem_univ (u i))
  norm_num [Finset.sum_range_succ, u, spike, edist_dist, Real.dist_eq] at h
  exact h

/-- R057-D11-163. Each open half-line has zero variation. -/
private theorem spike_side {s : Set ℝ} (hs : 0 ∉ s) :
    eVariationOn spike s = 0 ∧ Tendsto spike (𝓝[s] 0) (𝓝 0) := by
  have hz : ∀ x ∈ s, spike x = 0 := fun x hx =>
    by simp [spike, show x ≠ 0 from fun h => hs (h ▸ hx)]
  constructor
  · exact (eVariationOn.eq_zero_iff _).2 fun x hx y hy => by rw [hz x hx, hz y hy, edist_self]
  · exact tendsto_const_nhds.congr' (mem_of_superset self_mem_nhdsWithin
      fun x hx => (hz x hx).symm)

/-- R057-D11-163. Pointwise variation and failure of right continuity. -/
theorem spike_example :
    globalVariation spike = 2 ∧ ¬ ContinuousWithinAt spike (Ioi 0) 0 := by
  obtain ⟨hl, tl⟩ := spike_side (s := Iio 0) (by simp)
  obtain ⟨hr, tr⟩ := spike_side (s := Ioi 0) (by simp)
  constructor
  · rw [globalVariation_eq_eVariationOn]
    refine le_antisymm ?_ spike_lower
    have L := eVariationOn.eVariationOn_on_inter_Iic_eq_Iio_add_edist
      (f := spike) (l := 0) (by simpa using (inferInstance : (𝓝[<] (0 : ℝ)).NeBot))
      (mem_univ (0 : ℝ)) (by simpa using tl)
    have R := eVariationOn.eVariationOn_on_inter_Ici_eq_Ioi_add_edist
      (f := spike) (l := 0) (by simpa using (inferInstance : (𝓝[>] (0 : ℝ)).NeBot))
      (mem_univ (0 : ℝ)) (by simpa using tr)
    simp only [univ_inter, hl, hr, zero_add] at L R
    rw [← (Iic_union_Ici : Iic (0 : ℝ) ∪ Ici 0 = univ), eVariationOn.union spike isGreatest_Iic isLeast_Ici, L, R]
    norm_num [spike, edist_dist, Real.dist_eq]
  · intro hc
    have h := tendsto_nhds_unique hc.tendsto tr
    simp [spike] at h

end NotesR057.D11.U163
