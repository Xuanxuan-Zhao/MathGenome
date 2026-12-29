import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D11.U163.Limits
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Order.LeftRightNhds

/-! R057-D11-163. Countable changes and existing one-sided limits. -/

open Filter Set
open scoped Topology

namespace NotesR057.D11.U163

variable {E : Type} [TopologicalSpace E] [T2Space E] {F G : ℝ → E}
  {s : Set ℝ} {x : ℝ} {a b : E}

private theorem limit_eq_of_open_subsets {l : Filter ℝ}
    (hs : s.Countable) (h : EqOn F G sᶜ)
    (hf : Tendsto F l (𝓝 a)) (hg : Tendsto G l (𝓝 b))
    (hl : ∀ U ∈ l, ∃ V : Set ℝ, IsOpen V ∧ V.Nonempty ∧ V ⊆ U) : a = b := by
  apply tendsto_nhds_unique_of_frequently_eq hf hg
  refine frequently_iff.mpr ?_
  intro U hU
  obtain ⟨V, ho, hn, hsub⟩ := hl U hU
  obtain ⟨y, hy, hys⟩ := (hs.dense_compl ℝ).inter_open_nonempty V ho hn
  exact ⟨y, hsub hy, h hys⟩

theorem leftLimit_eq_of_countable (hs : s.Countable) (h : EqOn F G sᶜ)
    (hf : Tendsto F (𝓝[<] x) (𝓝 a)) (hg : Tendsto G (𝓝[<] x) (𝓝 b)) : a = b := by
  apply limit_eq_of_open_subsets hs h hf hg
  intro U hU
  obtain ⟨u, hu, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hU
  exact ⟨Ioo u x, isOpen_Ioo, nonempty_Ioo.mpr hu, hsub⟩

theorem rightLimit_eq_of_countable (hs : s.Countable) (h : EqOn F G sᶜ)
    (hf : Tendsto F (𝓝[>] x) (𝓝 a)) (hg : Tendsto G (𝓝[>] x) (𝓝 b)) : a = b := by
  apply limit_eq_of_open_subsets hs h hf hg
  intro U hU
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
  exact ⟨Ioo x u, isOpen_Ioo, nonempty_Ioo.mpr hu, hsub⟩

theorem atBotLimit_eq_of_countable (hs : s.Countable) (h : EqOn F G sᶜ)
    (hf : Tendsto F atBot (𝓝 a)) (hg : Tendsto G atBot (𝓝 b)) : a = b := by
  apply limit_eq_of_open_subsets hs h hf hg
  intro U hU
  obtain ⟨u, hu⟩ := mem_atBot_sets.mp hU
  exact ⟨Iio u, isOpen_Iio, nonempty_Iio, fun y hy => hu y (le_of_lt hy)⟩

end NotesR057.D11.U163
