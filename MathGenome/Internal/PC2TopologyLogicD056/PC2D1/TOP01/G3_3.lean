import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.G3_3
import Mathlib.Topology.Connected.Clopen

namespace PC2D1.TOP01

theorem finiteChains {X : Type*} [MetricSpace X] {U : Set X} (hU : IsConnected U)
    {δ : ℝ} (hδ : 0 < δ) (a b : U) : ∃ l : List U,
      l.head? = some a ∧ l.getLast? = some b ∧
      l.IsChain (fun x y => dist x y < δ) := by
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hU.isPreconnected
  let S : Set U := {z | ∃ l : List U, l.head? = some a ∧ l.getLast? = some z ∧
    l.IsChain (fun x y => dist x y < δ)}
  have start : a ∈ S := ⟨[a], rfl, rfl, by simp⟩
  have step {x y : U} (hx : x ∈ S) (hxy : dist x y < δ) : y ∈ S := by
    obtain ⟨l, ha, hx', hc⟩ := hx
    refine ⟨l ++ [y], ?_, by simp, hc.append (by simp) ?_⟩
    · simp [List.head?_append, ha]
    · simpa [hx'] using hxy
  have hopen : IsOpen S := by
    refine Metric.isOpen_iff.mpr fun x hx => ⟨δ, hδ, ?_⟩
    intro y hy
    exact step hx (by rw [dist_comm]; exact hy)
  have hclosed : IsClosed S := by
    refine isOpen_compl_iff.mp (Metric.isOpen_iff.mpr fun x hx => ⟨δ, hδ, ?_⟩)
    intro y hy hyS
    exact hx (step hyS hy)
  have hS : IsClopen S := ⟨hclosed, hopen⟩
  change b ∈ S
  rw [hS.eq_univ ⟨a, start⟩]
  exact Set.mem_univ b

end PC2D1.TOP01
