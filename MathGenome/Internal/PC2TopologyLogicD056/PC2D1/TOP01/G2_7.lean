import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.G2_7
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.Cube
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.Grid
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.G2_1
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.G2_2

namespace PC2D1.TOP01.G2_7
open Covers DimValue Grid

private theorem sup_upper_bound {n : ℕ} (S : Set (Fin n → ℝ)) [CompactSpace S] :
    DimLE S n := by
  classical
  apply (dimLE_iff_small_open_covers S n).mpr
  intro ε hε
  let h := ε / 2
  have hh : 0 < h := half_pos hε
  obtain ⟨ho, hc, hd, hb⟩ := Grid.cover (n := n) hh
  let U : Index n → Set S := fun p => Subtype.val ⁻¹' thick h p
  have hu : OpenCover U := by
    refine ⟨fun x => ?_, fun p => (ho p).preimage continuous_subtype_val⟩
    change ∃ p : Index n, x.val ∈ thick h p
    exact Set.mem_iUnion.mp (show x.val ∈ ⋃ p : Index n, thick h p by rw [hc]; trivial)
  -- At any point the type of a piece determines its index uniquely.
  have hord : OrderLE U (n + 1) := by
    intro x s hs
    have hinj : Set.InjOn kind (s : Set (Index n)) := by
      intro p hp q hq he
      by_contra hne
      exact Set.disjoint_left.mp (hd p q he hne) (hs p hp) (hs q hq)
    rw [← Finset.card_image_of_injOn hinj]
    simpa using Finset.card_le_univ (s.image kind)
  obtain ⟨t, ht⟩ := finite_subcover isCompact_univ U hu
  let e := (Fintype.equivFin ↥t).symm
  let f : Fin (Fintype.card ↥t) ↪ Index n :=
    e.toEmbedding.trans (Function.Embedding.subtype (· ∈ t))
  refine ⟨_, U ∘ f, ⟨?_, fun i => hu.2 (f i)⟩, hord.comp_embedding f, ?_⟩
  · intro x
    obtain ⟨p, hp, hxp⟩ := ht x
    obtain ⟨i, hi⟩ := e.surjective ⟨p, hp⟩
    refine ⟨i, ?_⟩
    change x ∈ U (e i).val
    rw [hi]
    exact hxp
  · intro i
    have hlt : 3 * h / 2 < ε := by unfold h; linarith
    refine lt_of_le_of_lt (Metric.diam_le_of_forall_dist_le (by linarith : 0 ≤ 3 * h / 2) ?_) hlt
    exact fun x hx y hy => hb (f i) x.val hx y.val hy

/-- TOP-01, Theorem 2.7. The grid argument includes the empty set and zero dimensions. -/
theorem euclidean_upper_bound {n : ℕ} {K : Set (Ambient n)} (hK : IsCompact K) :
    DimLE K n := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : CompactSpace (ambientHomeomorph n '' K) :=
    isCompact_iff_compactSpace.mp (compact_coordinate_image hK)
  exact (G2_1.dimLE_homeomorph (subsetHomeomorph K) n).mpr (sup_upper_bound _)

end PC2D1.TOP01.G2_7
