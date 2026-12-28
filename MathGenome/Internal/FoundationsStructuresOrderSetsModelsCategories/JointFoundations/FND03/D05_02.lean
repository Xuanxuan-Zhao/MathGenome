import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.D04_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.D05_02
import Mathlib.Topology.Sequences

namespace JointFoundations.FND03.Sorted
open Filter Topology
universe i w
variable {I : Type i} (U : Ultrafilter I)

theorem nearStandardAt_unique {X : Type w} [MetricSpace X]
    (ξ : Star U X) (x y : X) (hx : NearStandardAt U ξ x) (hy : NearStandardAt U ξ y) :
    x = y :=
  tendsto_nhds_unique (Metric.tendsto_nhds.mpr hx) (Metric.tendsto_nhds.mpr hy)

theorem compact_iff_nearStandard (hU : CountablyIncomplete U)
    {X : Type w} [MetricSpace X] [Nonempty X] :
    IsCompact (Set.univ : Set X) ↔ ∀ ξ : Star U X, ∃ x : X, NearStandardAt U ξ x := by
  constructor
  · intro hc ξ
    obtain ⟨x, _, hx⟩ := hc.ultrafilter_le_nhds' (U.map (rep U.toFilter ξ)) univ_mem
    exact ⟨x, Metric.tendsto_nhds.mp (show Tendsto (rep U.toFilter ξ) U.toFilter (𝓝 x) from hx)⟩
  · intro h
    obtain ⟨ν, hν⟩ := exists_infiniteHyperNat U hU
    let k : I → ℕ := rep U.toFilter ν
    have hk : Tendsto k U.toFilter atTop :=
      tendsto_atTop.2 fun n => (hν n).mono fun _ hlt => hlt.le
    apply IsSeqCompact.isCompact
    intro s _
    -- The extended sequence at ν is represented by s ∘ k.
    obtain ⟨x, hx⟩ := h (starClass U (s ∘ k))
    have he : rep U.toFilter (starClass U (s ∘ k)) =ᶠ[U.toFilter] s ∘ k :=
      rep_class U.toFilter (D := fun _ => X) (s ∘ k)
    have ht : Tendsto (s ∘ k) U.toFilter (𝓝 x) :=
      (Metric.tendsto_nhds.mpr hx).congr' he
    have hcl : MapClusterPt x atTop s := MapClusterPt.of_comp hk ht.mapClusterPt
    exact ⟨x, Set.mem_univ _, hcl.tendsto_subseq⟩

end JointFoundations.FND03.Sorted
