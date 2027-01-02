import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C02_10a
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Effros
import Mathlib.Topology.MetricSpace.Closeds

namespace PC2D1.FND06.C02_10a
open TopologicalSpace Topology
universe u

theorem closed_sets (X : Type u) [TopologicalSpace X] [PolishSpace X] :
    StandardBorelSpace (Closeds X) ∧
    MeasurableSet {F : Closeds X | IsCompact (F : Set X)} ∧
    MeasurableSpace.comap (Compacts.toCloseds (α := X)) Effros.effrosSpace =
      borel (Compacts X) := by
  letI := Effros.standard X
  letI := upgradeIsCompletelyMetrizable X
  letI : PolishSpace (Compacts X) := by infer_instance
  letI := borel (Compacts X)
  letI : BorelSpace (Compacts X) := ⟨rfl⟩
  have hm : Measurable (Compacts.toCloseds (α := X)) := by
    apply measurable_generateFrom
    rintro _ ⟨U, hU, rfl⟩
    exact (Compacts.isOpen_inter_nonempty_of_isOpen hU).measurableSet
  have he := hm.measurableEmbedding Compacts.toCloseds_injective
  refine ⟨inferInstance, ?_, he.comap_eq⟩
  have hr : {F : Closeds X | IsCompact (F : Set X)} =
      Set.range (Compacts.toCloseds (α := X)) := by
    ext F
    constructor
    · intro h
      exact ⟨⟨F, h⟩, rfl⟩
    · rintro ⟨K, rfl⟩
      exact K.isCompact
  rw [hr]
  exact he.measurableSet_range

end PC2D1.FND06.C02_10a
