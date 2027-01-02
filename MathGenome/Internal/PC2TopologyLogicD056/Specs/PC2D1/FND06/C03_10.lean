import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.BaireGroup
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Topology.Bases

namespace PC2D1.FND06.C03_10Spec
open scoped Pointwise Topology
universe u v

def inv_mul_mem_nhds_one_of_nonmeagre : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {A : Set G}, ¬ IsMeagre A → BaireMeasurableSet A → A⁻¹ * A ∈ 𝓝 (1 : G)

def continuous_of_baire_preimages : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [BaireSpace G]
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [TopologicalSpace.SeparableSpace H] (f : G →* H),
    (∀ U : Set H, IsOpen U → BaireMeasurableSet (f ⁻¹' U)) → Continuous f

end PC2D1.FND06.C03_10Spec
