import Mathlib.Topology.Algebra.Group.Defs
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.BaireAlgebra

namespace PC2D1.FND06.BaireGroupSpec

universe u

def isMeagre_sUnion_disjoint_open : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (S : Set (Set X)),
    S.PairwiseDisjoint id → (∀ U ∈ S, IsOpen U ∧ IsMeagre U) → IsMeagre (⋃₀ S)

def not_isMeagre_open_of_nonmeagre : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {A : Set G}, ¬ IsMeagre A → ∀ {U : Set G}, IsOpen U → U.Nonempty → ¬ IsMeagre U

end PC2D1.FND06.BaireGroupSpec
