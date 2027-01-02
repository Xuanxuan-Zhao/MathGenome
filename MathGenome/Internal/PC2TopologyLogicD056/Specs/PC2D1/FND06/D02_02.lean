import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.GroupTheory.GroupAction.Defs

namespace PC2D1.FND06.Effros.Expected
open Set MulAction
universe u v

def openness : Prop :=
  ∀ {G : Type u} {X : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [PolishSpace G] [TopologicalSpace X] [PolishSpace X] [MulAction G X]
    [ContinuousSMul G X] (x : X),
    (IsGδ (orbit G x) ↔ ¬ IsMeagre (univ : Set (orbit G x))) ∧
    (¬ IsMeagre (univ : Set (orbit G x)) ↔
      IsOpenMap (rangeFactorization fun g : G => g • x))

end PC2D1.FND06.Effros.Expected
