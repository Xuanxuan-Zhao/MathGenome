import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic

namespace PC2D1.FND06.StabilizerSpec
universe u v

def closed_stabilizer : Prop :=
  ∀ {G : Type u} {X : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [PolishSpace G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X],
    Measurable (fun p : G × X => p.1 • p.2) →
    ∀ x : X, IsClosed (MulAction.stabilizer G x : Set G)

end PC2D1.FND06.StabilizerSpec
