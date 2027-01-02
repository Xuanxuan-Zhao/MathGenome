import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Stabilizer
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Analytic

namespace PC2D1.FND06.D02_01.Expected
universe u v

def borel_orbits : Prop :=
  ∀ {G : Type u} {X : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [PolishSpace G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X],
    Measurable (fun p : G × X => p.1 • p.2) →
    (∀ x : X, IsClosed (MulAction.stabilizer G x : Set G)) ∧
    (∀ x : X, MeasurableSet (MulAction.orbit G x)) ∧
    Analytic.standardAnalytic {p : X × X | p.2 ∈ MulAction.orbit G p.1}

end PC2D1.FND06.D02_01.Expected
