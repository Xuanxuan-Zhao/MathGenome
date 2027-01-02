import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.VaughtTopology

namespace PC2D1.FND06.D02_03.Expected
universe u v

def realizeBorelAction : Prop :=
  ∀ {G : Type u} {X : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [PolishSpace G] [MeasurableSpace G] [BorelSpace G] [m : MeasurableSpace X]
    [StandardBorelSpace X] [MulAction G X],
    Measurable (fun p : G × X => p.1 • p.2) →
    ∃ σ : TopologicalSpace X, @PolishSpace X σ ∧ @borel X σ = m ∧
      @ContinuousSMul G X _ _ σ

end PC2D1.FND06.D02_03.Expected
