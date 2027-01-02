import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Analytic

namespace PC2D1.FND06.C02_04.Expected
open PC2D1.FND06.Analytic
universe u v

def universal_analytic : Prop :=
  ∀ (X : Type u) (Y : Type v) [TopologicalSpace X] [PolishSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [Uncountable Y],
    ∃ U : Set (Y × X), analytic U ∧
      ∀ A : Set X, analytic A ↔ ∃ y : Y, A = {x | (y, x) ∈ U}

def exists_analytic_not_borel : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [PolishSpace X] [Uncountable X],
    ∃ A : Set X, analytic A ∧ ¬ @MeasurableSet X (borel X) A

end PC2D1.FND06.C02_04.Expected
