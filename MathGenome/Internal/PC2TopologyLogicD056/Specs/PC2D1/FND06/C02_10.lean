import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Analytic
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C02_10a

namespace PC2D1.FND06.C02_10.Expected
open TopologicalSpace Analytic
universe u v

def compact_complete : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [PolishSpace X] [Uncountable X],
    ∃ _p : PolishSpace (Compacts X),
      coanalytic {K : Compacts X | (K : Set X).Countable} ∧
      ∀ {Y : Type v} [TopologicalSpace Y] [PolishSpace Y] [ZeroDimensionalSpace Y]
        (A : Set Y), coanalytic A →
        ∃ f : Y → Compacts X, Continuous f ∧ A = f ⁻¹' {K | (K : Set X).Countable}

def closed_complete : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [PolishSpace X] [Uncountable X],
    ∃ _s : StandardBorelSpace (Closeds X),
      standardCoanalytic {F : Closeds X | (F : Set X).Countable} ∧
      ∀ {Y : Type v} [MeasurableSpace Y] [StandardBorelSpace Y]
        (A : Set Y), standardCoanalytic A →
        ∃ f : Y → Closeds X, Measurable f ∧ A = f ⁻¹' {F | (F : Set X).Countable}

end PC2D1.FND06.C02_10.Expected
