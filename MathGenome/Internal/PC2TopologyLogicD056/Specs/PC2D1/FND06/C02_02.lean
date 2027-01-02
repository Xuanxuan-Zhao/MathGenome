import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Analytic

namespace PC2D1.FND06.C02_02.Expected
open PC2D1.FND06.Analytic
universe u v

def separation : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] {A B : Set X},
    standardAnalytic A → standardAnalytic B → Disjoint A B →
    ∃ C : Set X, MeasurableSet C ∧ A ⊆ C ∧ Disjoint C B

def borel_iff : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] (A : Set X),
    MeasurableSet A ↔ standardAnalytic A ∧ standardAnalytic Aᶜ

def graph_test : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    {Y : Type v} [MeasurableSpace Y] [StandardBorelSpace Y] (f : X → Y),
    Measurable f ↔ standardAnalytic {p : X × Y | f p.1 = p.2}

end PC2D1.FND06.C02_02.Expected
