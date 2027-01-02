import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Enumeration

namespace PC2D1.FND05.C02_04.Spec
open Register Enumeration

def rice : Prop :=
  ∀ P : Set (ℕ → Part ℕ), (∃ f ∈ P, Partrec f) → (∃ g ∉ P, Partrec g) →
    ¬ DecidableSet (indexSet P)

def graphInvariant : Prop :=
  ∀ (P : Set (ℕ → Part ℕ)) (e d : ℕ),
    (∀ x y, y ∈ phi e x ↔ y ∈ phi d x) →
    (e ∈ indexSet P ↔ d ∈ indexSet P)

def parityExample : Prop :=
  ∃ e d : ℕ, phi e = phi d ∧
    (decodeProgram e).length % 2 = 0 ∧ (decodeProgram d).length % 2 = 1

end PC2D1.FND05.C02_04.Spec
