import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Poly
import Mathlib.Logic.Relation

namespace PC2D1.FND04.Poly.C02_07.Expected
universe u

/-- Full reduction, with both contexts unrestricted and either typing fragment. -/
def strongNormalization : Prop :=
  ∀ {O : Type u} {s : Fragment} {Δ : Delta} {Γ : Gamma O} {M : Tm O} {A : Ty O},
    HasType s Δ Γ M A → SN M

def preservationMany : Prop :=
  ∀ {O : Type u} {s : Fragment} {Δ : Delta} {Γ : Gamma O} {M N : Tm O} {A : Ty O},
    HasType s Δ Γ M A → Relation.ReflTransGen Step M N → HasType s Δ Γ N A

def simpleNormalization : Prop :=
  ∀ {O : Type u} {Δ : Delta} {Γ : Gamma O} {M : Tm O} {A : Ty O},
    HasType .simple Δ Γ M A →
    ¬ ∃ r : Nat → Tm O, r 0 = M ∧ ∀ i, SimpleStep (r i) (r (i+1))

end PC2D1.FND04.Poly.C02_07.Expected
