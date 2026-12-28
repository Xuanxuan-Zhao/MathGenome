import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.ValuedSyntax

namespace JointFoundations.FND03.Pas
open Sorted ValuedSyntax Valued
universe u

/-- In the original signature, all remaining binders range over the two
lower sorts. Free variables may have any of the three sorts. -/
def Relative {V : Type} {τ : V → VFSort} :
    ∀ {Γ}, BFormula (signature true) τ Γ → Prop
  | _, .imp p q => Relative p ∧ Relative q
  | _, .ex s p => s ≠ VFSort.field ∧ Relative p
  | _, _ => True

def relativeQEType : Prop :=
  ∀ (n : ℕ) (τ : Fin n → VFSort) (p : Formula (signature true) τ),
    ∃ q : Formula (signature true) τ, Relative q ∧
      ∀ {K : Type u} [Field K] (A : ValuationSubring K) [CharZero (Residue A)],
        Henselian A → ∀ (ac : Angular A) (x : Assignment (denefPas A ac) τ),
          Holds (denefPas A ac) q x ↔ Holds (denefPas A ac) p x

end JointFoundations.FND03.Pas
