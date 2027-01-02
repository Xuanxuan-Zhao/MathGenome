import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.LogicalRealizers
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.InductionRealizers

namespace PC2D1.FND04.Realizability
open Arithmetic Deductions PairData

/-- The assignment is supplied in any fixed order covering the free variables.
The second tuple follows the context order, with one value per label. -/
def uniformArithmeticExpected : Prop :=
  ∀ (Γ : Context (lang []) true) (C : HA.Form []),
    Distinct Γ → HA.HA {B | ∃ i, (i, B) ∈ Γ} C →
    ∀ xs : List Nat, (∀ x ∈ C.fv, x ∈ xs) →
      (∀ h ∈ Γ, ∀ x ∈ h.2.fv, x ∈ xs) →
      ∃ e : Nat, ∀ (p : Bool) (ρ r : Nat → Nat),
        (∀ h ∈ Γ, realizes p ρ (r h.1) h.2) →
        ∃ v ∈ Kleene.app e (pairT (tupleT (xs.map ρ)) (tupleT ((Γ.map Prod.fst).map r))),
          realizes p ρ v C

end PC2D1.FND04.Realizability
