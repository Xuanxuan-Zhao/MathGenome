import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.BinaryLanguage
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D01_03

namespace PC2D1.FND04.BinaryLanguage
open BinaryTheory PairData

def validatesAxiomsExpected : Prop :=
  ∀ B ∈ BinaryTheory.axioms, ∃ e : Nat, ∀ ρ, realizes ρ e B

/-- In any finite ordering of the parameters, every choice of names works.
The second tuple is in context order. -/
def uniformBinaryExpected : Prop :=
  ∀ (Γ : Context) (C : Form), (Γ.map Prod.fst).Nodup →
    HA_bin {B | ∃ i, (i,B) ∈ Γ} C →
    ∀ xs : List BinaryTheory.Name, (∀ p ∈ C.fv, p ∈ xs) →
      (∀ h ∈ Γ, ∀ p ∈ h.2.fv, p ∈ xs) →
      ∃ e : Nat, ∀ (ρ : Env) (names : BinaryTheory.Name → Nat) (r : Nat → Nat),
        (∀ p ∈ xs, Names p.1 (names p) (ρ p.1 p.2)) →
        (∀ h ∈ Γ, realizes ρ (r h.1) h.2) →
        ∃ v ∈ Kleene.app e (pairT (tupleT (xs.map names)) (tupleT ((Γ.map Prod.fst).map r))),
          realizes ρ v C

end PC2D1.FND04.BinaryLanguage
