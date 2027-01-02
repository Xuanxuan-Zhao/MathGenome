import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.PrimeWorld
import Mathlib.Data.Set.Card

namespace PC2D1.FND04.Intuitionistic.C06_02
universe u
variable {P : Type u}

def parts : Formula P → Set (Formula P)
  | .atom p => {.atom p}
  | .bot => {.bot}
  | .conj A B => insert (.conj A B) (parts A ∪ parts B)
  | .disj A B => insert (.disj A B) (parts A ∪ parts B)
  | .imp A B => insert (.imp A B) (parts A ∪ parts B)

def subformulas (Γ : Set (Formula P)) (C : Formula P) :=
  ⋃ A ∈ insert C Γ, parts A

namespace Expected

def small : Prop := ∀ {P : Type u} {Γ : Set (Formula P)} {C : Formula P},
  Γ.Finite → ¬ Derives Γ C →
  ∃ (W : Type u) (_ : PartialOrder W) (_ : Nonempty W) (V : Valuation P W) (r : W),
    Finite W ∧ Nat.card W ≤ 2 ^ (subformulas Γ C).ncard ∧
    (∀ w, r ≤ w) ∧ (∀ A ∈ Γ, r ∈ forcing V A) ∧ r ∉ forcing V C

def chain : Prop := ∀ {P : Type u} (p : P),
  let A := Formula.atom p
  ∃ V : Valuation P (Fin 2), V.atoms p = {1} ∧
    0 ∉ forcing V (A.disj A.neg) ∧ 0 ∈ forcing V A.neg.neg ∧
    0 ∉ forcing V (A.neg.neg.imp A) ∧
    ¬ Derives ∅ (A.disj A.neg) ∧ ¬ Derives ∅ (A.neg.neg.imp A)

end Expected
end PC2D1.FND04.Intuitionistic.C06_02
