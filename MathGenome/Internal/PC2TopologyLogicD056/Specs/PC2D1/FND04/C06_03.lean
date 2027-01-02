import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Intuitionistic
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D04_04
import Mathlib.Data.Set.Finite.Basic

namespace PC2D1.FND04.Intuitionistic.C06_03
universe u
variable {P : Type u}

def letters : Formula P → Set P
  | .atom p => {p}
  | .bot => ∅
  | .conj A B | .disj A B | .imp A B => letters A ∪ letters B

def vocabulary (Γ : Set (Formula P)) (C : Formula P) : Set P :=
  ⋃ A ∈ insert C Γ, letters A

def translate (f : P → Modal.Atom) : Formula P → Modal.Formula
  | .atom p => .box (.atom (f p))
  | .bot => .bot
  | .conj A B => .conj (translate f A) (translate f B)
  | .disj A B => .disj (translate f A) (translate f B)
  | .imp A B => .box (.imp (translate f A) (translate f B))

namespace Expected

def translationType := {P : Type u} → (P → Modal.Atom) → Formula P → Modal.Formula
def translationValue := @translate.{u}

def numbering : Prop :=
  ∀ {P : Type u} {Γ : Set (Formula P)} (C : Formula P), Γ.Finite →
    ∃ f : P → Modal.Atom, Set.InjOn f (vocabulary Γ C)

def embedding : Prop :=
  ∀ {P : Type u} {Γ : Set (Formula P)} {C : Formula P}, Γ.Finite →
    ∀ f : P → Modal.Atom, Set.InjOn f (vocabulary Γ C) →
      (Derives Γ C ↔ Modal.LocalProof Modal.S4 (translate f '' Γ) (translate f C))

def numberedEmbedding : Prop :=
  ∀ {Γ : Set (Formula Modal.Atom)} {C : Formula Modal.Atom}, Γ.Finite →
    (Derives Γ C ↔ Modal.LocalProof Modal.S4 (translate id '' Γ) (translate id C))

end Expected
end PC2D1.FND04.Intuitionistic.C06_03
