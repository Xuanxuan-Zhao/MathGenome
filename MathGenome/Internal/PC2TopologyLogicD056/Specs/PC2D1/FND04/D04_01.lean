import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.ModalProof

namespace PC2D1.FND04.Modal.Expected

universe u

def localSound : Prop :=
  ∀ {E Γ : Set Formula} {A : Formula}, LocalProof E Γ A →
    LocalConsequence.{u} (fun F => ∀ B ∈ E, F.Valid B) Γ A

def kSound : Prop :=
  ∀ {Γ : Set Formula} {A : Formula}, LocalProof K Γ A →
    LocalConsequence.{u} (fun _ => True) Γ A

def deduction : Prop :=
  ∀ {E Γ : Set Formula} {A B : Formula},
    LocalProof E (insert A Γ) B ↔ LocalProof E Γ (.imp A B)

def boxPremises : Prop :=
  ∀ {E Γ : Set Formula} {B : Formula}, LocalProof E Γ B →
    LocalProof E (Formula.box '' Γ) (.box B)

def localNecFails : Prop :=
  ∀ p : Atom, ¬ LocalProof K {Formula.atom p} (.box (.atom p))

end PC2D1.FND04.Modal.Expected
