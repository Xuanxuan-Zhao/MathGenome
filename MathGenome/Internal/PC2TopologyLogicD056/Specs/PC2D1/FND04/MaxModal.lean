import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.ModalProof

namespace PC2D1.FND04.Modal

def Consistent (E Γ : Set Formula) : Prop := ¬ LocalProof E Γ .bot

def MaximalConsistent (E Γ : Set Formula) : Prop :=
  Consistent E Γ ∧ ∀ Δ, Γ ⊆ Δ → Consistent E Δ → Δ ⊆ Γ

namespace Expected

def finiteSupport : Prop :=
  ∀ {E Γ : Set Formula} {A : Formula}, LocalProof E Γ A →
    ∃ s : Finset Formula, (↑s : Set Formula) ⊆ Γ ∧ LocalProof E ↑s A

def extendMaximal : Prop :=
  ∀ {E Γ : Set Formula}, Consistent E Γ → ∃ Δ, Γ ⊆ Δ ∧ MaximalConsistent E Δ

def closed : Prop :=
  ∀ {E Γ : Set Formula} {A : Formula}, MaximalConsistent E Γ → LocalProof E Γ A → A ∈ Γ

def decideSign : Prop :=
  ∀ {E Γ : Set Formula}, MaximalConsistent E Γ → ∀ A : Formula,
    (A ∈ Γ ∨ A.neg ∈ Γ) ∧ ¬ (A ∈ Γ ∧ A.neg ∈ Γ)

def booleanMembership : Prop :=
  ∀ {E Γ : Set Formula}, MaximalConsistent E Γ →
    Formula.bot ∉ Γ ∧ Formula.top ∈ Γ ∧
    (∀ A : Formula, A.neg ∈ Γ ↔ A ∉ Γ) ∧
    (∀ A B : Formula, A.conj B ∈ Γ ↔ A ∈ Γ ∧ B ∈ Γ) ∧
    (∀ A B : Formula, A.disj B ∈ Γ ↔ A ∈ Γ ∨ B ∈ Γ) ∧
    (∀ A B : Formula, A.imp B ∈ Γ ↔ (A ∈ Γ → B ∈ Γ)) ∧
    (∀ A B : Formula, A.iff B ∈ Γ ↔ (A ∈ Γ ↔ B ∈ Γ))

end Expected
end PC2D1.FND04.Modal
