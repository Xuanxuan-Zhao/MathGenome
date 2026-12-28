import Mathlib.Logic.Embedding.Basic

namespace Specs.JointFoundations.FND01.C03_05

universe u v w x

def comparisonRefl : Prop :=
  ∀ (A : Type u), Nonempty (A ↪ A)

def comparisonTrans : Prop :=
  ∀ (A : Type u) (B : Type v) (C : Type w),
    Nonempty (A ↪ B) → Nonempty (B ↪ C) → Nonempty (A ↪ C)

def comparisonAntisymm : Prop :=
  ∀ (A : Type u) (B : Type v),
    Nonempty (A ↪ B) → Nonempty (B ↪ A) → Nonempty (A ≃ B)

def comparisonCongr : Prop :=
  ∀ (A : Type u) (B : Type v) (A' : Type w) (B' : Type x),
    Nonempty (A ≃ A') → Nonempty (B ≃ B') →
    (Nonempty (A ↪ B) ↔ Nonempty (A' ↪ B'))

def sumProdCongr : Prop :=
  ∀ (A : Type u) (B : Type v) (A' : Type w) (B' : Type x),
    Nonempty (A ≃ A') → Nonempty (B ≃ B') →
    Nonempty ((A ⊕ B) ≃ (A' ⊕ B')) ∧ Nonempty ((A × B) ≃ (A' × B'))

def sumProdMono : Prop :=
  ∀ (A : Type u) (B : Type v) (A' : Type w) (B' : Type x),
    Nonempty (A ↪ A') → Nonempty (B ↪ B') →
    Nonempty ((A ⊕ B) ↪ (A' ⊕ B')) ∧ Nonempty ((A × B) ↪ (A' × B'))

def finiteSumProd : Prop :=
  ∀ (A : Type u) (B : Type v) (m n : ℕ),
    Nonempty (A ≃ Fin m) → Nonempty (B ≃ Fin n) →
    Nonempty ((A ⊕ B) ≃ Fin (m + n)) ∧ Nonempty ((A × B) ≃ Fin (m * n))

end Specs.JointFoundations.FND01.C03_05
