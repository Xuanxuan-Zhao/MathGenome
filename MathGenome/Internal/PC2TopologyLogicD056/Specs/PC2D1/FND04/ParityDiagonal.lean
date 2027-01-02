import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Kleene

namespace PC2D1.FND04.ParityDiagonal
open Nat.Partrec (Code)

def FirstHit (c : Code) (a k j : ℕ) : Prop :=
  j ∈ Code.evaln k c a ∧ ∀ l < k, Code.evaln l c a = none

def Spec.diagonal : Prop :=
  ∀ b : ℕ → Part ℕ, Partrec b →
    ∃ c : Code, c.eval = b ∧
      ∃ (a : ℕ) (α : ℕ → ℕ), Computable α ∧
        (∀ n, Kleene.app a n = Part.some (α n)) ∧
        (∀ n, α n = 0 ∨ α n = 1) ∧
        (∀ m n, α m = 1 → α n = 1 → m = n) ∧
        (∀ n, α n = 1 ↔ ∃ k j, FirstHit c a k j ∧ j < 2 ∧ n = 2*k+j) ∧
        (∀ j, j ∈ b a → j < 2 → ∃ k, FirstHit c a k j ∧ α (2*k+j) = 1)

end PC2D1.FND04.ParityDiagonal
