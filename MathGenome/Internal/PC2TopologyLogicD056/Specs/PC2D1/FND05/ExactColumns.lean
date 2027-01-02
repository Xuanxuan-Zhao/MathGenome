import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.DegreeOrder

namespace PC2D1.FND05.Oracle.ExactColumns
open FND04.PairData

def Extends (n b : ℕ) (X Y : Set ℕ) : Prop :=
  ∀ k, fstT k < n ∨ k < b → (k ∈ Y ↔ k ∈ X)

def Columns (A : ℕ → Set ℕ) (X : Set ℕ) : Prop :=
  ∀ i, turingLE (A i) X ∧ ∃ b, ∀ x ≥ b, pairT i x ∈ X ↔ x ∈ A i

def Search (n b : ℕ) (X D : Set ℕ) : Prop :=
  ∃ d, ∀ x,
    ((phi d D x).Dom ↔ ∃ Y, Extends n b X Y ∧ (phi (fstT n) Y x).Dom) ∧
    ∀ y ∈ phi d D x, ∃ Y, Extends n b X Y ∧ y ∈ phi (fstT n) Y x

def Decision (n b : ℕ) (B C : Set ℕ) : Prop :=
  (∃ x y z, y ≠ z ∧
    (∀ Y, Extends n b B Y → y ∈ phi (fstT n) Y x) ∧
    (∀ Z, Extends n b C Z → z ∈ phi (sndT n) Z x)) ∨
  ∀ Y Z, Extends n b B Y → Extends n b C Z →
    ∀ x y z, y ∈ phi (fstT n) Y x → z ∈ phi (sndT n) Z x → y = z

def statement : Prop :=
  ∀ A : ℕ → Set ℕ, (∀ i, turingLE (A i) (A (i+1))) →
    ∃ B C, Columns A B ∧ Columns A C ∧
      (∀ n, ∃ b, Decision n b B C ∧ Search n b B (A n)) ∧
      ∀ e j f, computes e B f → computes j C f → functionReducible f (A (pairT e j))

end PC2D1.FND05.Oracle.ExactColumns
