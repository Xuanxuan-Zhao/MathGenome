import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.PostInduction
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.BoundedMatrix

namespace PC2D1.FND05.C03_03.Expected
open Oracle Hierarchy

def identifications : Prop :=
  PostInduction.Expected.sigmaEnumeration ∧ PostInduction.Expected.deltaDecision ∧
  BoundedMatrix.Expected.agreement ∧
  (∀ (n : ℕ) (X : Set ℕ) {k : ℕ} (A : Set (Fin k → ℕ)),
    delta n X A ↔ arithDelta n X A) ∧ BoundedMatrix.Expected.finiteLevels

def completeness : Prop :=
  ∀ (X : Set ℕ) (n : ℕ), 0 < n →
    sigma n X (unary (iterJump X n)) ∧ ¬ pi n X (unary (iterJump X n)) ∧
    (∀ A, sigma n X (unary A) → Enumeration.OneOne A (iterJump X n)) ∧
    (∀ {k : ℕ} (A : Set (Fin k → ℕ)), sigma n X A →
      Enumeration.OneOne (Enumeration.relationCode (fun x => x ∈ A)) (iterJump X n))

def strictHierarchy : Prop :=
  ∀ (X : Set ℕ) (n : ℕ), 0 < n →
    (∀ {k : ℕ} (A : Set (Fin k → ℕ)), sigma n X A ∨ pi n X A → delta (n+1) X A) ∧
    let S : Set (Set ℕ) := {A | sigma n X (unary A)}
    let P : Set (Set ℕ) := {A | pi n X (unary A)}
    let D : Set (Set ℕ) := {A | delta n X (unary A)}
    let N : Set (Set ℕ) := {A | delta (n+1) X (unary A)}
    ¬ S ⊆ P ∧ ¬ P ⊆ S ∧ D ⊂ S ∧ D ⊂ P ∧ S ∪ P ⊂ N

end PC2D1.FND05.C03_03.Expected
