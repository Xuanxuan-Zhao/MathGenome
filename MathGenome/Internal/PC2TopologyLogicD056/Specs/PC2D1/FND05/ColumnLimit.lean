import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D01_07
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C03_03

namespace PC2D1.FND05.ColumnLimit
open Oracle StageApprox TrueStages
noncomputable section
open Classical

abbrev Matrix := ℕ → ℕ → ℕ → Bool

def passes (R : Matrix) (x s b : ℕ) : Prop :=
  b = s+1 ∨ ∀ z < s+1, R x b z = true

def least (R : Matrix) (x s : ℕ) : ℕ :=
  Nat.find (show ∃ b, passes R x s b from ⟨s+1, Or.inl rfl⟩)

def test (B : Set ℕ) (s d e : ℕ) : Option ℕ :=
  let u := use (stage e (full B) e s).log
  if e ≤ s ∧ (phiStage e B e s).isSome = true ∧ u ≤ d then some u else none

def activeUse (S : ℕ → Set ℕ) (s e : ℕ) :=
  test (S s) s (lengthAt S s) e

def actual (A : Set ℕ) (e : ℕ) : ℕ :=
  if h : (runUse e (full A) e).Dom then (runUse e (full A) e).get h else 0

def high (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | x+1 => max (high f x) (f x)

def update (m : ℕ → ℕ → ℕ) (S : ℕ → Set ℕ) : Prop :=
  S 0 = ∅ ∧ ∀ s x y, Nat.pair x y ∈ S (s+1) ↔ Nat.pair x y ∈ S s ∨
    (x ≤ s ∧ y < m x s ∧ high (fun e => (activeUse S s e).getD 0) x ≤ Nat.pair x y)

def Expected.construction : Prop := ∀ J, enumerable J K →
  ∃ (R : Matrix) (S : ℕ → Set ℕ) (A : Set ℕ),
    Computable (fun p : ℕ × ℕ × ℕ => R p.1 p.2.1 p.2.2) ∧
    (∀ x, x ∈ J ↔ ∃ b, ∀ z, R x b z = true) ∧
    Computable₂ (least R) ∧ (∀ x, Monotone (least R x)) ∧
    (∀ x, x ∈ J ↔ ∃ b, ∀ s, least R x s ≤ b) ∧
    Presentation S A ∧ Enumeration.CE A ∧ update (least R) S ∧
    Computable₂ (activeUse S) ∧
    (∀ e, ∃ n, ∀ s ≥ n, s ∈ chain S A →
      (activeUse S s e).getD 0 = actual A e ∧
      ((activeUse S s e).isSome = true ↔ e ∈ jump A)) ∧
    (∀ x ∈ J, Set.Finite {y | Nat.pair x y ∈ A}) ∧
    (∀ x ∉ J, ∀ y ≥ high (actual A) x, Nat.pair x y ∈ A ∧
      ∃ s ∈ chain S A, x ≤ s ∧ y < least R x s ∧
        high (fun e => (activeUse S s e).getD 0) x ≤ Nat.pair x y)
end
end PC2D1.FND05.ColumnLimit
