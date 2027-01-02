import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Presentation

open FirstOrder FirstOrder.Language
namespace PC2D1.FND05.ScottFamily
open EffectiveSyntax Presentation
universe u v
variable {L : Language.{u,v}} {k n : ℕ}

/-- Parameter positions on the left, tuple positions on the right. -/
abbrev Family (L : Language.{u,v}) (k : ℕ) :=
  (n : ℕ) → Set (L.Formula (Fin k ⊕ Fin n))

/-- Retain the declared arity even when some variables do not occur.
The two tags distinguish positions independently of their assigned values. -/
def code (S : Signature L) (φ : L.Formula (Fin k ⊕ Fin n)) : ℕ :=
  Nat.pair n (fc S (Sum.elim (fun i => Nat.pair 0 i.val)
    (fun j => Nat.pair 1 j.val)) φ)

/-- One output stream for all arities, with silent stages coded by zero. -/
def enumerable (S : Signature L) (F : Family L k) : Prop :=
  ∃ out : SequenceTrees.Stream ℕ, Computable out ∧
    ∀ c : ℕ, (∃ s, out s = c + 1) ↔ ∃ n, ∃ φ ∈ F n, code S φ = c

/-- The semantic and syntactic Scott conditions, without effectivity.
IsExistential allows any quantifier-free matrix, including negations. -/
def isScott (A : L.Structure ℕ) (p : Fin k → ℕ) (F : Family L k) : Prop :=
  letI : L.Structure ℕ := A
  (∀ n, ∀ φ ∈ F n, BoundedFormula.IsExistential φ) ∧
  (∀ n (a : Fin n → ℕ), ∃ φ ∈ F n, Formula.Realize φ (Sum.elim p a)) ∧
  ∀ n, ∀ φ ∈ F n, ∀ a b : Fin n → ℕ,
    Formula.Realize φ (Sum.elim p a) → Formula.Realize φ (Sum.elim p b) →
      ∃ f : Iso A A, (∀ i, f (p i) = p i) ∧ ∀ j, f (a j) = b j

def isCEScott (S : Signature L) (A : L.Structure ℕ) (p : Fin k → ℕ)
    (F : Family L k) : Prop :=
  fullComputable S A ∧ enumerable S F ∧ isScott A p F

def hasCEScott (S : Signature L) (A : L.Structure ℕ) (p : Fin k → ℕ) : Prop :=
  ∃ F, isCEScott S A p F

namespace Types
def FamilyType := Language.{u,v} → ℕ → Type (max u v)
def codeType := ∀ {L : Language.{u,v}} {k n : ℕ}, Signature L → L.Formula (Fin k ⊕ Fin n) → ℕ
def enumerableType := ∀ {L : Language.{u,v}} {k : ℕ}, Signature L → Family L k → Prop
def isScottType := ∀ {L : Language.{u,v}} {k : ℕ}, L.Structure ℕ → (Fin k → ℕ) → Family L k → Prop
def isCEScottType := ∀ {L : Language.{u,v}} {k : ℕ}, Signature L → L.Structure ℕ → (Fin k → ℕ) → Family L k → Prop
def hasCEScottType := ∀ {L : Language.{u,v}} {k : ℕ}, Signature L → L.Structure ℕ → (Fin k → ℕ) → Prop
end Types
end PC2D1.FND05.ScottFamily
