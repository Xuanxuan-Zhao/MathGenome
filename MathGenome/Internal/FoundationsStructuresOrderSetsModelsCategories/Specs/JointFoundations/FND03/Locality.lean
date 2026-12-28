import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.FiniteLogic
import Mathlib.SetTheory.Cardinal.Finite

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
universe u v w z
namespace Specs.JointFoundations.FND03

/-- Radius with this many rounds left. -/
def localityRadius : ℕ → ℕ
  | 0 => 0
  | n+1 => 3 * localityRadius n + 1

variable (L : Language.{u,v}) [L.IsRelational] [Finite (Σ n, L.Relations n)]
  {M : Type w} [L.Structure M] [Finite M] [Nonempty M]
  {N : Type z} [L.Structure N] [Finite N] [Nonempty N]

/-- The functions may take arbitrary values outside the two induced domains. -/
structure InducedIso (A : Set M) (B : Set N) (f : M → N) (g : N → M) : Prop where
  forward : ∀ x ∈ A, f x ∈ B
  backward : ∀ y ∈ B, g y ∈ A
  left : ∀ x ∈ A, g (f x) = x
  right : ∀ y ∈ B, f (g y) = y
  rel : ∀ {k} (R : L.Relations k) (t : Fin k → M), (∀ i, t i ∈ A) →
    (RelMap R t ↔ RelMap R (f ∘ t))

def rootedIso (r : ℕ) (x : M) (y : N) : Prop :=
  ∃ (f : M → N) (g : N → M), f x = y ∧
    InducedIso L (gaifmanBall_value L x r) (gaifmanBall_value L y r) f g

def equalRootCounts (r : ℕ) (X : Type w) (Y : Type z)
    [L.Structure X] [Finite X] [Nonempty X]
    [L.Structure Y] [Finite Y] [Nonempty Y] : Prop :=
  (∀ x : X, Nat.card {a : X // rootedIso L r x a} =
    Nat.card {b : Y // rootedIso L r x b}) ∧
  (∀ y : Y, Nat.card {b : Y // rootedIso L r y b} =
    Nat.card {a : X // rootedIso L r y a})

def locality_type : Prop :=
  ∀ (L : Language.{u,v}) [L.IsRelational] [Finite (Σ n, L.Relations n)]
    (M : Type w) (N : Type z)
    [L.Structure M] [Finite M] [Nonempty M]
    [L.Structure N] [Finite N] [Nonempty N] (q : ℕ),
    equalRootCounts L (localityRadius q) M N →
      efWin_value L q (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N)
end Specs.JointFoundations.FND03
