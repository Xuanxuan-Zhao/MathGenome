import Mathlib.NumberTheory.Dioph
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finite.Sum

namespace PC2D1.FND05

/-- Integer polynomials with coordinates labelled by α. Addition is iterated subtraction. -/
inductive ZExpr (α : Type) where
  | var (i : α)
  | const (z : ℤ)
  | sub (p q : ZExpr α)
  | mul (p q : ZExpr α)
  deriving DecidableEq

def ZExpr.eval {α : Type} (x : α → ℤ) : ZExpr α → ℤ
  | .var i => x i
  | .const z => z
  | .sub p q => p.eval x - q.eval x
  | .mul p q => p.eval x * q.eval x

/-- Free coordinates are on the left, the m auxiliary coordinates on the right. -/
def FiniteDioph {α : Type} [Finite α] (S : Set (α → ℕ)) : Prop :=
  ∃ (m : ℕ) (p : ZExpr (α ⊕ Fin m)), ∀ x, x ∈ S ↔
    ∃ y : Fin m → ℕ, p.eval (fun i => Int.ofNat (Sum.elim x y i)) = 0

def FiniteGraph {α : Type} [Finite α] (f : (α → ℕ) → ℕ) : Prop :=
  FiniteDioph {v : Option α → ℕ | f (v ∘ some) = v none}

namespace Expected

def finiteDioph_iff : Prop :=
  ∀ {α : Type} [Finite α] {S : Set (α → ℕ)}, FiniteDioph S ↔ Dioph S

def finiteGraph_iff : Prop :=
  ∀ {α : Type} [Finite α] {f : (α → ℕ) → ℕ}, FiniteGraph f ↔ Dioph.DiophFn f

def finiteInter : Prop :=
  ∀ {α ι : Type} [Finite α] [Finite ι] (S : ι → Set (α → ℕ)),
    (∀ i, FiniteDioph (S i)) → FiniteDioph {x | ∀ i, x ∈ S i}

def finiteUnion : Prop :=
  ∀ {α ι : Type} [Finite α] [Finite ι] (S : ι → Set (α → ℕ)),
    (∀ i, FiniteDioph (S i)) → FiniteDioph {x | ∃ i, x ∈ S i}

def eliminate : Prop :=
  ∀ {α β : Type} [Finite α] [Finite β] {S : Set (α ⊕ β → ℕ)},
    FiniteDioph S → FiniteDioph {x | ∃ y, Sum.elim x y ∈ S}

def substitute : Prop :=
  ∀ {α β : Type} [Finite α] [Finite β] {S : Set (β → ℕ)} (f : β → (α → ℕ) → ℕ),
    FiniteDioph S → (∀ i, FiniteGraph (f i)) → FiniteDioph {x | (fun i => f i x) ∈ S}

def comparisons : Prop :=
  ∀ {α : Type} [Finite α] {f g : (α → ℕ) → ℕ}, FiniteGraph f → FiniteGraph g →
    FiniteDioph {x | f x ≤ g x} ∧ FiniteDioph {x | f x < g x}

def divMod : Prop :=
  ∀ {α : Type} [Finite α] {f g : (α → ℕ) → ℕ}, FiniteGraph f → FiniteGraph g →
    FiniteGraph (fun x => f x / g x) ∧ FiniteGraph (fun x => f x % g x)

def powerGraph : Prop :=
  ∀ {α : Type} [Finite α] (i j : α), FiniteGraph (fun x => x i ^ x j)

def zeroPowerZero : Prop := (0 : ℕ) ^ (0 : ℕ) = 1

end Expected
end PC2D1.FND05
