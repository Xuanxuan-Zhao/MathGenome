import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Basic.Real.Basic

open Filter

namespace JointAnalysis.Loeb

universe u v

/-- The chapter assumes this refinement. The quotient operations work for any ultrafilter. -/
def IsFree (U : Ultrafilter ℕ) : Prop := (U : Filter ℕ) ≤ cofinite

def Large (U : Ultrafilter ℕ) (p : ℕ → Prop) : Prop := {i | p i} ∈ U

abbrev Star (U : Ultrafilter ℕ) (S : Type u) := Germ (U : Filter ℕ) S
abbrev StarNat (U : Ultrafilter ℕ) := Star U ℕ
abbrev StarReal (U : Ultrafilter ℕ) := Star U ℝ

def starMk (U : Ultrafilter ℕ) {S : Type u} (x : ℕ → S) : Star U S := Germ.ofFun x
def standard (U : Ultrafilter ℕ) {S : Type u} (x : S) : Star U S := Germ.const x

abbrev InternalSet (U : Ultrafilter ℕ) (S : Type u) := Star U (Set S)
abbrev InternalFamily (U : Ultrafilter ℕ) (S : Type u) := InternalSet U (Set S)
abbrev InternalFun (U : Ultrafilter ℕ) (S : Type u) (T : Type v) := Star U (S → T)
abbrev InternalRel (U : Ultrafilter ℕ) (S : Type u) (T : Type v) := Star U (S → T → Prop)

variable {U : Ultrafilter ℕ} {S : Type u} {T : Type v}

/-- Realization of a code as a set of points. At type Set S this realizes families. -/
def realize (A : InternalSet U S) : Set (Star U S) :=
  {x | Germ.LiftRel (fun s a => s ∈ a) x A}

def evalFun (f : InternalFun U S T) (x : Star U S) : Star U T :=
  Germ.map₂ (fun g s => g s) f x

def evalRel (r : InternalRel U S T) (x : Star U S) (y : Star U T) : Prop :=
  Germ.LiftPred (fun p => p) (evalFun (evalFun r x) y)

namespace Expected

def freeType := {V : Ultrafilter ℕ // IsFree V}
noncomputable def freeValue : freeType := ⟨hyperfilter ℕ, hyperfilter_le_cofinite⟩

def freeExists : Prop := ∃ V : Ultrafilter ℕ, IsFree V

def finiteSmall : Prop := ∀ (V : Ultrafilter ℕ), IsFree V →
  ∀ A : Set ℕ, A.Finite → A ∉ V

def finiteIntersection : Prop := ∀ (V : Ultrafilter ℕ) (ι : Type u) [Finite ι]
  (p : ι → ℕ → Prop), (∀ j, Large V (p j)) → Large V (fun i => ∀ j, p j i)

def mkEq : Prop := ∀ (V : Ultrafilter ℕ) (X : Type u) (x y : ℕ → X),
  starMk V x = starMk V y ↔ Large V (fun i => x i = y i)

def representative : Prop := ∀ (V : Ultrafilter ℕ) (X : Type u) (x : Star V X),
  ∃ y : ℕ → X, starMk V y = x

def diagonal : Prop := ∀ (V : Ultrafilter ℕ) (X : Type u),
  Function.Injective (standard V (S := X)) ∧
    ∀ x : X, standard V x = starMk V (fun _ => x)

def membership : Prop := ∀ (V : Ultrafilter ℕ) (X : Type u) (x : ℕ → X) (A : ℕ → Set X),
  starMk V x ∈ realize (starMk V A) ↔ Large V (fun i => x i ∈ A i)

def familyMembership : Prop := ∀ (V : Ultrafilter ℕ) (X : Type u)
  (A : ℕ → Set X) (F : ℕ → Set (Set X)),
  starMk V A ∈ realize (starMk V F : InternalFamily V X) ↔ Large V (fun i => A i ∈ F i)

def application : Prop := ∀ (V : Ultrafilter ℕ) (X : Type u) (Y : Type v)
  (f : ℕ → X → Y) (x : ℕ → X), evalFun (starMk V f) (starMk V x) =
    starMk V (fun i => f i (x i))

def relation : Prop := ∀ (V : Ultrafilter ℕ) (X : Type u) (Y : Type v)
  (r : ℕ → X → Y → Prop) (x : ℕ → X) (y : ℕ → Y),
  evalRel (starMk V r) (starMk V x) (starMk V y) ↔ Large V (fun i => r i (x i) (y i))

def inclusion : Prop := ∀ (V : Ultrafilter ℕ) (X : Type u) [Nonempty X] (A B : ℕ → Set X),
  realize (starMk V A) ⊆ realize (starMk V B) ↔ Large V (fun i => A i ⊆ B i)

def setEquality : Prop := ∀ (V : Ultrafilter ℕ) (X : Type u) [Nonempty X] (A B : ℕ → Set X),
  realize (starMk V A) = realize (starMk V B) ↔ Large V (fun i => A i = B i)

def codeInjective : Prop := ∀ (V : Ultrafilter ℕ) (X : Type u) [Nonempty X],
  Function.Injective (realize (U := V) (S := X))

def arithmetic : Prop := ∀ (V : Ultrafilter ℕ) (X : Type u) [Add X] [Mul X] [Sub X]
  [Div X] [Preorder X] (x y : ℕ → X),
  starMk V x + starMk V y = starMk V (fun i => x i + y i) ∧
  starMk V x * starMk V y = starMk V (fun i => x i * y i) ∧
  starMk V x - starMk V y = starMk V (fun i => x i - y i) ∧
  starMk V x / starMk V y = starMk V (fun i => x i / y i) ∧
  (starMk V x ≤ starMk V y ↔ Large V (fun i => x i ≤ y i)) ∧
  (starMk V x < starMk V y ↔ Large V (fun i => x i < y i))

end Expected
end JointAnalysis.Loeb
