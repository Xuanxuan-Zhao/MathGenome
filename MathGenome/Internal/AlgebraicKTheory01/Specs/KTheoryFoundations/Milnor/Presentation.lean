import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Milnor.Algebra
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic

/-! The degreewise presentation of the Milnor groups by ordered symbols. -/

namespace Specs.KTheoryFoundations.Milnor.Presentation

universe u v
noncomputable section

variable (F : Type u) [Field F]

/-- The two units in a Steinberg relation, in their prescribed order. -/
def steinbergPair (a : SteinbergIndex F) : Fin 2 → Fˣ :=
  Fin.cons (leftUnit a) (fun _ => rightUnit a)

/-- An ordered symbol containing a Steinberg pair between a prefix and a suffix. -/
def steinbergTuple {n r s : ℕ} (h : r + 2 + s = n)
    (a : SteinbergIndex F) (l : Fin r → Fˣ) (t : Fin s → Fˣ) : Fin n → Fˣ :=
  fun i => Fin.append (Fin.append l (steinbergPair F a)) t (Fin.cast h.symm i)

abbrev FreeSymbols (n : ℕ) := (Fin n → Fˣ) →₀ ℤ

/-- The basis vector for an ordered tuple before imposing any relations. -/
def basisSymbol {n : ℕ} (a : Fin n → Fˣ) : FreeSymbols F n := Finsupp.single a 1

/-- The relators for multiplicativity in one slot and for adjacent Steinberg pairs. -/
inductive SymbolRelation (n : ℕ) : FreeSymbols F n → Prop
  | mul (a : Fin n → Fˣ) (i : Fin n) (x y : Fˣ) :
      SymbolRelation n (basisSymbol F (Function.update a i (x * y)) -
        (basisSymbol F (Function.update a i x) + basisSymbol F (Function.update a i y)))
  | steinberg {r s : ℕ} (h : r + 2 + s = n) (a : SteinbergIndex F)
      (l : Fin r → Fˣ) (t : Fin s → Fˣ) :
      SymbolRelation n (basisSymbol F (steinbergTuple F h a l t))

def relations (n : ℕ) : Submodule ℤ (FreeSymbols F n) :=
  Submodule.span ℤ {x | SymbolRelation F n x}

/-- The additive group on ordered tuples modulo the prescribed relators. -/
abbrev PresentedSymbols (n : ℕ) := FreeSymbols F n ⧸ relations F n

def presentedSymbol {n : ℕ} (a : Fin n → Fˣ) : PresentedSymbols F n :=
  (relations F n).mkQ (basisSymbol F a)

/-- A function on tuples is multiplicative-to-additive in every slot. -/
def MultiplicativeInSlots {n : ℕ} {A : Type v} [Add A] (f : (Fin n → Fˣ) → A) : Prop :=
  ∀ (a : Fin n → Fˣ) (i : Fin n) (x y : Fˣ),
    f (Function.update a i (x * y)) =
      f (Function.update a i x) + f (Function.update a i y)

/-- A function on tuples kills every symbol with an adjacent Steinberg pair. -/
def VanishesOnSteinberg {n : ℕ} {A : Type v} [Zero A] (f : (Fin n → Fˣ) → A) : Prop :=
  ∀ ⦃r s : ℕ⦄ (h : r + 2 + s = n) (a : SteinbergIndex F)
    (l : Fin r → Fˣ) (t : Fin s → Fˣ), f (steinbergTuple F h a l t) = 0

def symbolMultiplicative : Prop :=
  ∀ (F : Type u) [Field F] (n : ℕ), MultiplicativeInSlots F (symbol F (n := n))

def symbolVanishesOnSteinberg : Prop :=
  ∀ (F : Type u) [Field F] (n : ℕ), VanishesOnSteinberg F (symbol F (n := n))

def symbolsSpan : Prop :=
  ∀ (F : Type u) [Field F] (n : ℕ),
    Submodule.span ℤ (Set.range (symbol F (n := n))) = ⊤

def existsUniqueSymbolLift : Prop :=
  ∀ (F : Type u) [Field F] (n : ℕ) (A : Type v) [AddCommGroup A]
    (f : (Fin n → Fˣ) → A), MultiplicativeInSlots F f → VanishesOnSteinberg F f →
      ∃! g : group F n →+ A, ∀ a, g (symbol F a) = f a

def symbolPresentation : Prop :=
  ∀ (F : Type u) [Field F] (n : ℕ),
    ∃ e : PresentedSymbols F n ≃ₗ[ℤ] group F n,
      ∀ a, e (presentedSymbol F a) = symbol F a

def degreeZeroEquiv : Prop :=
  ∀ (F : Type u) [Field F], ∃ e : ℤ ≃ₗ[ℤ] group F 0, e 1 = one F

def degreeOneEquiv : Prop :=
  ∀ (F : Type u) [Field F],
    ∃ e : Additive Fˣ ≃ₗ[ℤ] group F 1, e.toLinearMap = generator F

end

end Specs.KTheoryFoundations.Milnor.Presentation
