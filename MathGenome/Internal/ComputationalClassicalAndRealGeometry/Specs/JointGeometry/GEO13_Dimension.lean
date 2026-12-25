import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_OMin
import Mathlib.Order.Lattice.Nat

namespace Specs.JointGeometry.GEO13_Dimension

open GEO13_OMin

universe u v w i j

noncomputable section

variable {F : Type u}
variable {ι : Type i} {κ : Type j}

/-- The fiber of a family at its first-coordinate tuple. -/
def familyFiber (A : Set ((ι ⊕ κ) → F)) (x : ι → F) : Set (κ → F) :=
  {y | Sum.elim x y ∈ A}

/-- Restriction of a family to a subset of the parameter space, in the same coordinates. -/
def restrictFamily (A : Set ((ι ⊕ κ) → F)) (S : Set (ι → F)) :
    Set ((ι ⊕ κ) → F) :=
  A ∩ {z | z ∘ Sum.inl ∈ S}

/-- The fiber of a map on a subset, as a set in the original domain coordinates. -/
def mapFiber {X : Set (ι → F)} (f : X → (κ → F)) (y : κ → F) : Set (ι → F) :=
  {x | ∃ a : X, a.val = x ∧ f a = y}

variable [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]

/-- There is an injection from the entire field power F^d into X whose graph
is definable with field parameters in the given expansion. -/
def AdmitsDefinableInjection (E : Expansion.{u, v, w} F) {ι : Type i}
    (X : Set (ι → F)) (d : ℕ) : Prop :=
  ∃ f : ↥(Set.univ : Set (Fin d → F)) → (ι → F),
    DefinableMap E f ∧ Function.Injective f ∧ ∀ x, f x ∈ X

/-- Intrinsic dimension is the supremum of the natural dimensions with a
definable injection. In the o-minimal setting these dimensions are bounded. -/
def intrinsicDimension (E : Expansion.{u, v, w} F) {ι : Type i} [Finite ι]
    (X : Set (ι → F)) : WithBot ℕ :=
  sSup ((fun d : ℕ => (d : WithBot ℕ)) '' {d | AdmitsDefinableInjection E X d})

section BindingTypes

set_option linter.checkUnivs false

def familyFiberType :=
  ∀ {F : Type u} {ι : Type i} {κ : Type j},
    Set ((ι ⊕ κ) → F) → (ι → F) → Set (κ → F)

def restrictFamilyType :=
  ∀ {F : Type u} {ι : Type i} {κ : Type j},
    Set ((ι ⊕ κ) → F) → Set (ι → F) → Set ((ι ⊕ κ) → F)

def mapFiberType :=
  ∀ {F : Type u} {ι : Type i} {κ : Type j} {X : Set (ι → F)},
    (X → (κ → F)) → (κ → F) → Set (ι → F)

def admitsDefinableInjectionType :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F],
    Expansion.{u, v, w} F → ∀ {ι : Type i}, Set (ι → F) → ℕ → Prop

def intrinsicDimensionType :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F],
    Expansion.{u, v, w} F → ∀ {ι : Type i} [Finite ι], Set (ι → F) → WithBot ℕ

end BindingTypes

def intrinsicDimensionEmptyStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u, v, w} F) {ι : Type i} [Finite ι],
    intrinsicDimension E (∅ : Set (ι → F)) = ⊥

def intrinsicDimensionEqOfIsGreatestStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u, v, w} F) {ι : Type i} [Finite ι] (X : Set (ι → F)) {d : ℕ},
    IsGreatest {k | AdmitsDefinableInjection E X k} d →
      intrinsicDimension E X = (d : WithBot ℕ)

end

end Specs.JointGeometry.GEO13_Dimension
