import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RCF
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.ModelTheory.Algebra.Ring.Basic
import Mathlib.ModelTheory.Definability
import Mathlib.ModelTheory.Order

namespace Specs.JointGeometry.GEO13_OMin

open FirstOrder Set

universe u v w i j

noncomputable section

/-- The ordered-ring language has the ring operations and the order relation `≤`. -/
abbrev orderedRingLanguage : Language.{0, 0} :=
  Language.ring.sum Language.order

/-- Interpret the ordered-ring symbols using the given operations and order. -/
@[instance_reducible]
def orderedRingStructure (F : Type u) [Field F] [LE F] :
    orderedRingLanguage.Structure F :=
  letI : Language.ring.Structure F := (FirstOrder.Ring.compatibleRingOfRing F).toStructure
  letI : Language.order.Structure F := Language.orderStructure F
  inferInstance

/-- An arbitrary first-order expansion of an ordered real closed field. -/
structure Expansion (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [IsRealClosed F] where
  language : Language.{v, w}
  interpretation : language.Structure F
  inclusion : orderedRingLanguage →ᴸ language
  injectiveFunctions : ∀ n, Function.Injective (@inclusion.onFunction n)
  injectiveRelations : ∀ n, Function.Injective (@inclusion.onRelation n)
  preserves : @Language.LHom.IsExpansionOn _ _ inclusion F
    (orderedRingStructure F) interpretation

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]

/-- The expansion with only the ordered-ring symbols. -/
def pureExpansion (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [IsRealClosed F] : Expansion.{u, 0, 0} F where
  language := orderedRingLanguage
  interpretation := orderedRingStructure F
  inclusion := Language.LHom.id orderedRingLanguage
  injectiveFunctions _ := Function.injective_id
  injectiveRelations _ := Function.injective_id
  preserves := @Language.LHom.id_isExpansionOn _ F (orderedRingStructure F)

variable (E : Expansion.{u, v, w} F)

/-- Definability in the given expansion with parameters from the field.
A formula uses only finitely many such parameters. -/
def Definable {ι : Type i} (s : Set (ι → F)) : Prop :=
  letI := E.interpretation
  (Set.univ : Set F).Definable E.language s

/-- Unary definability, with the single free coordinate identified with the field. -/
def Definable₁ (s : Set F) : Prop :=
  Definable E {x : Fin 1 → F | x 0 ∈ s}

/-- A map with domain `s` is definable when its graph in the two groups of coordinates is definable. -/
def DefinableMap {ι : Type i} {κ : Type j} {s : Set (ι → F)} (f : s → (κ → F)) : Prop :=
  Definable E {z : (ι ⊕ κ) → F | ∃ x : s,
    z ∘ Sum.inl = x.val ∧ z ∘ Sum.inr = f x}

/-- An interval in the field, allowing a missing lower or upper endpoint. -/
def openInterval (a : WithBot F) (b : WithTop F) : Set F :=
  {x | a < (x : WithBot F) ∧ (x : WithTop F) < b}

/-- Finite union of points and open intervals with endpoints in the field or at infinity.
Finite closed endpoints can be represented by separate singleton pieces. -/
def IsOMinimal : Prop :=
  ∀ s : Set F, Definable₁ E s →
    ∃ (points : Finset F) (intervals : Finset (WithBot F × WithTop F)),
      s = (points : Set F) ∪ ⋃ p ∈ intervals, openInterval p.1 p.2

/-- Every definable unary field-valued function has an eventual power bound at positive infinity. -/
def IsPolynomiallyBounded : Prop :=
  ∀ f : F → F, Definable E {x : Fin 2 → F | f (x 0) = x 1} →
    ∃ N : ℕ, 1 ≤ N ∧ ∃ a : F, ∀ t > a, |f t| ≤ t ^ N

/-- A product of open coordinate intervals. -/
def openBox {n : ℕ} (a b : Fin n → F) : Set (Fin n → F) :=
  {x | ∀ k, a k < x k ∧ x k < b k}

/-- The open coordinate box of common radius `r` around `a`. -/
def boxAround {n : ℕ} (a : Fin n → F) (r : F) : Set (Fin n → F) :=
  openBox (fun k => a k - r) (fun k => a k + r)

theorem exists_nonnegative_square_root {a : F} (ha : 0 ≤ a) :
    ∃ r : F, 0 ≤ r ∧ r ^ 2 = a := by
  obtain ⟨r, hr⟩ := (IsRealClosed.nonneg_iff_isSquare.mp ha)
  refine ⟨|r|, abs_nonneg r, ?_⟩
  rw [sq_abs, pow_two, ← hr]

/-- Euclidean length takes values in the real closed field itself. -/
noncomputable def euclideanLength {n : ℕ} (x : Fin n → F) : F :=
  Classical.choose (exists_nonnegative_square_root
    (Finset.sum_nonneg (s := Finset.univ) fun k _ => sq_nonneg (x k)))

/-- Relative clopenness in the product order topology. -/
def IsRelClopen {n : ℕ} (s t : Set (Fin n → F)) : Prop :=
  letI := GEO13_RCF.coordinateTopology F n
  IsClopen ((Subtype.val : s → (Fin n → F)) ⁻¹' t)

/-- Definable connectedness excludes nonempty proper definable relatively clopen subsets. -/
def DefinablyConnected {n : ℕ} (s : Set (Fin n → F)) : Prop :=
  s.Nonempty ∧ ∀ t : Set (Fin n → F), t ⊆ s → t.Nonempty →
    Definable E t → IsRelClopen s t → t = s

/-- A component is an inclusion-maximal definably connected subset. -/
def IsDefinablyConnectedComponent {n : ℕ} (s c : Set (Fin n → F)) : Prop :=
  c ⊆ s ∧ DefinablyConnected E c ∧
    ∀ t : Set (Fin n → F), c ⊆ t → t ⊆ s → DefinablyConnected E t → t = c

/-- A definable path is a continuous map on the field's closed unit interval with definable graph. -/
def IsDefinablePath {n : ℕ} (γ : Icc (0 : F) 1 → (Fin n → F)) : Prop :=
  (letI := Preorder.topology F
   letI := GEO13_RCF.coordinateTopology F n
   Continuous γ) ∧
    Definable E {z : (Fin 1 ⊕ Fin n) → F | ∃ t : Icc (0 : F) 1,
      z (Sum.inl 0) = t.val ∧ z ∘ Sum.inr = γ t}

/-- In a nonempty definably path connected set, any two points are joined by a definable
path with image in the set. -/
def DefinablyPathConnected {n : ℕ} (s : Set (Fin n → F)) : Prop :=
  s.Nonempty ∧ ∀ x ∈ s, ∀ y ∈ s, ∃ γ : Icc (0 : F) 1 → (Fin n → F),
    IsDefinablePath E γ ∧ (∀ t, γ t ∈ s) ∧
      γ ⟨0, le_rfl, zero_le_one⟩ = x ∧ γ ⟨1, zero_le_one, le_rfl⟩ = y

section BindingTypes

set_option linter.checkUnivs false

def orderedRingLanguageType := Language.{0, 0}
def orderedRingStructureType :=
  ∀ (F : Type u) [Field F] [LE F], orderedRingLanguage.Structure F
def expansionType :=
  ∀ (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F],
    Type (max u (v + 1) (w + 1))
abbrev expansionValue : expansionType.{u, v, w} := @Expansion.{u, v, w}
def pureExpansionType :=
  ∀ (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F],
    Expansion.{u, 0, 0} F
def definableType :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F],
    Expansion.{u, v, w} F → ∀ {ι : Type i}, Set (ι → F) → Prop
def definable₁Type :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F],
    Expansion.{u, v, w} F → Set F → Prop
def definableMapType :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F],
    Expansion.{u, v, w} F → ∀ {ι : Type i} {κ : Type j} {s : Set (ι → F)},
      (s → (κ → F)) → Prop
def openIntervalType := ∀ {F : Type u} [LinearOrder F], WithBot F → WithTop F → Set F
def expansionPredicateType :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F],
    Expansion.{u, v, w} F → Prop
def openBoxType :=
  ∀ {F : Type u} [LinearOrder F] {n : ℕ}, (Fin n → F) → (Fin n → F) → Set (Fin n → F)
def boxAroundType :=
  ∀ {F : Type u} [Field F] [LinearOrder F] {n : ℕ}, (Fin n → F) → F → Set (Fin n → F)
def euclideanLengthType :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    {n : ℕ}, (Fin n → F) → F
def isRelClopenType :=
  ∀ {F : Type u} [LinearOrder F] {n : ℕ}, Set (Fin n → F) → Set (Fin n → F) → Prop
def definablyConnectedType :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F],
    Expansion.{u, v, w} F → ∀ {n : ℕ}, Set (Fin n → F) → Prop
def isDefinablyConnectedComponentType :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F],
    Expansion.{u, v, w} F → ∀ {n : ℕ}, Set (Fin n → F) → Set (Fin n → F) → Prop
def isDefinablePathType :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F],
    Expansion.{u, v, w} F → ∀ {n : ℕ}, (Icc (0 : F) 1 → (Fin n → F)) → Prop

end BindingTypes

def definableIffFiniteParametersStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u, v, w} F) {ι : Type i} (s : Set (ι → F)),
    letI := E.interpretation
    Definable E s ↔ ∃ A : Finset F, (A : Set F).Definable E.language s

def euclideanLengthSpecStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    {n : ℕ} (x : Fin n → F), 0 ≤ euclideanLength x ∧ euclideanLength x ^ 2 = ∑ k, x k ^ 2

end

end Specs.JointGeometry.GEO13_OMin
