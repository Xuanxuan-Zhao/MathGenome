import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Cells
import Mathlib.Algebra.BigOperators.Finprod

namespace Specs.JointGeometry.GEO13_EulerIntegral

open Set
open scoped BigOperators
open GEO13_OMin GEO13_Cylinders GEO13_Cells

universe u v w

section Order

variable {F : Type u} [LinearOrder F]

/-- The right-hand value of a function that is constant immediately to the
right of a point. The default is used only outside this domain. -/
noncomputable def rightValue (f : F → ℤ) (a : F) : ℤ := by
  classical
  exact if h : ∃ k : ℤ, ∃ b > a, ∀ x ∈ Ioo a b, f x = k
    then h.choose else 0

/-- The value on a sufficiently far left half-line, when it exists. -/
noncomputable def leftTail (f : F → ℤ) : ℤ := by
  classical
  exact if h : ∃ k : ℤ, ∃ b : F, ∀ x < b, f x = k then h.choose else 0

/-- The contribution at a cut is the value at the cut minus the value on
the interval following it. The interval before all cuts is counted separately. -/
noncomputable def unaryEulerIntegral (f : F → ℤ) : ℤ :=
  (∑ᶠ a : F, (f a - rightValue f a)) - leftTail f

/-- Integrate the last coordinate first, down to the unique point in arity zero. -/
noncomputable def eulerIntegral : (n : ℕ) → ((Fin n → F) → ℤ) → ℤ
  | 0, f => f Fin.elim0
  | n + 1, f => eulerIntegral n (fun x => unaryEulerIntegral (fun t => f (Fin.snoc x t)))

noncomputable def eulerIndicator {α : Type*} (s : Set α) : α → ℤ := by
  classical
  exact s.indicator (fun _ => 1)

noncomputable def eulerCharacteristic {n : ℕ} (s : Set (Fin n → F)) : ℤ :=
  eulerIntegral n (eulerIndicator s)

/-- A band of an ordered list of cuts, with implicit infinite outer bounds. -/
def cutBand {m : ℕ} (c : Fin m → F) (j : Fin (m + 1)) : Set F :=
  {t | (∀ i, i.val < j.val → c i < t) ∧ (∀ i, j.val ≤ i.val → t < c i)}

def unaryEulerIntegralType : Type (u + 1) :=
  ∀ {F : Type u} [LinearOrder F], (F → ℤ) → ℤ

def eulerIntegralType : Type (u + 1) :=
  ∀ {F : Type u} [LinearOrder F] (n : ℕ), ((Fin n → F) → ℤ) → ℤ

def eulerCharacteristicType : Type (u + 1) :=
  ∀ {F : Type u} [LinearOrder F] {n : ℕ}, Set (Fin n → F) → ℤ

/-- The same signed sum works for every finite list of cuts on whose
complementary bands the function is constant. -/
def unaryCutFormulaStatement : Prop :=
  ∀ {F : Type u} [LinearOrder F] [DenselyOrdered F] [NoMinOrder F]
    [NoMaxOrder F] [Nonempty F] {m : ℕ} (c : Fin m → F) (hc : StrictMono c)
    (f : F → ℤ) (values : Fin (m + 1) → ℤ),
    (∀ j t, t ∈ cutBand c j → f t = values j) →
      unaryEulerIntegral f = (∑ i, f (c i)) - ∑ j, values j

end Order

section Definability

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]

/-- Finite-valued integer functions whose individual fibers are definable
in the expansion of the field. -/
def HasDefinableLevels (E : Expansion.{u,v,w} F) {n : ℕ}
    (f : (Fin n → F) → ℤ) : Prop :=
  (range f).Finite ∧ ∀ k, Definable E (f ⁻¹' {k})

def hasDefinableLevelsType :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F) {n : ℕ}, ((Fin n → F) → ℤ) → Prop

def lastIntegralLevelsStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F), IsOMinimal E → ∀ {n : ℕ} (f : (Fin (n + 1) → F) → ℤ),
    HasDefinableLevels E f →
      HasDefinableLevels E (fun x => unaryEulerIntegral (fun t => f (Fin.snoc x t)))

def unaryEulerLinearityStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F), IsOMinimal E → ∀ (f g : F → ℤ),
    ((range f).Finite ∧ ∀ k, Definable₁ E (f ⁻¹' {k})) →
    ((range g).Finite ∧ ∀ k, Definable₁ E (g ⁻¹' {k})) → ∀ (a b : ℤ),
    unaryEulerIntegral (fun t => a * f t + b * g t) =
      a * unaryEulerIntegral f + b * unaryEulerIntegral g

def unaryLevelFormulaStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F), IsOMinimal E → ∀ (f : F → ℤ)
    (hf : (range f).Finite),
    (∀ k, Definable₁ E (f ⁻¹' {k})) →
    unaryEulerIntegral f =
      ∑ k ∈ hf.toFinset, k * unaryEulerIntegral (eulerIndicator (f ⁻¹' {k}))

def eulerCellSumStatement : Prop := by
  classical
  exact
      ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
        (E : Expansion.{u,v,w} F) {n : ℕ} (s : Set (Fin n → F))
        (d : CylindricalDecomposition F n),
        IsDefinableDecomposition E d → Compatible d {s} →
        eulerCharacteristic s = ∑ᶠ c : d.1,
          if c.val.carrier ⊆ s then (-1 : ℤ) ^ c.val.dimension else 0

def eulerAdditiveStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F), IsOMinimal E →
    ∀ {n : ℕ} (s t : Set (Fin n → F)), Definable E s → Definable E t → Disjoint s t →
    eulerCharacteristic (s ∪ t) = eulerCharacteristic s + eulerCharacteristic t

def eulerProductStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F), IsOMinimal E →
    ∀ {m n : ℕ} (s : Set (Fin m → F)) (t : Set (Fin n → F)),
    Definable E s → Definable E t →
    eulerCharacteristic (Set.image2 Fin.append s t) =
      eulerCharacteristic s * eulerCharacteristic t

end Definability

end Specs.JointGeometry.GEO13_EulerIntegral
