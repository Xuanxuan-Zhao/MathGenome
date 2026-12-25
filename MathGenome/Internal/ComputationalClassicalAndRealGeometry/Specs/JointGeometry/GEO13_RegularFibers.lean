import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Cells
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Definability

namespace Specs.JointGeometry.GEO13_RegularFibers

open Set GEO13_OMin GEO13_Cells
universe u v w

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  {n : ℕ}

local instance : TopologicalSpace F := Preorder.topology F

/-- The scalar fiber of a family written in base and height coordinates. -/
def scalarFiber (A : Set (Fin n ⊕ Fin 1 → F)) (x : Fin n → F) : Set F :=
  {t | Sum.elim x (fun _ => t) ∈ A}

/-- A regular fiber has a neighborhood on which the family consists of finitely
many disjoint continuous sections, allowing zero sections. -/
def RegularFiber (A : Set (Fin n ⊕ Fin 1 → F)) (x : Fin n → F) : Prop :=
  ∃ l r : Fin n → F, x ∈ openBox l r ∧
    ∃ (k : ℕ) (f : Fin k → openBox l r → F),
      (∀ i, Continuous (f i)) ∧
      (∀ y, Function.Injective (fun i => f i y)) ∧
      ∀ y : openBox l r, scalarFiber A y.val = range (fun i => f i y)

/-- A window in which the family is empty or is exactly one continuous graph. -/
def NormalWindow (A : Set (Fin n ⊕ Fin 1 → F)) (U : Set (Fin n → F))
    (V : Set F) : Prop :=
  (∀ y ∈ U, scalarFiber A y ∩ V = ∅) ∨
    ∃ f : U → F, Continuous f ∧
      ∀ y : U, scalarFiber A y.val ∩ V = {f y}

/-- Normality at a base point and height, allowing heights outside the fiber. -/
def NormalFiberPoint (A : Set (Fin n ⊕ Fin 1 → F)) (x : Fin n → F) (t : F) : Prop :=
  ∃ l r : Fin n → F, ∃ a b : F, x ∈ openBox l r ∧ t ∈ Ioo a b ∧
    NormalWindow A (openBox l r) (Ioo a b)

section
variable [IsRealClosed F]

def regularFiberStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F), IsOMinimal E →
    ∀ {n : ℕ} (A : Set (Fin n ⊕ Fin 1 → F)), Definable E A →
    (∀ x, (scalarFiber A x).Finite) →
    (∀ x, scalarFiber A x ⊆ Ioo (-1) 1) →
    ∀ x, RegularFiber A x ↔ ∀ t ∈ Icc (-1) 1, NormalFiberPoint A x t

def regularFiberLocusStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F), IsOMinimal E →
    ∀ {n : ℕ}, 0 < n → D E n → P E n →
    ∀ (A : Set (Fin n ⊕ Fin 1 → F)), Definable E A →
    (∀ x, (scalarFiber A x).Finite) →
    (∀ x, scalarFiber A x ⊆ Ioo (-1) 1) →
    Definable E {x | RegularFiber A x} ∧ IsOpen {x | RegularFiber A x} ∧
      Dense {x | RegularFiber A x}

end
end Specs.JointGeometry.GEO13_RegularFibers
