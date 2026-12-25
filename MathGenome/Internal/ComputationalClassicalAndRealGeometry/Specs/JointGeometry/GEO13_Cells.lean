import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Cylinders
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_OMin
import Mathlib.Data.Set.Card

namespace Specs.JointGeometry.GEO13_Cells

open GEO13_Cylinders GEO13_OMin

universe u v w

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]

/-- At every level of the decomposition, each stack has definable section graphs.
Continuity and strict ordering are supplied by the underlying stack. -/
def DefinableLevels (E : Expansion.{u, v, w} F) :
    {n : ℕ} → {cells : Set (Cell F n)} → CylindricalLevels F cells → Prop
  | _, _, .zero => True
  | _, _, .succ previous stackOver =>
    DefinableLevels E previous ∧
      ∀ c i, Definable E (sectionCell (stackOver c) i).carrier

/-- A cylindrical decomposition in the expansion `E`. -/
def IsDefinableDecomposition (E : Expansion.{u, v, w} F) {n : ℕ}
    (d : CylindricalDecomposition F n) : Prop :=
  DefinableLevels E d.2

/-- Definability of a scalar function on a specified domain, using a single output
coordinate for the graph. -/
def DefinableScalarMap (E : Expansion.{u, v, w} F) {n : ℕ} {s : Set (Fin n → F)}
    (f : s → F) : Prop :=
  DefinableMap E (fun x (_ : Fin 1) => f x)

/-- Uniform finiteness in ambient dimension `n`. At `n + 1` the base is
`F^n` and the last coordinate is the fiber. There is no fiber assertion at zero. -/
def U (E : Expansion.{u, v, w} F) : ℕ → Prop
  | 0 => True
  | n + 1 =>
    ∀ A : Set (Fin (n + 1) → F), Definable E A →
      (∀ x : Fin n → F, {t : F | Fin.snoc x t ∈ A}.Finite) →
      ∃ N : ℕ, ∀ x : Fin n → F, {t : F | Fin.snoc x t ∈ A}.ncard ≤ N

/-- Simultaneous cylindrical decomposition for any finite family of definable sets. -/
def D (E : Expansion.{u, v, w} F) (n : ℕ) : Prop :=
  ∀ marked : Set (Set (Fin n → F)), marked.Finite →
    (∀ s ∈ marked, Definable E s) →
    ∃ d : CylindricalDecomposition F n, IsDefinableDecomposition E d ∧ Compatible d marked

/-- Simultaneous piecewise continuity for finitely many definable scalar functions on
definable domains, with compatibility for an additional finite family of definable sets.
The intersection of each domain with a cell is represented inside the domain subtype. -/
def P (E : Expansion.{u, v, w} F) (n : ℕ) : Prop :=
  ∀ marked : Set (Set (Fin n → F)), marked.Finite →
    (∀ s ∈ marked, Definable E s) →
    ∀ (k : ℕ) (domain : Fin k → Set (Fin n → F)) (f : ∀ i, domain i → F),
      (∀ i, Definable E (domain i)) →
      (∀ i, DefinableScalarMap E (f i)) →
      ∃ d : CylindricalDecomposition F n, IsDefinableDecomposition E d ∧
        Compatible d (marked ∪ Set.range domain) ∧
        ∀ i, ∀ c ∈ d.1,
          @ContinuousOn _ _
            (TopologicalSpace.induced Subtype.val (GEO13_RCF.coordinateTopology F n))
            (Preorder.topology F) (f i) (Subtype.val ⁻¹' c.carrier)

section BindingTypes

set_option linter.checkUnivs false
def definableLevelsType :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F],
    Expansion.{u, v, w} F → ∀ {n : ℕ} {cells : Set (Cell F n)},
      CylindricalLevels F cells → Prop

def isDefinableDecompositionType :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F],
    Expansion.{u, v, w} F → ∀ {n : ℕ}, CylindricalDecomposition F n → Prop

def definableScalarMapType :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F],
    Expansion.{u, v, w} F → ∀ {n : ℕ} {s : Set (Fin n → F)}, (s → F) → Prop

def dimensionStatementType :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F],
    Expansion.{u, v, w} F → ℕ → Prop

end BindingTypes

def dZeroStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u, v, w} F), D E 0

def pZeroStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u, v, w} F), P E 0

end Specs.JointGeometry.GEO13_Cells
