import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.IsRealClosed.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order.Basic

namespace Specs.JointGeometry.GEO13_RCF

open Polynomial

universe u v
noncomputable section

/-- The polynomial used to adjoin a square root of `-1`. -/
def imaginaryPolynomial (R : Type u) [Field R] : R[X] :=
  X ^ 2 + C 1

/-- The quotient presentation of `R(i)`. -/
abbrev AdjoinI (R : Type u) [Field R] : Type u :=
  AdjoinRoot (imaginaryPolynomial R)

/-- The class of `X` in the adjunction. -/
abbrev i (R : Type u) [Field R] : AdjoinI R :=
  AdjoinRoot.root (imaginaryPolynomial R)

/-- The adjunction is a field over any ordered field, including before assuming real closedness. -/
instance imaginaryPolynomialIrreducible (R : Type u) [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] : Fact (Irreducible (imaginaryPolynomial R)) := by
  constructor
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · simp [imaginaryPolynomial]
  · intro x hx
    have eval_eq : x ^ 2 + 1 = 0 := by
      simpa [Polynomial.IsRoot, imaginaryPolynomial] using hx
    exact (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg x) zero_lt_one)) eval_eq

/-- The given algebra map embeds the ordered field `F` in an algebraic,
real closed ordered extension. -/
def IsRealClosure (F : Type u) (R : Type v)
    [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Algebra F R] : Prop :=
  IsRealClosed R ∧ StrictMono (algebraMap F R) ∧ Algebra.IsAlgebraic F R

/-- On `F^n` take the product of the order topologies of the coordinates. -/
abbrev coordinateTopology (F : Type u) [Preorder F] (n : ℕ) :
    TopologicalSpace (Fin n → F) :=
  @Pi.topologicalSpace (Fin n) (fun _ => F) (fun _ => Preorder.topology F)

def adjoinIType : Type (u + 1) := ∀ (R : Type u) [Field R], Type u
def iType : Type (u + 1) := ∀ (R : Type u) [Field R], AdjoinI R

def iSqStatement : Prop := ∀ (R : Type u) [Field R], i R ^ 2 = -1

set_option linter.checkUnivs false in
def isRealClosureType : Type (max u v + 1) :=
  ∀ (F : Type u) (R : Type v)
    [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Algebra F R], Prop

def coordinateTopologyType : Type (u + 1) :=
  ∀ (F : Type u) [Preorder F] (n : ℕ), TopologicalSpace (Fin n → F)

end

end Specs.JointGeometry.GEO13_RCF
