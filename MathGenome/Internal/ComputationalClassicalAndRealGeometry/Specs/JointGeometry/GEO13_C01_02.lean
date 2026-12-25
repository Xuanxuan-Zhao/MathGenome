import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ClosureExists
import Mathlib.Basic.Sign.Defs
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Order.Interval.Set.OrdConnected

namespace Specs.JointGeometry.GEO13_C01_02

open Polynomial SignType
open Specs.JointGeometry.GEO13_RCF (AdjoinI)

universe u

def squaresAndOddRootsIffStatement : Prop :=
  ∀ (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R],
    ((∀ x : R, 0 < x → IsSquare x) ∧
      (∀ p : R[X], Odd p.natDegree → ∃ x, p.IsRoot x)) ↔ IsAlgClosed (AdjoinI R)

def realClosedIffStatement : Prop :=
  ∀ (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R],
    IsRealClosed R ↔ IsAlgClosed (AdjoinI R)

/-- The multiset retains multiplicities. For the zero polynomial the leading
coefficient is zero and the product is empty. -/
def factorizationStatement : Prop :=
  ∀ {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    (p : R[X]), ∃ s : Multiset R[X],
    p = C p.leadingCoeff * s.prod ∧
    (∀ q ∈ s, q.Monic ∧ ((∃ a : R, q = X - C a) ∨ (Irreducible q ∧ q.natDegree = 2))) ∧
    (p = 0 → s = 0)

def quadraticPositiveStatement : Prop :=
  ∀ {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    (q : R[X]), q.Monic → Irreducible q → q.natDegree = 2 → ∀ x : R, 0 < q.eval x

def intermediateValueStatement : Prop :=
  ∀ {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    (p : R[X]) (a b : R), a < b → p.eval a * p.eval b < 0 → ∃ x ∈ Set.Ioo a b, p.IsRoot x

def signOnIntervalStatement : Prop :=
  ∀ {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    (p : R[X]) (s : Set R), s.OrdConnected → (∀ x ∈ s, ¬p.IsRoot x) →
    ∀ a ∈ s, ∀ b ∈ s, sign (p.eval a) = sign (p.eval b)

def realClosureExistsStatement : Prop :=
  Specs.JointGeometry.GEO13.exists_realClosure.{u}

end Specs.JointGeometry.GEO13_C01_02
