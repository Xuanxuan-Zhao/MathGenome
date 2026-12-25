import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RCF
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Basic.Sign.Defs
import Mathlib.Order.Interval.Set.OrdConnected

namespace Specs.JointGeometry.GEO13_RCFFactors

open Polynomial SignType
open Specs.JointGeometry.GEO13_RCF (AdjoinI)

universe u

def positiveSquareStatement : Prop :=
  ∀ {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [IsAlgClosed (AdjoinI R)] (c : R), 0 < c → ∃ x : R, x ^ 2 = c

def oddRootStatement : Prop :=
  ∀ {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [IsAlgClosed (AdjoinI R)] (p : R[X]), Odd p.natDegree → ∃ x : R, p.IsRoot x

def quadraticFormStatement : Prop :=
  ∀ {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [IsAlgClosed (AdjoinI R)] (q : R[X]), q.Monic → Irreducible q → q.natDegree = 2 →
    ∃ u v : R, v ≠ 0 ∧ q = (X - C u) ^ 2 + C (v ^ 2)

def quadraticPositiveStatement : Prop :=
  ∀ {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [IsAlgClosed (AdjoinI R)] (q : R[X]), q.Monic → Irreducible q → q.natDegree = 2 →
    ∀ x : R, 0 < q.eval x

/-- The leading coefficient is the scalar factor. The multiset records repetitions and
is empty for the zero polynomial, where the scalar is zero. -/
def factorizationStatement : Prop :=
  ∀ {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [IsAlgClosed (AdjoinI R)] (p : R[X]), ∃ s : Multiset R[X],
    p = C p.leadingCoeff * s.prod ∧
    (∀ q ∈ s, q.Monic ∧ Irreducible q ∧ (q.natDegree = 1 ∨ q.natDegree = 2)) ∧
    (p = 0 → s = 0)

def intermediateValueStatement : Prop :=
  ∀ {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [IsAlgClosed (AdjoinI R)] (p : R[X]) (a b : R),
    a < b → p.eval a * p.eval b < 0 → ∃ x ∈ Set.Ioo a b, p.IsRoot x

def signOnIntervalStatement : Prop :=
  ∀ {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [IsAlgClosed (AdjoinI R)] (p : R[X]) (s : Set R), s.OrdConnected →
    (∀ x ∈ s, ¬p.IsRoot x) →
    ∀ a ∈ s, ∀ b ∈ s, sign (p.eval a) = sign (p.eval b)

end Specs.JointGeometry.GEO13_RCFFactors
