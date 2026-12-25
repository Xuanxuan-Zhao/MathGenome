import Mathlib.Basic.Real.Basic
import Mathlib.FieldTheory.IsRealClosed.Basic

namespace Specs.JointGeometry.GEO13_RealInstance

open Polynomial

universe u v

/-- The actual real numbers are real closed. -/
def realIsRealClosedStatement : Prop :=
  IsRealClosed ℝ

/-- Condition 1 of GEO13-C01-02 characterizes real closedness for ordered fields. -/
def isRealClosedIffStatement : Prop :=
  ∀ (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R],
    IsRealClosed R ↔
      (∀ x : R, 0 < x → IsSquare x) ∧
      (∀ p : R[X], Odd p.natDegree → ∃ x : R, p.IsRoot x)

/-- Two linear orders compatible with the same real closed field structure coincide. -/
def orderUniqueStatement : Prop :=
  ∀ (R : Type u) [Field R] [IsRealClosed R] (A B : LinearOrder R)
    [@IsStrictOrderedRing R _ A.toPartialOrder] [@IsStrictOrderedRing R _ B.toPartialOrder],
    A = B

/-- Every field embedding from a real closed ordered field into an ordered field
preserves the strict order. -/
def strictMonoRingHomStatement : Prop :=
  ∀ {R : Type u} {K : Type v}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] (f : R →+* K),
    StrictMono f

end Specs.JointGeometry.GEO13_RealInstance
