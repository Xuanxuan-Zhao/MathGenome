import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RCF
import Mathlib.FieldTheory.IsAlgClosed.Basic

namespace Specs.JointGeometry.GEO13_ComplexClosed

open Polynomial
open Specs.JointGeometry.GEO13_RCF

universe u

def algClosedAdjoinIStatement : Prop :=
  ∀ (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R],
    (∀ x : R, 0 < x → IsSquare x) →
    (∀ p : R[X], Odd p.natDegree → ∃ x, p.IsRoot x) →
    IsAlgClosed (AdjoinI R)

def algClosedAdjoinIOfRealClosedStatement : Prop :=
  ∀ (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R],
    IsAlgClosed (AdjoinI R)

end Specs.JointGeometry.GEO13_ComplexClosed
