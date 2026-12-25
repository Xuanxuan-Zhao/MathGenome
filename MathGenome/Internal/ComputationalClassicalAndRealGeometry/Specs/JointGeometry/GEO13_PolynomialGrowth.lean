import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Syntax
import Mathlib.FieldTheory.IsRealClosed.Basic
import Mathlib.Order.Interval.Set.Defs

namespace Specs.GEO13_PolynomialGrowth

open JointGeometry.OrderedRing

/-- A scalar semialgebraic function on a right tail of a real closed field
is eventually bounded in absolute value by a positive integer power. -/
def PolynomialGrowth : Prop :=
  ∀ {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (a : F) (f : {x : Fin 1 → F // x 0 ∈ Set.Ioi a} → F),
    IsSemialgebraicMap (fun x (_ : Fin 1) => f x) →
    ∃ N : ℕ, 0 < N ∧ ∃ b : F, a ≤ b ∧
      ∀ x, b < x.val 0 → |f x| ≤ (x.val 0) ^ N

end Specs.GEO13_PolynomialGrowth
