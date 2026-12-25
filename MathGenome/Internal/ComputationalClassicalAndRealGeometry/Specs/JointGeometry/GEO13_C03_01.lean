import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Hilbert17
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Motzkin

namespace Specs.JointGeometry.GEO13_C03_01

open MvPolynomial
open Specs.JointGeometry.GEO13 (sumOfSquares)

/-- Over an ordered field, nonnegativity on its real closure is equivalent to
a rational sum of squares with nonnegative weights from the coefficient field. -/
def WeightedRepresentation.{u, v} : Prop :=
  GEO13_Hilbert17.Hilbert17.{u, v}

/-- Over a real closed coefficient field, the rational squares need no weights. -/
def UnweightedRepresentation : Prop :=
  ∀ {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    {n : ℕ} (f : MvPolynomial (Fin n) F),
    (∀ x : Fin n → F, 0 ≤ eval x f) ↔
      algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F)) f ∈
        sumOfSquares (FractionRing (MvPolynomial (Fin n) F))

/-- The Motzkin polynomial is nonnegative but is not a sum of polynomial squares. -/
def MotzkinObstruction : Prop :=
  ∀ (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R],
    (∀ x : Fin 2 → R, 0 ≤ eval x (GEO13_Motzkin.motzkin R)) ∧
      GEO13_Motzkin.motzkin R ∉ sumOfSquares (MvPolynomial (Fin 2) R)

end Specs.JointGeometry.GEO13_C03_01
