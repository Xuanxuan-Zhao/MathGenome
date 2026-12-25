import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Cones
import Mathlib.FieldTheory.IsRealClosed.Basic

namespace Specs.JointGeometry.GEO13_Motzkin

open MvPolynomial

noncomputable section

def MotzkinType := ∀ (R : Type*) [CommRing R], MvPolynomial (Fin 2) R

/-- The bivariate polynomial in the polynomial obstruction of GEO13-C03-01. -/
def motzkin (R : Type*) [CommRing R] : MvPolynomial (Fin 2) R :=
  X 0 ^ 4 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 4 + 1 - C 3 * (X 0 ^ 2 * X 1 ^ 2)

def Nonnegative : Prop :=
  ∀ {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    (a : Fin 2 → R), 0 ≤ eval a (motzkin R)

def NotSumOfSquares : Prop :=
  ∀ (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R],
    motzkin R ∉ Specs.JointGeometry.GEO13.sumOfSquares (MvPolynomial (Fin 2) R)

end

end Specs.JointGeometry.GEO13_Motzkin
