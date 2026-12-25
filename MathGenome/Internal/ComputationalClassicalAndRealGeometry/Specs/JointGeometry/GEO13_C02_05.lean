import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RealRadical
import Mathlib.FieldTheory.IsRealClosed.Basic
import Mathlib.RingTheory.Nullstellensatz

namespace Specs.JointGeometry.GEO13_C02_05

universe u

/-- Over a real closed field, the vanishing ideal of the common zero set
consists exactly of the polynomials with real-radical certificates. -/
def RealNullstellensatz : Prop :=
  ∀ {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    {n : ℕ} (I : Ideal (MvPolynomial (Fin n) R)),
    (MvPolynomial.vanishingIdeal R (MvPolynomial.zeroLocus R I) :
      Set (MvPolynomial (Fin n) R)) = Specs.JointGeometry.GEO13.realRadical I

end Specs.JointGeometry.GEO13_C02_05
