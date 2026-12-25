import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_OddOrder
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RCF
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Localization.FractionRing

namespace Specs.JointGeometry.GEO13_Hilbert17

open Specs.JointGeometry.GEO13

/-- Hilbert's seventeenth problem over an ordered coefficient field.
The rational functions and their nonnegative weights are defined over the base field. -/
def Hilbert17 : Prop :=
  ∀ {F R : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Algebra F R],
    GEO13_RCF.IsRealClosure F R →
    ∀ {n : ℕ} (f : MvPolynomial (Fin n) F),
      (∀ x : Fin n → R, 0 ≤ MvPolynomial.eval₂ (algebraMap F R) x f) ↔
        algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F)) f ∈
          weightedSquares F (FractionRing (MvPolynomial (Fin n) F))

end Specs.JointGeometry.GEO13_Hilbert17
