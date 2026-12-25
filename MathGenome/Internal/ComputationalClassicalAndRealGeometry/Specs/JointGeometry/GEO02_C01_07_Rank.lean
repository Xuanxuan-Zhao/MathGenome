import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_SubresultantDefs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Localization.FractionRing

namespace JointGeometry.SubresultantSpec

open Polynomial
open scoped Classical

universe u v

/-- In GEO02-C01-07 the minor at the degree of the monic gcd has nonzero
determinant over the original coefficient domain, provided that degree is
strictly below the degree of the second input. -/
def minorDetGcdDegreeNeZeroType : Prop :=
  ∀ {R : Type u} {K : Type v} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (f g : R[X]), f ≠ 0 → g ≠ 0 →
    ∀ (hm : g.natDegree ≤ f.natDegree) {d : ℕ},
      (normalize (EuclideanDomain.gcd (f.map (algebraMap R K))
        (g.map (algebraMap R K)))).natDegree = d →
      ∀ (hd : d < g.natDegree), minorDet f g hm hd (Fin.last d) ≠ 0

end JointGeometry.SubresultantSpec
