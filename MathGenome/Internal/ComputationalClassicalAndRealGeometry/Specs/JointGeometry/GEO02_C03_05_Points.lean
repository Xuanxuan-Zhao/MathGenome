import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Nullstellensatz

namespace Specs.JointGeometry

/-- Finite-dimensionality over the coefficient field is equivalent to finiteness
of the common zero set in its algebraic closure. -/
def finiteQuotientIffFiniteZeroLocus : Prop :=
  ∀ (K σ : Type*) [Field K] [Finite σ] (I : Ideal (MvPolynomial σ K)),
    Module.Finite K (MvPolynomial σ K ⧸ I) ↔
      (MvPolynomial.zeroLocus (AlgebraicClosure K) I).Finite

end Specs.JointGeometry
