import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C03_05_Points
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.TensorProduct.Basic

open scoped TensorProduct

namespace Specs.JointGeometry

/-- A geometrically reduced polynomial quotient of finite positive dimension
splits over the algebraic closure by evaluation at its geometric solutions. -/
def geometricQuotientSplitsByEvaluation : Prop :=
  ∀ (K σ : Type*) [Field K] [Finite σ] [Nonempty σ]
    (I : Ideal (MvPolynomial σ K)),
    Module.Finite K (MvPolynomial σ K ⧸ I) →
    0 < Module.finrank K (MvPolynomial σ K ⧸ I) →
    IsReduced (AlgebraicClosure K ⊗[K] (MvPolynomial σ K ⧸ I)) →
    (MvPolynomial.zeroLocus (AlgebraicClosure K) I).Finite ∧
    Nat.card (MvPolynomial.zeroLocus (AlgebraicClosure K) I) =
      Module.finrank K (MvPolynomial σ K ⧸ I) ∧
    ∃ e : (AlgebraicClosure K ⊗[K] (MvPolynomial σ K ⧸ I)) ≃ₐ[AlgebraicClosure K]
        (MvPolynomial.zeroLocus (AlgebraicClosure K) I → AlgebraicClosure K),
      ∀ (c : AlgebraicClosure K) (p : MvPolynomial σ K)
        (a : MvPolynomial.zeroLocus (AlgebraicClosure K) I),
        e (c ⊗ₜ[K] Ideal.Quotient.mk I p) a = c * MvPolynomial.aeval a.val p

end Specs.JointGeometry
