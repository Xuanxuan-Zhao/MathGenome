import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C03_08_Split
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.Separable

open scoped TensorProduct

namespace Specs.JointGeometry

/-- The residue class of a separating coordinate generates the geometrically
reduced quotient, with the powers below its dimension as a basis. The finite
variable type uses a distinguished index for the last coordinate. -/
def separatingCoordinatePowerBasis : Prop :=
  ∀ (K σ : Type*) [Field K] [Finite σ]
    (I : Ideal (MvPolynomial σ K)) (last : σ),
    let B := MvPolynomial σ K ⧸ I
    let D := Module.finrank K B
    let x := Ideal.Quotient.mk I (MvPolynomial.X last)
    Module.Finite K B →
    0 < D →
    IsReduced (AlgebraicClosure K ⊗[K] B) →
    Function.Injective
      (fun a : MvPolynomial.zeroLocus (AlgebraicClosure K) I => a.val last) →
    (∃ b : Module.Basis (Fin D) K B, ∀ j, b j = x ^ (j : ℕ)) ∧
    (∀ i : σ, i ≠ last → ∃! h : Polynomial K,
      h.natDegree < D ∧ Polynomial.aeval x h = Ideal.Quotient.mk I (MvPolynomial.X i)) ∧
    ∃ p : Polynomial K, p.Monic ∧ p.natDegree = D ∧ p.Separable ∧
      Polynomial.aeval x p = 0 ∧
      ∃ e : AdjoinRoot p ≃ₐ[K] B, e (AdjoinRoot.root p) = x

end Specs.JointGeometry
