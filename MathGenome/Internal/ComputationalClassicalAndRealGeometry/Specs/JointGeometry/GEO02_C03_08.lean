import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C03_08_Powers
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C03_08_Separate
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_GroebnerDefs
import Mathlib.Algebra.MvPolynomial.Equiv

open scoped TensorProduct

namespace Specs.JointGeometry

/-- A separating last variable gives a univariate presentation and the reduced lex basis. -/
def separatingCoordinateShapeBasis : Prop :=
  ∀ (K : Type*) [Field K] (n : ℕ) (I : Ideal (MvPolynomial (Fin (n + 1)) K)),
    let B := MvPolynomial (Fin (n + 1)) K ⧸ I
    let D := Module.finrank K B
    let last := Fin.last n
    let x := Ideal.Quotient.mk I (MvPolynomial.X last)
    Module.Finite K B →
    0 < D →
    IsReduced (AlgebraicClosure K ⊗[K] B) →
    Function.Injective
      (fun a : MvPolynomial.zeroLocus (AlgebraicClosure K) I => a.val last) →
    ∃ (p : Polynomial K) (h : Fin (n + 1) → Polynomial K),
      p.Monic ∧ p.natDegree = D ∧ p.Separable ∧
      (∃ e : AdjoinRoot p ≃ₐ[K] B, e (AdjoinRoot.root p) = x) ∧
      (∀ i, i ≠ last → (h i).natDegree < D ∧
        Polynomial.aeval x (h i) = Ideal.Quotient.mk I (MvPolynomial.X i) ∧
        ∀ q : Polynomial K, q.natDegree < D →
          Polynomial.aeval x q = Ideal.Quotient.mk I (MvPolynomial.X i) → q = h i) ∧
      Groebner.isReducedGroebnerBasisValue MonomialOrder.lex I
        (List.ofFn fun i : Fin (n + 1) =>
          if i = last then p.toMvPolynomial last
          else MvPolynomial.X i - (h i).toMvPolynomial last) ∧
      (∀ a : Fin (n + 1) → AlgebraicClosure K,
        a ∈ MvPolynomial.zeroLocus (AlgebraicClosure K) I ↔
          Polynomial.aeval (a last) p = 0 ∧
          ∀ i, i ≠ last → a i = Polynomial.aeval (a last) (h i))

/-- Over an infinite field the last row of an invertible linear coordinate change
can be chosen to separate the geometric points of the quotient. -/
def infiniteFieldSeparatingCoordinate : Prop :=
  ∀ (K : Type*) [Field K] [Infinite K] (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) K)),
    let B := MvPolynomial (Fin (n + 1)) K ⧸ I
    Module.Finite K B →
    0 < Module.finrank K B →
    IsReduced (AlgebraicClosure K ⊗[K] B) →
    ∃ A : Matrix.GeneralLinearGroup (Fin (n + 1)) K,
      Function.Injective (fun a : MvPolynomial.zeroLocus (AlgebraicClosure K) I =>
        ∑ i, algebraMap K (AlgebraicClosure K)
          ((A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (Fin.last n) i) * a.val i)

end Specs.JointGeometry
