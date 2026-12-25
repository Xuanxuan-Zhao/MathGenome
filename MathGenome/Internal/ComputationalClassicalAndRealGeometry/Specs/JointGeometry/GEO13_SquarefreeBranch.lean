import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.FieldTheory.Separable

namespace JointGeometry.Specs

/-- Outside one exceptional polynomial in the parameters, the equation in the
last variable has the same roots as a separable equation of fixed positive
degree. Coefficient evaluation works over both the reals and the complex numbers. -/
def squarefreeBranch : Prop :=
  ∀ (n : ℕ) (P : Polynomial (MvPolynomial (Fin n) ℝ)),
    P ≠ 0 → 0 < P.natDegree →
    ∃ (Q : Polynomial (MvPolynomial (Fin n) ℝ)) (b : MvPolynomial (Fin n) ℝ),
      b ≠ 0 ∧ 0 < Q.natDegree ∧
        ∀ (K : Type) [Field K] (i : ℝ →+* K) (x : Fin n → K),
          let ev := MvPolynomial.eval₂Hom i x
          ev b ≠ 0 →
            (P.map ev).natDegree = P.natDegree ∧
            (Q.map ev).natDegree = Q.natDegree ∧
            (Q.map ev).Separable ∧
            ∀ z : K, (P.map ev).eval z = 0 ↔ (Q.map ev).eval z = 0

end JointGeometry.Specs
