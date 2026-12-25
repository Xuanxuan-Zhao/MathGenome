import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Polynomial.Resultant.Basic

namespace JointGeometry.GEO02_C03_04_Projective.Specs

open Polynomial

universe u

/-- A projective zero is represented by a nonzero vector of homogeneous coordinates. -/
def resultant_eq_zero_iff_projective_root : Prop :=
  ∀ {K : Type u} [Field K] (f g : K[X]) (m n : ℕ),
    f.natDegree ≤ m → g.natDegree ≤ n → 0 < m → 0 < n →
    (f.resultant g m n = 0 ↔
      ∃ x : Fin 2 → AlgebraicClosure K, x ≠ 0 ∧
        MvPolynomial.eval x ((f.map (algebraMap K (AlgebraicClosure K))).homogenize m) = 0 ∧
        MvPolynomial.eval x ((g.map (algebraMap K (AlgebraicClosure K))).homogenize n) = 0)

/-- Evaluation at the representative `(1, 0)` gives the coefficient at the specified degree. -/
def homogenize_eval_at_infinity : Prop :=
  ∀ {K : Type u} [Field K] (f : K[X]) (m : ℕ),
    MvPolynomial.eval (![1, 0] : Fin 2 → AlgebraicClosure K)
      ((f.map (algebraMap K (AlgebraicClosure K))).homogenize m) =
        algebraMap K (AlgebraicClosure K) (f.coeff m)

end JointGeometry.GEO02_C03_04_Projective.Specs
