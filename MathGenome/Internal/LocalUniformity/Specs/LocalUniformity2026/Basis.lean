import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Geom
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees

open scoped BigOperators

namespace LocalUniformity.BasisSpec

universe u v w

def adaptedIntegralBasisStatement : Prop :=
  ∀ (N : NilpotentLieGroup.{u, v}) (k : ℕ) (M : FilteredNilmanifold N k),
    ∃ d, Nonempty (AdaptedIntegralBasis M d)

/-- Each output agrees with the indicated linear part up to a polynomial in
the strictly earlier coordinates. The input labels distinguish the factors. -/
def IsTriangularPolynomial {ι : Type w} {d : ℕ} [Fintype ι]
    (linear : (ι × Fin d → ℝ) → Fin d → ℝ)
    (f : (ι × Fin d → ℝ) → Fin d → ℝ) : Prop :=
  ∀ j : Fin d, ∃ p : MvPolynomial (ι × Fin d) ℝ,
    (∀ a ∈ p.support, 2 ≤ a.sum (fun _ n => n) ∧ ∀ q, a q ≠ 0 → q.2 < j) ∧
      (∀ t, f t j = linear t j + p.eval t)

def triangularChartLawsStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u, v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d),
    let E := orderedExponential (fun l => B.basis l)
    let input (t : Unit × Fin d → ℝ) := fun j => t ((), j)
    IsTriangularPolynomial input (fun t j => B.basis.repr (N.log (E (input t))) j) ∧
    IsTriangularPolynomial input (fun t => B.orderedChart (N.exp (B.basis.equivFun.symm (input t)))) ∧
    IsTriangularPolynomial (ι := Bool) (fun t j => t (false, j) + t (true, j))
      (fun t => B.orderedChart (E (fun j => t (false, j)) * E (fun j => t (true, j)))) ∧
    IsTriangularPolynomial (fun t j => -input t j)
      (fun t => B.orderedChart ((E (input t))⁻¹))

/-- The common factorial denominator for the ordinary monomial coefficients. -/
def factorialDenominatorsStatement : Prop :=
  ∀ {ι : Type w} [Fintype ι] (p : MvPolynomial ι ℝ) (D : ℕ),
    p.totalDegree ≤ D →
    (∀ z : ι → ℤ, ∃ n : ℤ, p.eval (fun i => (z i : ℝ)) = (n : ℝ)) →
    ∀ a : ι →₀ ℕ, ∃ n : ℤ, (D.factorial : ℝ) * p.coeff a = (n : ℝ)

def rationalBracketsStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u, v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (i j l : Fin d),
    ∃ c : ℚ, (c : ℝ) = B.basis.repr ⁅B.basis i, B.basis j⁆ l

end LocalUniformity.BasisSpec
