import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_VariableBlocks
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Homogenization in the appended variable, using Mathlib's total degree and
homogeneous components. -/

namespace JointGeometry.Specs.Homogenize

noncomputable section

universe u

def homogenizeToType :=
  ∀ {k : Type u} [CommSemiring k] {n : ℕ} (D : ℕ)
    (f : MvPolynomial (Fin n) k), f.totalDegree ≤ D → MvPolynomial (Fin (n + 1)) k

/-- In each term keep the original coefficient and append the power of the
new variable needed to reach the specified degree. -/
def homogenizeToValue : homogenizeToType :=
  fun D f _ =>
    ∑ a ∈ f.support,
      MvPolynomial.monomial (VariableBlocks.appendExponentValue a (D - a.degree)) (f.coeff a)

def homogenizeType :=
  ∀ {k : Type u} [CommSemiring k] {n : ℕ},
    MvPolynomial (Fin n) k → MvPolynomial (Fin (n + 1)) k

/-- Ordinary homogenization uses the actual total degree. -/
def homogenizeValue : homogenizeType :=
  fun f => homogenizeToValue f.totalDegree f le_rfl

def dehomogenizeType :=
  ∀ {k : Type u} [CommSemiring k] {n : ℕ},
    MvPolynomial (Fin (n + 1)) k →ₐ[k] MvPolynomial (Fin n) k

/-- Set the last variable to one and keep each of the original variables. -/
def dehomogenizeValue : dehomogenizeType :=
  fun {_} _ {n} => MvPolynomial.aeval (Fin.snoc (MvPolynomial.X (R := _) (σ := Fin n)) 1)

end

end JointGeometry.Specs.Homogenize
