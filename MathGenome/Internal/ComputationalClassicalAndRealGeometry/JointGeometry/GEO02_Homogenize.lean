import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_VariableBlocks
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_Homogenize

namespace JointGeometry.Homogenize

noncomputable section

universe u

variable {k : Type u} [CommSemiring k] {n : ℕ}

/-- Homogenize to degree `D` by appending the complementary exponent
to each monomial. -/
def homogenizeTo (D : ℕ) (f : MvPolynomial (Fin n) k) (_ : f.totalDegree ≤ D) :
    MvPolynomial (Fin (n + 1)) k :=
  ∑ a ∈ f.support,
    MvPolynomial.monomial (VariableBlocks.appendExponent a (D - a.degree)) (f.coeff a)

/-- Homogenize at the polynomial's total degree. -/
def homogenize (f : MvPolynomial (Fin n) k) : MvPolynomial (Fin (n + 1)) k :=
  homogenizeTo f.totalDegree f le_rfl

/-- Substitute one for the appended variable. -/
def dehomogenize : MvPolynomial (Fin (n + 1)) k →ₐ[k] MvPolynomial (Fin n) k :=
  MvPolynomial.aeval (VariableBlocks.appendPoint MvPolynomial.X 1)

@[simp] theorem homogenizeTo_zero (D : ℕ)
    (h : (0 : MvPolynomial (Fin n) k).totalDegree ≤ D) :
    homogenizeTo D 0 h = 0 := by
  simp [homogenizeTo]

@[simp] theorem homogenize_zero :
    homogenize (0 : MvPolynomial (Fin n) k) = 0 := by
  simp [homogenize]

@[simp] theorem dehomogenize_X_castSucc (i : Fin n) :
    dehomogenize (MvPolynomial.X i.castSucc : MvPolynomial (Fin (n + 1)) k) =
      MvPolynomial.X i := by
  rw [dehomogenize, MvPolynomial.aeval_X, VariableBlocks.appendPoint_castSucc]

@[simp] theorem dehomogenize_X_last :
    dehomogenize (MvPolynomial.X (Fin.last n) : MvPolynomial (Fin (n + 1)) k) = 1 := by
  rw [dehomogenize, MvPolynomial.aeval_X, VariableBlocks.appendPoint_last]

end

end JointGeometry.Homogenize
