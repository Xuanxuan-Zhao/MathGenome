import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace JointGeometry.MarkovBox

open Set

/-- The uniform norm on the symmetric closed interval. -/
noncomputable def intervalSupNorm (b : ℝ) (p : Polynomial ℝ) : ℝ :=
  sSup ((fun x => |p.eval x|) '' Icc (-b) b)

/-- The square with both coordinates in the symmetric closed interval. -/
def square (b : ℝ) : Set (Fin 2 → ℝ) :=
  univ.pi fun _ => Icc (-b) b

/-- The uniform norm on the closed square. -/
noncomputable def squareSupNorm (b : ℝ) (P : MvPolynomial (Fin 2) ℝ) : ℝ :=
  sSup ((fun x => |MvPolynomial.eval x P|) '' square b)

/-- Vary coordinate `i` and fix the other coordinate at its value in `x`. -/
noncomputable def coordinateSlice (i : Fin 2) (x : Fin 2 → ℝ)
    (P : MvPolynomial (Fin 2) ℝ) : Polynomial ℝ :=
  P.eval₂ Polynomial.C (fun j => if j = i then Polynomial.X else Polynomial.C (x j))

namespace Expected

def intervalMarkov : Prop :=
  ∀ (b : ℝ), 0 < b → ∀ (r : ℕ) (p : Polynomial ℝ), p.natDegree ≤ r →
    intervalSupNorm b p.derivative ≤ (r : ℝ) ^ 2 / b * intervalSupNorm b p

def coordinateSliceDegree : Prop :=
  ∀ (P : MvPolynomial (Fin 2) ℝ) (i : Fin 2) (x : Fin 2 → ℝ),
    (coordinateSlice i x P).natDegree ≤ P.totalDegree

def coordinateSliceDerivative : Prop :=
  ∀ (P : MvPolynomial (Fin 2) ℝ) (i : Fin 2) (x : Fin 2 → ℝ),
    (coordinateSlice i x P).derivative = coordinateSlice i x (MvPolynomial.pderiv i P)

def partialDerivativeDegree : Prop :=
  ∀ (P : MvPolynomial (Fin 2) ℝ) (i : Fin 2),
    (MvPolynomial.pderiv i P).totalDegree ≤ P.totalDegree

def firstPartialMarkov : Prop :=
  ∀ (b : ℝ), 0 < b → ∀ (r : ℕ) (P : MvPolynomial (Fin 2) ℝ), P.totalDegree ≤ r →
    ∀ i : Fin 2, squareSupNorm b (MvPolynomial.pderiv i P) ≤
      (r : ℝ) ^ 2 / b * squareSupNorm b P

def secondPartialMarkov : Prop :=
  ∀ (b : ℝ), 0 < b → ∀ (r : ℕ) (P : MvPolynomial (Fin 2) ℝ), P.totalDegree ≤ r →
    ∀ i j : Fin 2, squareSupNorm b (MvPolynomial.pderiv i (MvPolynomial.pderiv j P)) ≤
      (r : ℝ) ^ 4 / b ^ 2 * squareSupNorm b P

end Expected
end JointGeometry.MarkovBox
