import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_GradedPieces
import MathGenome.Internal.AlgebraCore.Specs.P103.Ch06.HilbertSerreDimension

namespace Specs.JointGeometry.GEO02.C04_05_Dimension

open ModuleDefs GradedPieces
open _root_.P103.HilbertSerreLength (RationalPresentation EventuallyPolynomial)

noncomputable section

/-- The integer-valued Hilbert function of the total-degree pieces of the quotient. -/
def standardFieldHilbertFunction {k : Type*} [Field k] {n : ℕ}
    (I : Ideal (Polynomial k n)) (j : ℤ) : ℤ :=
  (Module.finrank k (idealQuotientPiece I j) : ℤ)

def standardFieldHilbertFunctionType :=
  ∀ {k : Type*} [Field k] {n : ℕ}, Ideal (Polynomial k n) → ℤ → ℤ

/-- For a nonzero standard graded quotient, the Hilbert series has a
polynomial numerator over the indicated power of (1-t). Its pole order
is that exponent: it is zero in the regular case, and in positive
dimension the numerator is nonzero at 1. The presentation uses the
unshifted power series with the actual Hilbert function as coefficients. -/
def hilbertSeriesDimensionType : Prop :=
  ∀ {k : Type*} [Field k] {n : ℕ} (I : Ideal (Polynomial k n)), I ≠ ⊤ →
    (∀ (e : ℕ) (f : Polynomial k n), f ∈ I → MvPolynomial.homogeneousComponent e f ∈ I) →
    ∃ (d : ℕ) (p : Polynomial ℤ) (q : Polynomial ℚ),
      ringKrullDim (Polynomial k n ⧸ I) = (d : WithBot ℕ∞) ∧
      RationalPresentation (standardFieldHilbertFunction I) 0 p d ∧
      (d = 0 ∨ p.eval 1 ≠ 0) ∧
      (∀ (e : ℕ) (r : Polynomial ℤ),
        RationalPresentation (standardFieldHilbertFunction I) 0 r e → d ≤ e) ∧
      EventuallyPolynomial (standardFieldHilbertFunction I) q ∧
      (d = 0 → q = 0 ∧ ∃ J : ℤ, ∀ j ≥ J, standardFieldHilbertFunction I j = 0) ∧
      (0 < d → q ≠ 0 ∧ q.natDegree = d - 1)

end

end Specs.JointGeometry.GEO02.C04_05_Dimension
