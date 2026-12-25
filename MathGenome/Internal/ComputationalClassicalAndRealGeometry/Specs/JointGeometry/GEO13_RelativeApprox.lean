import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_SmoothIdeal
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ApproximateC1

open scoped ContDiff
open Set MvPolynomial

namespace Specs.JointGeometry.RelativeApprox

open RealAffine

/-- Uniform value and first coordinate derivative error on a fixed set. -/
def C1Close {n : ℕ} (S : Set (Point n)) (ε : ℝ) (g f : Point n → ℝ) : Prop :=
  ∀ x ∈ S, |g x - f x| < ε ∧ ∀ j : Fin n,
    |fderiv ℝ g x (Pi.single j 1) - fderiv ℝ f x (Pi.single j 1)| < ε

/-- Relative polynomial approximation on an arbitrary closed box. -/
def PolynomialApproximation : Prop :=
  ∀ {n m : ℕ} {L : Set (Point n)} (p : Fin m → Poly n) (F : Point n → ℝ),
    IsCompact L → isAlgebraic L → isNonsingular L →
    Ideal.span (range p) = vanishingIdeal L →
    ContDiff ℝ ∞ F → (∀ x ∈ L, F x = 0) →
    ∀ (a b : Point n) (ε : ℝ), 0 < ε →
      ∃ q : Poly n, q ∈ vanishingIdeal L ∧ C1Close (Icc a b) ε (fun x => eval x q) F

/-- Relative approximation with simultaneous global value control and local C¹ control. -/
def QuotientApproximation : Prop :=
  ∀ {n m : ℕ} {L : Set (Point n)} (p : Fin m → Poly n) (F : Point n → ℝ),
    IsCompact L → isAlgebraic L → isNonsingular L →
    Ideal.span (range p) = vanishingIdeal L →
    ContDiff ℝ ∞ F → (∀ x ∈ L, F x = 0) → HasCompactSupport F →
    ∀ (a b : Point n) (ε δ : ℝ), 0 < ε → 0 < δ →
      ∃ q d : Poly n, q ∈ vanishingIdeal L ∧ (∀ x, 0 < eval x d) ∧
        (∀ x, |eval x q / eval x d - F x| < ε) ∧
        C1Close (Icc a b) δ (fun x => eval x q / eval x d) F

end Specs.JointGeometry.RelativeApprox
