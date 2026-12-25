import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_AffineCharts
import Mathlib.Analysis.Calculus.ContDiff.Basic

open Set JointGeometry.Nash

namespace Specs.JointGeometry.SmoothIdeal

open RealAffine

/-- Smooth division by a finite family generating the real vanishing ideal.
The coefficients can all be chosen compactly supported if the dividend is. -/
def SmoothIdealDivision : Prop :=
  ∀ {n m : ℕ} {L : Set (Point n)} (p : Fin m → Poly n) (F : Euclidean n → ℝ),
    IsCompact L → isAlgebraic L → isNonsingular L →
    Ideal.span (range p) = vanishingIdeal L →
    ContDiff ℝ (⊤ : ℕ∞) F →
    (∀ z : Euclidean n, coordinates n z ∈ L → F z = 0) →
    ∃ H : Fin m → Euclidean n → ℝ,
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (H i)) ∧
      (∀ z, F z = ∑ i, MvPolynomial.eval (coordinates n z) (p i) * H i z) ∧
      (HasCompactSupport F → ∀ i, HasCompactSupport (H i))

end Specs.JointGeometry.SmoothIdeal
