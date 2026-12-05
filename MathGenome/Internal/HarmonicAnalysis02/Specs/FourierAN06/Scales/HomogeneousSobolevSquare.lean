import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.Lifting

/-! The homogeneous Sobolev characterization of AN06-D04-09. -/

open MeasureTheory
open scoped ENNReal NNReal

namespace Specs.FourierAN06.Scales

open Specs.AN06.Fourier
open Lifting (IsHomogeneousLift)

/-- The (L^p) representative is an ordinary almost-everywhere class. The
equality of distributions is taken in the quotient by polynomials. -/
def homogeneousSobolevSquareType : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (r : HomogeneousResolution d) (s : ℝ) (p : ℝ≥0∞)
    (hp : 1 < p), p < ∞ →
    letI : Fact (1 ≤ p) := ⟨hp.le⟩
    ∃ J : PolynomialQuotient d ≃L[ℂ] PolynomialQuotient d,
      IsHomogeneousLift s J.toContinuousLinearMap ∧
      IsHomogeneousLift (-s) J.symm.toContinuousLinearMap ∧
      ∃ A B : ℝ≥0, 0 < A ∧ 0 < B ∧ ∀ Q : PolynomialQuotient d,
        let N := homogeneousTriebelLizorkinNorm r s p 2 Q
        let represents := fun f : Lp ℂ p (volume : Measure (Euclidean d)) =>
          (polynomials d).mkQ (Tempered.regularLp f) = J Q
        (N < ∞ ↔ ∃ f, represents f) ∧
        (∀ f g, represents f → represents g → f = g) ∧
        ∀ f, represents f → ‖f‖ₑ ≤ (A : ℝ≥0∞) * N ∧ N ≤ (B : ℝ≥0∞) * ‖f‖ₑ

end Specs.FourierAN06.Scales
