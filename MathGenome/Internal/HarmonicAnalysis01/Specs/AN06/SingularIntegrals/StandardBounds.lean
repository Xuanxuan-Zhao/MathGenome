import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.SingularIntegrals.Kernels

/-!
# Compatible extensions for two-variable standard kernels

The weak endpoint and open strong range of AN-06, Theorem 2.4. The same
endpoint action and family of strong actions agree on all intersections
of their domains, including the intersections with the original L² domain.
-/

open scoped NNReal

namespace Specs.AN06.SingularIntegrals

/-- Weak (1,1) and strong (p,p) extensions, with constants depending on
the dimension, the kernel parameters, and the L² operator norm. -/
def standardBoundsType : Prop :=
  ∃ (C₁ : ℕ → ℝ → ℝ≥0 → ℝ≥0 → ℝ≥0)
    (C : ℕ → Exponent → ℝ → ℝ≥0 → ℝ≥0 → ℝ≥0),
    ∀ (d : ℕ), 0 < d → ∀ (T : Operator d) (K : Kernel d) (α : ℝ) (A : ℝ≥0),
      StandardKernel T K α A →
      ∃ (S : Extension d) (R : ∀ p : Exponent, StrongOperator d p),
        Compatible T S ∧ WeakBound S (C₁ d α A ‖T‖₊) ∧
        (∀ p, ‖R p‖ ≤ C d p α A ‖T‖₊) ∧ (∀ p, Agrees T p (R p)) ∧
        PairwiseCompatible R ∧ EndpointCompatible S R

end Specs.AN06.SingularIntegrals
