import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.SingularIntegrals.Kernels

/-! The open-range strong bound for the integral supremum in AN-06, Theorem 2.4. -/

open MeasureTheory
open scoped ENNReal NNReal

namespace Specs.AN06.SingularIntegrals

open Specs.AN06.Fourier (Euclidean)

/-- A finite constant works for the integral supremum and for every positive
radial cutoff. The real representative of the supremum agrees with its
extended-nonnegative value almost everywhere, by the finiteness assertion. -/
def strongTruncationType : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (T : Operator d) (K : Kernel d) (α : ℝ) (A : ℝ≥0),
    StandardKernel T K α A → ∀ p : Exponent,
    ∃ C : ℝ≥0, ∀ (f : Euclidean d → ℂ), MemLp f p.val volume →
      Measurable (maximalTruncation K f) ∧
      (∀ᵐ x ∂volume, maximalTruncation K f x < ∞) ∧
      MemLp (fun x => (maximalTruncation K f x).toReal) p.val volume ∧
      eLpNorm (fun x => (maximalTruncation K f x).toReal) p.val volume ≤
        (C : ℝ≥0∞) * eLpNorm f p.val volume ∧
      ∀ ε : ℝ, 0 < ε →
        MemLp (radialTruncation K f ε) p.val volume ∧
        eLpNorm (radialTruncation K f ε) p.val volume ≤ (C : ℝ≥0∞) * eLpNorm f p.val volume

end Specs.AN06.SingularIntegrals
