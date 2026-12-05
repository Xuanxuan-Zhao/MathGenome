import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.SingularIntegrals.Kernels

/-!
# Weak endpoint for two-variable kernels

The weak endpoint of AN-06, Theorem 2.4. Only regularity in the
integration variable enters this estimate.
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace Specs.AN06.SingularIntegrals

open Specs.AN06.Fourier (Euclidean)

def standardWeakExtensionType : Prop :=
  ∃ C : ℕ → ℝ → ℝ≥0 → ℝ≥0 → ℝ≥0,
    ∀ (d : ℕ), 0 < d → ∀ (T : Operator d) (K : Kernel d) (α : ℝ) (A : ℝ≥0),
      0 < α → α ≤ 1 →
      KernelMeasurable K → OffSupport T K → KernelSize K A →
      KernelSecondRegularity K α A →
      P102.U2.CZWeak.CoreBound T (C d α A ‖T‖₊) ∧
        ∃ S : Extension d, Compatible T S ∧ WeakBound S (C d α A ‖T‖₊) ∧
          P102.U2.CZWeak.Approximates T S ∧ P102.U2.CZWeak.UniqueWeakExtension T S

end Specs.AN06.SingularIntegrals
