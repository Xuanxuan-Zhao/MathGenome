import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Regular

open MeasureTheory

namespace Specs.JointExpansions.AN13

def eq_of_monomial_moments : Prop :=
  ∀ (d : ℕ) (K : Set (Fin d → ℝ)) [CompactSpace K]
    (μ ν : Measure K) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [μ.Regular] [ν.Regular],
    (∀ n : Fin d → ℕ, (∫ x : K, ∏ i, x.val i ^ n i ∂μ) =
      ∫ x : K, ∏ i, x.val i ^ n i ∂ν) → μ = ν

end Specs.JointExpansions.AN13
