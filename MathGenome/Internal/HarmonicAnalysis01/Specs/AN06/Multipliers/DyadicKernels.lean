import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Multipliers.MihlinData
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The dyadic kernel bounds at the Mihlin derivative count (AN06-D03-07). -/

open MeasureTheory

namespace Specs.AN06.Multipliers.Mihlin

open Specs.AN06.Fourier (Euclidean)

/-- The constant is uniform in the symbol, its bound, the indices, the tail
radius, and the nonzero translation. -/
def dyadicKernelBoundsType : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {χ : Euclidean d → ℝ}, IsCutoff χ →
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (m : Euclidean d → ℂ) (A : ℝ), SymbolBound m A →
        (∀ j : ℤ,
          let L := inverseKernel χ m j
          Integrable L ∧ Integrable (gradient L) ∧
          (∫ x, ‖L x‖) + (∫ x, ‖gradient L x‖) ≤ C * A ∧
          ∀ R : ℝ, 1 ≤ R →
            (∫ x in {x | R < ‖x‖}, ‖L x‖) ≤
              C * A * R ^ (-((order d : ℝ) - (d : ℝ) / 2))) ∧
        (∀ (J : Finset ℤ) (h : Euclidean d), h ≠ 0 →
          let K := finiteKernel χ m J
          IntegrableOn (fun x => ‖K (x - h) - K x‖) {x | 2 * ‖h‖ < ‖x‖} ∧
          (∫ x in {x | 2 * ‖h‖ < ‖x‖}, ‖K (x - h) - K x‖) ≤ C * A)

end Specs.AN06.Multipliers.Mihlin
