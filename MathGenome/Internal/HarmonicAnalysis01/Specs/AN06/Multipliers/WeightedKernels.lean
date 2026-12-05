import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Multipliers.MihlinData
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Annular symbol regularity and the weighted (L^2) estimates used in the
dyadic kernel lemma (AN06-D03-07). -/

open MeasureTheory
open scoped ContDiff

namespace Specs.AN06.Multipliers.Mihlin

open Specs.AN06.Fourier (Euclidean)

noncomputable section

def annularSymbolRegularityType : Prop :=
  ∀ {d : ℕ} {χ : Euclidean d → ℝ}, IsCutoff χ →
    ∀ {m : Euclidean d → ℂ} {A : ℝ}, SymbolBound m A →
      ∀ j : ℤ,
        (∀ ξ : Euclidean d, ‖ξ‖ ≤ (1 / 2 : ℝ) → annularSymbol χ m j ξ = 0) ∧
        ContDiff ℝ (order d) (annularSymbol χ m j) ∧
        tsupport (annularSymbol χ m j) ⊆ Metric.closedBall 0 2

def inverseKernelWeightedBoundsType : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {χ : Euclidean d → ℝ}, IsCutoff χ →
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (m : Euclidean d → ℂ) (A : ℝ), SymbolBound m A → ∀ j : ℤ,
        ContDiff ℝ ∞ (inverseKernel χ m j) ∧
        MemLp (fun x => ((1 + ‖x‖) ^ order d : ℝ) • inverseKernel χ m j x) 2 volume ∧
        MemLp (fun x => ((1 + ‖x‖) ^ order d : ℝ) • gradient (inverseKernel χ m j) x) 2 volume ∧
        lpNorm (fun x => ((1 + ‖x‖) ^ order d : ℝ) • inverseKernel χ m j x) 2 volume +
          lpNorm (fun x => ((1 + ‖x‖) ^ order d : ℝ) • gradient (inverseKernel χ m j) x) 2 volume
          ≤ C * A

end

end Specs.AN06.Multipliers.Mihlin
