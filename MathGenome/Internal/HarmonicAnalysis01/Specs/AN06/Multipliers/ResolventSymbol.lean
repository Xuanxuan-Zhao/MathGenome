import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Multipliers.MihlinData
import Mathlib.Analysis.Distribution.TemperateGrowth

/-! The symbol estimates for the uniform Laplacian resolvents. -/

namespace Specs.AN06.Multipliers.Resolvent

open Specs.AN06.Fourier (Euclidean)

noncomputable section

def symbolType : Type := ∀ {d : ℕ}, ℝ → Euclidean d → ℂ

def symbol : symbolType := fun s ξ =>
  Complex.ofReal ((1 + s * ‖ξ‖ ^ 2)⁻¹)

def symbolBoundType : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∃ A : ℝ, 0 ≤ A ∧
    ∀ s : ℝ, 0 < s → Mihlin.SymbolBound (symbol (d := d) s) A

def temperateGrowthType : Prop :=
  ∀ {d : ℕ} {s : ℝ}, 0 < s → (symbol (d := d) s).HasTemperateGrowth

end

end Specs.AN06.Multipliers.Resolvent
