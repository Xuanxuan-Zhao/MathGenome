import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.FunctionSpaces.BesselData
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.FunctionSpaces.DyadicPieces
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Multipliers.MihlinData

/-! The two families of symbols used in the Bessel potential square norm proof. -/

open scoped ContDiff BigOperators

namespace Specs.AN06.FunctionSpaces

open Specs.AN06.Fourier (Euclidean)
open Specs.AN06.Multipliers.Mihlin (SymbolBound)

noncomputable section

/-- A single real even profile supplies the reproducing cutoffs at all positive
indices. The zeroth cutoff uses just the outer factor. -/
def besselReproducingCutoff (χ : DyadicCutoff d) : ℕ → Euclidean d → ℝ
  | 0 => fun ξ => χ ((1 / 2 : ℝ) • ξ)
  | k + 1 => fun ξ =>
    let η := ((2 : ℝ) ^ (k + 1))⁻¹ • ξ
    χ ((1 / 2 : ℝ) • η) * (1 - χ ((4 : ℝ) • η))

/-- The symbol carrying (J^s f) to the weighted dyadic piece. -/
def besselDyadicSymbol (χ : DyadicCutoff d) (s : ℝ) (j : ℕ) (ξ : Euclidean d) : ℂ :=
  ((2 : ℝ) ^ ((j : ℝ) * s) : ℝ) * (dyadicSymbol χ j ξ : ℂ) * besselSymbol (-s) ξ

/-- The symbol for the corresponding test function in the dual pairing. -/
def besselReproducingSymbol (χ : DyadicCutoff d) (s : ℝ) (j : ℕ) (ξ : Euclidean d) : ℂ :=
  ((2 : ℝ) ^ (-(j : ℝ) * s) : ℝ) * (besselReproducingCutoff χ j ξ : ℂ) * besselSymbol s ξ

def besselReproducingCutoffType : Type :=
  ∀ {d : ℕ}, DyadicCutoff d → ℕ → Euclidean d → ℝ

def besselWeightedSymbolType : Type :=
  ∀ {d : ℕ}, DyadicCutoff d → ℝ → ℕ → Euclidean d → ℂ

def besselReproducingCutoffPropertiesType : Prop :=
  ∀ {d : ℕ} (χ : DyadicCutoff d) (j : ℕ),
    ContDiff ℝ ∞ (besselReproducingCutoff χ j) ∧
    HasCompactSupport (besselReproducingCutoff χ j) ∧
    Function.Even (besselReproducingCutoff χ j) ∧
    (∀ ξ ∈ tsupport (dyadicSymbol χ j), besselReproducingCutoff χ j ξ = 1) ∧
    (∀ ξ ∈ tsupport (besselReproducingCutoff χ j), ‖ξ‖ ≤ 4 * (2 : ℝ) ^ j) ∧
    (0 < j → ∀ ξ ∈ tsupport (besselReproducingCutoff χ j), (2 : ℝ) ^ j / 4 ≤ ‖ξ‖)

def besselSignedSymbolsType : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ (χ : DyadicCutoff d) (s : ℝ),
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ (J : Finset ℕ) (ε : ℕ → ℝ), (∀ j ∈ J, |ε j| ≤ 1) →
        let m := fun ξ => ∑ j ∈ J, (ε j : ℂ) * besselDyadicSymbol χ s j ξ
        let n := fun ξ => ∑ j ∈ J, (ε j : ℂ) * besselReproducingSymbol χ s j ξ
        (ContDiff ℝ ∞ m ∧ HasCompactSupport m ∧ SymbolBound m A) ∧
        (ContDiff ℝ ∞ n ∧ HasCompactSupport n ∧ SymbolBound n A)

end

end Specs.AN06.FunctionSpaces
