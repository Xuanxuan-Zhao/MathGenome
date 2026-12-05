import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Oscillatory.BochnerRieszKernel
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

open MeasureTheory
open scoped ENNReal NNReal FourierTransform SchwartzMap

namespace FourierAN06.Oscillatory.BochnerRieszNecessitySpec

open BochnerRieszSpec (Space)

def actionType : Type := {n : ℕ} → ℝ → 𝓢(Space n, ℂ) → Space n → ℂ

noncomputable def action : actionType :=
  fun {_} δ f => 𝓕⁻ (fun ξ => BochnerRieszSpec.multiplier δ ξ * 𝓕 (f : _ → ℂ) ξ)

/-- Necessity for the unit-radius means, including equality in the critical inequality. -/
def unboundedOnSchwartz : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (δ : ℝ), 0 ≤ δ → ∀ (p : ℝ≥0∞), 1 ≤ p →
    δ ≤ (n : ℝ) * |(p⁻¹).toReal - 1 / 2| - 1 / 2 →
    ¬ ∃ C : ℝ≥0, ∀ f : 𝓢(Space n, ℂ),
      eLpNorm (action δ f) p volume ≤ (C : ℝ≥0∞) * eLpNorm (f : _ → ℂ) p volume

end FourierAN06.Oscillatory.BochnerRieszNecessitySpec
