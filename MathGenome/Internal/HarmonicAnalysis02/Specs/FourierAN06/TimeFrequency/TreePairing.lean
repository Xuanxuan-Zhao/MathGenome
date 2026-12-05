import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.TimeFrequency.Tiles

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace Specs.FourierAN06.TimeFrequency

/-- The tree pairing estimate, with absolute values on the individual selected pairings. -/
noncomputable def TreePairing : Prop :=
  ∀ (φ : SchwartzMap ℝ ℂ), AdmissibleProfile φ → ∃ C : ℝ, 0 < C ∧
    ∀ (T : Finset Tile) (Q : Tile) (f h : ℝ → ℂ) (F : Set ℝ) (N : ℝ → ℝ),
      IsTree T Q → (∀ P ∈ T, Integrable (fun x => f x * star (packet φ P x)) volume) →
      MeasurableSet F → volume F < ∞ → Measurable N → Measurable h →
      (∀ x, ‖h x‖ ≤ F.indicator (fun _ => (1 : ℝ)) x) →
      (∑ P ∈ T, ‖coefficient φ f P‖ *
        ‖∫ x, P.frequency.right.carrier.indicator
          (fun _ => packet φ P x * star (h x)) (N x)‖) ≤
        C * Q.length * size T φ f * density T F N

end Specs.FourierAN06.TimeFrequency
