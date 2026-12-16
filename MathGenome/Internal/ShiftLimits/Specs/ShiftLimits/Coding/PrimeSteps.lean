import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubesDefs
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.PrimeBand

open scoped BigOperators

namespace ShiftLimits.Coding.PrimeStepsSpec

open LocalUniformity (primeBand)
open OrdinaryV89 (blockGowers)

/-- Lemma 27.3. The length-`P` block starts at zero. The translated words
are bounded at the signed addresses read by the prime steps. The constant
and threshold are uniform over the words for each fixed family of slopes. -/
def primeStepsStatement : Prop :=
  ∀ {l : ℕ} (d : Fin l → ℤ), 1 ≤ l → Function.Injective d →
    (∀ j, d j ≠ 0) →
    ∃ C : ℝ, 0 < C ∧ ∃ P₀ : ℕ, ∀ P : ℕ, P₀ ≤ P →
      ∀ (f : ℤ → ℂ) (v : Fin l → ℤ → ℂ),
        (∀ i ∈ Finset.Ico (0 : ℤ) (P : ℤ), ‖f i‖ ≤ 1) →
        (∀ j (i : ℤ), i ∈ Finset.Ico (0 : ℤ) (P : ℤ) →
          ∀ q ∈ primeBand P, ‖v j (i + d j * (q : ℤ))‖ ≤ 1) →
        (∑ q ∈ primeBand P,
          ‖(∑ i ∈ Finset.Ico (0 : ℤ) (P : ℤ), f i * ∏ j, v j (i + d j * (q : ℤ))) /
            (P : ℂ)‖) / ((primeBand P).card : ℝ) ≤ C * blockGowers (l + 1) P f

end ShiftLimits.Coding.PrimeStepsSpec
