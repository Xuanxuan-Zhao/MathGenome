import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LEntrySupport
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegime
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CWidthDef

open Filter MeasureTheory Set

namespace Specs.YeChenExp.LCutoffWidth

open CPuzzleDef CWidthDef LEntries Limits MRegime Scales

/-- The fixed-cutoff width estimate (23.3), uniform over histories at each
inner index. The source is arbitrary, including zero. -/
def cutoffWidth_spec : Prop :=
  ∀ {c : ℂ} {μ : ℂ → ℂ} {Γ E : Set ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {α : ℝ} {ν : ProbabilityMeasure ℂ},
    MRegime c μ → PuzzleBoundary c Γ → IsScale U r →
    FirstEntrySource c Γ μ E → IsEntryRadius c U r α →
    IsEntryDistributionLimit c U r α E ν →
    ∀ w ∈ entrySupport ν, ∀ (m : ℕ) (a δ : ℝ), 0 < a → 0 < δ →
      ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in freeFilter U,
        ∀ (x : ℂ) (j : ℕ), 1 ≤ j → PuzzleAdmissible c Γ x j m →
          ‖lagPoint c x j 0 / (r n : ℂ) - w‖ < ε →
          (∀ i : ℕ, 1 ≤ i → i < j → a * r n ≤ ‖lagPoint c x j i‖) →
          ENNReal.ofReal (δ * r n) ≤ Exp.b c j →
          ε ≤ relativeWidth c Γ x j m j

end Specs.YeChenExp.LCutoffWidth
