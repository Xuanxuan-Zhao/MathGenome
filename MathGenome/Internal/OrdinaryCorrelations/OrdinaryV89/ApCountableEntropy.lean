import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApCountableEntropy
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApEntropy
import Batteries.Tactic.OpenPrivate

open MeasureTheory
open scoped ENNReal

namespace OrdinaryV89.ApCountableEntropy

open private entropy_of_measurable from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApEntropy

theorem conditioningDecreases : Specs.ConditioningDecreases :=
  ApEntropy.conditioningDecreases

theorem conditionalChainRule : Specs.ConditionalChainRule :=
  ApEntropy.conditionalChainRule

theorem conditionalSubadditivity : Specs.ConditionalSubadditivity :=
  ApEntropy.conditionalSubadditivity

theorem entropyOfDeterminedLetter : Specs.EntropyOfDeterminedLetter := by
  intro α β Ω _ _ m mα _ _ _ μ _ G A B hG hA hB
  exact ⟨entropy_of_measurable (m := m) (μ := μ) (sup_le hG hA.comap_le) hB,
    ApEntropy.entropyOfDeterminedLetter (m := m) μ hG hA hB⟩

theorem entropyZeroIff : Specs.EntropyZeroIff :=
  ApEntropy.entropyZeroIff

theorem zeroConditionalEntropyRecovery : Specs.ZeroConditionalEntropyRecovery :=
  ApEntropy.zeroConditionalEntropyRecovery

theorem zeroConditionalEntropyIffRecoverable : Specs.ZeroConditionalEntropyIffRecoverable := by
  intro α Ω _ m _ _ μ _ G A hG hA
  constructor
  · intro h
    obtain ⟨R, hR, hRA, _⟩ := zeroConditionalEntropyRecovery (m := m) μ hG hA h
    exact ⟨R, hR, hRA⟩
  · rintro ⟨R, hR, hRA⟩
    classical
    have hlaw (a : α) :
        (fun ω => @conditionalLaw _ _ m μ G A ω a) =ᵐ[μ]
          (fun ω => @conditionalLaw _ _ m μ G R ω a) := by
      have hatom : (A ⁻¹' {a}).indicator (fun _ => (1 : ℝ≥0∞)) =ᵐ[μ]
          (R ⁻¹' {a}).indicator (fun _ => (1 : ℝ≥0∞)) := by
        filter_upwards [hRA] with ω hω
        simp [Set.indicator_apply, hω]
      filter_upwards [condLExp_congr_ae (mΩ := G) hatom] with ω hω
      exact congrArg ENNReal.toReal hω
    calc
      @conditionalEntropy _ _ m μ G A = @conditionalEntropy _ _ m μ G R := by
        apply lintegral_congr_ae
        filter_upwards [ae_all_iff.mpr hlaw] with ω hω
        exact congrArg entropy (funext hω)
      _ = 0 := entropy_of_measurable (m := m) (μ := μ) hG hR

end OrdinaryV89.ApCountableEntropy
