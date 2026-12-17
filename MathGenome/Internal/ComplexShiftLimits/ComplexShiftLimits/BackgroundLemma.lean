import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.BackgroundLemma
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ZeroBackground
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CentreRotation

open MeasureTheory

namespace ComplexShiftLimits

open BackgroundLemmaSpec
open ShiftLimits.ProcessSpec (Path)
open EntropySpec (processEntropy)

private theorem jointPolynomialBackgroundEntropyZero :
    jointPolynomialBackgroundEntropyZeroStatement := by
  intro d β ν input
  let record (x : ResidueSpec.ProfiniteInt × (ℝ × Path Circle)) :
      Path ((ResidueSpec.ProfiniteInt × Circle) × ℝ) :=
    fun h => ((profiniteResiduePath x.1 h, x.2.2 h), x.2.1)
  let forgetPosition (x : Path ((ResidueSpec.ProfiniteInt × Circle) × ℝ)) :
      Path (ResidueSpec.ProfiniteInt × Circle) := fun h => (x h).1
  have hresidue : Measurable ZeroBackgroundSpec.profiniteResiduePath := by
    apply measurable_pi_iff.mpr
    intro h
    exact measurable_id.add measurable_const
  have hrecord : Measurable record :=
    measurable_pi_iff.mpr fun h =>
      (((measurable_pi_apply h).comp (hresidue.comp measurable_fst)).prodMk
        ((measurable_pi_apply h).comp (measurable_snd.comp measurable_snd))).prodMk
          (measurable_fst.comp measurable_snd)
  have hforget : Measurable forgetPosition :=
    measurable_pi_iff.mpr fun h => measurable_fst.comp (measurable_pi_apply h)
  have hmodel :
      ShiftLimits.ProcessSpec.Stationary (input.map record) ∧
        processEntropy (input.map record) = 0 :=
    markedResiduePhaseEntropyZero ν (Or.inr ⟨d, β, rfl⟩)
  have hmap : (input.map record).map forgetPosition = input.map (forgetPosition ∘ record) :=
    Subtype.ext (Measure.map_map hforget hrecord)
  have hle := processEntropyFactorLe (input.map record) hmodel.1 forgetPosition hforget
    (Filter.Eventually.of_forall fun _ => rfl)
  rw [hmap] at hle
  exact le_antisymm (hle.trans_eq hmodel.2) bot_le

theorem backgroundLemma : backgroundLemmaStatement :=
  ⟨profiniteResidueEntropyZero, fixedPhaseEntropyZero, polynomialPhaseEntropyZero,
    jointPolynomialBackgroundEntropyZero, residuePhaseObservationEntropyZero,
    twistedCentreCluster⟩

end ComplexShiftLimits
