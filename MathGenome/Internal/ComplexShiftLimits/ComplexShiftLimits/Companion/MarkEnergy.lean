import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.MarkEnergy
import MathGenome.Internal.ShiftLimits.ShiftLimits.Coding.Energy

open Filter MeasureTheory OrdinaryV89
open scoped ENNReal

namespace ComplexShiftLimits.Companion.MarkEnergy

open CodingModelSpec CodingObservableSpec CodingDrawsSpec MarkEnergySpec

noncomputable section

universe u

private theorem meanMarkCost_eq {Ω : Type u} [MeasurableSpace Ω] {Q : PrefixModel Ω}
    (O : Observable Q) (ρ : ProfiniteInt → ℝ) (H : ℕ) (C₀ D₀ : ℝ) (b : ℕ+) :
    meanMarkCost O ρ H C₀ D₀ b = CodingEnergySpec.chargedMean O ρ H C₀ D₀ b := by
  let : IsFiniteMeasure (auxiliaryLaw H) := by
    unfold auxiliaryLaw
    constructor
    simp only [Measure.smul_apply, Measure.finsetSum_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← auxiliaryNormalizer]
    exact lt_of_le_of_lt (ENNReal.inv_mul_le_one _) ENNReal.one_lt_top
  let : IsFiniteMeasure (singleMarkLaw H D₀) := by
    constructor
    simp [singleMarkLaw, uniformUnit, Real.volume_Ioo, ENNReal.add_lt_top]
  let : IsFiniteMeasure (marksLaw H C₀ D₀) := by
    unfold marksLaw
    infer_instance
  let : IsFiniteMeasure DivisorPosteriorDataSpec.windowOffsetLaw :=
    Real.isFiniteMeasure_restrict_Ico 0 1
  let integrand (draw : Ω × ℕ × Marks H C₀ × ℝ) :=
    CodingCenterEnergySpec.chargedEnergy O H C₀ D₀ b
      (DivisorPosteriorDataSpec.positiveScale draw.2.1) ρ draw.1 draw.2.2.1 draw.2.2.2
  have reassociate := measurePreserving_prodAssoc (Q.M DivisorPosteriorDataSpec.unitCutoff)
    (auxiliaryLaw H) ((marksLaw H C₀ D₀).prod DivisorPosteriorDataSpec.windowOffsetLaw)
  exact reassociate.integral_comp' integrand

/-- Mean cost of changing an eligible prime mark at the origin, companion C7.1. -/
theorem markEnergy : markEnergyStatement.{u} := by
  intro Ω mΩ P O η s
  obtain ⟨Q, hscale, O', hV, hχ, hletter, hbound⟩ := ShiftLimits.Coding.energy O s
  refine ⟨Q, hscale, O', hV, hχ, hletter, ?_⟩
  intro C₀ D₀ hparams ε hε
  filter_upwards [hbound C₀ D₀ hparams.1 hparams.2 ε hε] with H hH
  intro b hb
  rw [meanMarkCost_eq]
  exact hH b hb

end

end ComplexShiftLimits.Companion.MarkEnergy
