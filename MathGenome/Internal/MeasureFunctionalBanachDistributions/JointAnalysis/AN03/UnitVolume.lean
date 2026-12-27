import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.C01_07
import Mathlib.MeasureTheory.Constructions.UnitInterval

noncomputable section
open MeasureTheory Set
open scoped unitInterval

namespace JointAnalysis.AN03.UnitVolume

abbrev borelVolume : Measure I := volume

/-- The same points with the completed sigma-algebra, for use as a vector measure domain. -/
abbrev Completed := NullMeasurableSpace I borelVolume

/-- Use this measure for Lp over the Lebesgue completion. -/
abbrev lebesgueVolume : Measure Completed := borelVolume.completion

theorem borel_space : (inferInstance : MeasurableSpace I) = borel I :=
  BorelSpace.measurable_eq

theorem borel_probability : IsProbabilityMeasure borelVolume := inferInstance

instance lebesgue_probability : IsProbabilityMeasure lebesgueVolume where
  measure_univ := measure_univ (μ := borelVolume)

theorem lebesgue_complete : lebesgueVolume.IsComplete := inferInstance

theorem extends_borel :
    (inferInstance : MeasurableSpace I) ≤ (inferInstance : MeasurableSpace Completed) ∧
    ∀ A : Set I, lebesgueVolume A = borelVolume A ∧
      borelVolume A = (volume : Measure ℝ) (Subtype.val '' A) :=
  ⟨(C01_05.complete_extension borelVolume).2.1, fun _ => ⟨rfl, unitInterval.volume_apply⟩⟩

theorem completed_trace :
    let μ : Measure ℝ := volume
    let c := eventuallyMeasurableSpace (inferInstance : MeasurableSpace ℝ) (ae μ)
    let t := @Subtype.instMeasurableSpace ℝ (fun x => x ∈ unitInterval) c
    ∃ h : (inferInstance : MeasurableSpace Completed) = t,
      cast (congrArg (@Measure I) h) lebesgueVolume =
        @Measure.comap I ℝ t c Subtype.val μ.completion :=
  C01_07.completion_restrict (volume : Measure ℝ) unitInterval measurableSet_Icc

end JointAnalysis.AN03.UnitVolume
