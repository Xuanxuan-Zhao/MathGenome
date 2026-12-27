import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Measure.NullMeasurable

noncomputable section
open MeasureTheory Set
open scoped unitInterval

namespace Specs.JointAnalysis.AN03.UnitVolume

def borelVolumeType := Measure I
abbrev borelVolumeValue : Measure I := volume

def CompletedType := Type
abbrev CompletedValue := NullMeasurableSpace I borelVolumeValue

def lebesgueVolumeType := Measure CompletedValue
abbrev lebesgueVolumeValue : Measure CompletedValue := borelVolumeValue.completion

def borel_space : Prop := (inferInstance : MeasurableSpace I) = borel I

def borel_probability : Prop := IsProbabilityMeasure borelVolumeValue

def lebesgue_probability : Prop := IsProbabilityMeasure lebesgueVolumeValue

def lebesgue_complete : Prop := lebesgueVolumeValue.IsComplete

def extends_borel : Prop :=
  (inferInstance : MeasurableSpace I) ≤ (inferInstance : MeasurableSpace CompletedValue) ∧
  ∀ A : Set I, lebesgueVolumeValue A = borelVolumeValue A ∧
    borelVolumeValue A = (volume : Measure ℝ) (Subtype.val '' A)

def completed_trace : Prop :=
  let μ : Measure ℝ := volume
  let c := eventuallyMeasurableSpace (inferInstance : MeasurableSpace ℝ) (ae μ)
  let t := @Subtype.instMeasurableSpace ℝ (fun x => x ∈ unitInterval) c
  ∃ h : (inferInstance : MeasurableSpace CompletedValue) = t,
    cast (congrArg (@Measure I) h) lebesgueVolumeValue =
      @Measure.comap I ℝ t c Subtype.val μ.completion

end Specs.JointAnalysis.AN03.UnitVolume
