import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.NullMeasurable

open Set MeasureTheory

universe u

namespace Specs.JointAnalysis.AN03.C01_07

def completion_restrict : Prop :=
  ∀ {X : Type u} [m : MeasurableSpace X] (μ : Measure X) (E : Set X),
    MeasurableSet E →
    let ν := μ.comap (Subtype.val : E → X)
    let c := eventuallyMeasurableSpace m (ae μ)
    let t := @Subtype.instMeasurableSpace X (fun x => x ∈ E) c
    ∃ h : eventuallyMeasurableSpace (@Subtype.instMeasurableSpace X (fun x => x ∈ E) m) (ae ν) = t,
      cast (congrArg (@Measure E) h) ν.completion =
        @Measure.comap E X t c Subtype.val μ.completion

end Specs.JointAnalysis.AN03.C01_07
