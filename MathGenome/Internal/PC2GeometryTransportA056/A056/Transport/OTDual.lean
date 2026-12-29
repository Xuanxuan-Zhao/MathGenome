import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTDual
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C01_01

open MeasureTheory
noncomputable section
namespace A056.OT

variable {X Y : Type*}

abbrev dualFeasible := @DualFeasible X Y

variable [MeasurableSpace X] [MeasurableSpace Y]

abbrev dualPayoff := @dualObjective X Y _ _

/-- Integrate the pointwise constraint against any coupling. -/
theorem dualObjective_le_planCost {c : X × Y → EReal}
    {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
    {π : ProbabilityMeasure (X × Y)} {f : X → ℝ} {g : Y → ℝ}
    (hp : π ∈ couplings μ ν) (hf : Integrable f (μ : Measure X))
    (hg : Integrable g (ν : Measure Y)) (h : DualFeasible c f g) :
    (dualObjective μ ν f g : EReal) ≤ planCost c π := by
  obtain ⟨hi, he⟩ := integral_marginal_sum hp hf hg
  unfold dualObjective planCost
  rw [← he, ← integral_real hi]
  exact integral_mono_ae (Filter.Eventually.of_forall fun z => h z.1 z.2)

variable [TopologicalSpace X] [TopologicalSpace Y]

abbrev kantorovichDual := @dualValue X Y _ _ _ _

theorem weakDuality : Spec.weakDuality := by
  intro X Y _ _ _ _ _ _ c μ ν
  unfold dualValue kantorovich
  refine iSup_le fun f => iSup_le fun g => iSup_le fun h =>
    le_iInf fun π => le_iInf fun hp => ?_
  exact dualObjective_le_planCost hp (f.integrable _) (g.integrable _) h

end A056.OT
