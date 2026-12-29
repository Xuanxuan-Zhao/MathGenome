import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C01_02

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace A056.OT.SplitAtom

def source : ProbabilityMeasure ℝ := ⟨Measure.dirac 0, inferInstance⟩

def target : ProbabilityMeasure ℝ :=
  ⟨(1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) +
   (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ), by
    constructor
    simp [Measure.add_apply, Measure.smul_apply]
    simpa using ENNReal.add_halves 1⟩

def cost (z : ℝ × ℝ) : EReal := ((|z.1 - z.2| ^ 2 / 2 : ℝ) : EReal)

def productPlan : ProbabilityMeasure (ℝ × ℝ) :=
  ⟨(source : Measure ℝ).prod (target : Measure ℝ), inferInstance⟩

end A056.OT.SplitAtom

namespace A056.OT.Spec
open SplitAtom

def splitting_example : Prop :=
  IsCost cost ∧ couplings source target = {productPlan} ∧
  kantorovich cost source target = ((1 / 2 : ℝ) : EReal) ∧
  (¬ ∃ T, IsTransportMap source target T) ∧ monge cost source target = ⊤

end A056.OT.Spec
