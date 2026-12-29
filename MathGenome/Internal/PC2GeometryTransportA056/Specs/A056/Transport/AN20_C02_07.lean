import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTDual

open MeasureTheory
open scoped BoundedContinuousFunction
noncomputable section
namespace A056.OT.GeometricExample

def origin : ProbabilityMeasure ℝ := ⟨Measure.dirac 0, inferInstance⟩

def weight (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 1)

def law : Measure ℝ :=
  Measure.sum fun n : ℕ => ENNReal.ofReal (weight n) • Measure.dirac ((n : ℝ) + 1)

def cost (z : ℝ × ℝ) : EReal := ((|z.1 - z.2| ^ 2 / 2 : ℝ) : EReal)

def term (n : ℕ) : ℝ := weight n * (((n : ℝ) + 1) ^ 2 / 2)

def productPlan (ν : ProbabilityMeasure ℝ) : ProbabilityMeasure (ℝ × ℝ) :=
  ⟨(origin : Measure ℝ).prod (ν : Measure ℝ), inferInstance⟩

def assertion : Prop :=
  ∃ ν : ProbabilityMeasure ℝ, (ν : Measure ℝ) = law ∧
    couplings origin ν = {productPlan ν} ∧
    Summable term ∧
    planCost cost (productPlan ν) = ((∑' n, term n : ℝ) : EReal) ∧
    kantorovich cost origin ν = planCost cost (productPlan ν) ∧
    kantorovich cost origin ν = dualValue cost origin ν ∧
    ∀ f g : ℝ →ᵇ ℝ, DualFeasible cost f g →
      (dualObjective origin ν f g : EReal) ≠ dualValue cost origin ν

end A056.OT.GeometricExample
