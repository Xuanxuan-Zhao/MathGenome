import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTPlanData

open MeasureTheory
open scoped BoundedContinuousFunction
noncomputable section
namespace A056.OT

variable {X Y : Type*}

def DualFeasible (c : X × Y → EReal) (f : X → ℝ) (g : Y → ℝ) : Prop :=
  ∀ x y, ((f x + g y : ℝ) : EReal) ≤ c (x, y)

variable [MeasurableSpace X] [MeasurableSpace Y]

/-- Used for marginally integrable potentials, in particular bounded continuous ones. -/
def dualObjective (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (f : X → ℝ) (g : Y → ℝ) : ℝ :=
  (∫ x, f x ∂(μ : Measure X)) + ∫ y, g y ∂(ν : Measure Y)

def dualValue [TopologicalSpace X] [TopologicalSpace Y] (c : X × Y → EReal)
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) : EReal :=
  ⨆ (f : X →ᵇ ℝ) (g : Y →ᵇ ℝ) (_ : DualFeasible c f g),
    (dualObjective μ ν f g : EReal)

namespace Spec

def dualFeasibleType := ∀ {X Y : Type*}, (X × Y → EReal) → (X → ℝ) → (Y → ℝ) → Prop

def dualObjectiveType := ∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y],
  ProbabilityMeasure X → ProbabilityMeasure Y → (X → ℝ) → (Y → ℝ) → ℝ

def dualValueType := ∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [TopologicalSpace X] [TopologicalSpace Y],
  (X × Y → EReal) → ProbabilityMeasure X → ProbabilityMeasure Y → EReal

/-- The bound on the total integral formulas holds in particular for the
lower semicontinuous, bounded below costs on Polish spaces of AN-20 §1.2. -/
def weakDuality : Prop :=
  ∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace X] [TopologicalSpace Y] [BorelSpace X] [BorelSpace Y]
    (c : X × Y → EReal) (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y),
    dualValue c μ ν ≤ kantorovich c μ ν

end Spec
end A056.OT
