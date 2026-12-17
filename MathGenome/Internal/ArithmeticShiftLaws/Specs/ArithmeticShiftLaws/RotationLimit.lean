import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BackgroundFourier
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Model

open Filter MeasureTheory
open scoped Topology

namespace ArithmeticShiftLaws.RotationLimitSpec

noncomputable section

def row (N : ℕ+) (n : ℕ) : Circle :=
  Circle.exp ((N : ℕ) * Real.log (n : ℝ))

def path (u : ℝ) (w : Circle) : ShiftLawSpec.Path Circle :=
  fun h => w * Circle.exp ((h : ℝ) / u)

def parameters : ProbabilityMeasure (ℝ × Circle) :=
  ⟨ResidueSpecs.positionMeasureValue.prod BackgroundFourierSpec.uniformCircle, by
    let : IsProbabilityMeasure ResidueSpecs.positionMeasureValue :=
      ⟨by simp [ResidueSpecs.positionMeasureValue]⟩
    let : IsProbabilityMeasure BackgroundFourierSpec.uniformCircle := by
      unfold BackgroundFourierSpec.uniformCircle
      exact ⟨by rw [Measure.map_apply Circle.exp.continuous.measurable MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    infer_instance⟩

/-- Use the product of uniform position and normalized circle Haar measure. -/
def law : ShiftLawSpec.ProcessLaw Circle :=
  ProbabilityMeasure.map parameters (fun x => path x.1 x.2)

def completeStatement : Prop :=
  ∀ N : ℕ+, CoreSpec.IsCompletelyMultiplicative (row N)

def convergenceStatement : Prop :=
  ∀ (N : ℕ → ℕ+) (default : Circle),
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    ShiftLawSpec.IsOrdinaryShiftLimitAlong default (fun j => row (N j)) N law

def modelStatement : Prop := ModelSpec.isModelLaw.{0, 0} law

end

end ArithmeticShiftLaws.RotationLimitSpec
