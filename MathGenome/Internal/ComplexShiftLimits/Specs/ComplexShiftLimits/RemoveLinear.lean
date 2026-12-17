import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Noise
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace ComplexShiftLimits.RemoveLinearSpec

noncomputable section

/-- The size intensity on the interval of positive partition parts. -/
def partIntensity : Measure ℝ :=
  (volume.restrict (Ioc 0 1)).withDensity (fun x => ENNReal.ofReal x⁻¹)

/-- Uniform removal of linear phases, and step approximations on the same partition. -/
def removeLinearPhaseStatement : Prop :=
  ∀ (K : ℕ → NoiseSpec.PartSize → Circle) (ρ : ProbabilityMeasure Circle),
    (∀ j, NoiseSpec.IsIntervalStepMark (K j)) →
    Tendsto (fun j => NoiseSpec.stepNoiseLaw (K j)) atTop (𝓝 ρ) →
    NoiseSpec.stabilizer ρ = {1} →
    ∃ (J : ℕ) (C : ℝ≥0∞) (a : ℕ → ℝ) (L : ℕ → NoiseSpec.PartSize → Circle),
      C < ∞ ∧ ∀ j ≥ J, NoiseSpec.IsIntervalStepMark (L j) ∧
        (∫⁻ x, ENNReal.ofReal
          (dist (NoiseSpec.extendMark (K j) x) (Circle.exp (a j * x)) ^ 2)
          ∂partIntensity) ≤ C ∧
        (∫⁻ x, ENNReal.ofReal
          (dist (NoiseSpec.extendMark (L j) x)
            (NoiseSpec.extendMark (K j) x * Circle.exp (-(a j * x))))
          ∂partIntensity) ≤ ((j + 1 : ℕ) : ℝ≥0∞)⁻¹ ∧
        (∫⁻ t, ENNReal.ofReal
          (dist (NoiseSpec.stepProduct (L j) t)
            (NoiseSpec.stepProduct (K j) t * Circle.exp (-a j)))
          ∂(NoiseSpec.poissonDirichletOne :
            Measure ShiftLimits.ListsSpec.LengthSequence)) ≤ ((j + 1 : ℕ) : ℝ≥0∞)⁻¹ ∧
        (∫⁻ x, ENNReal.ofReal (dist (NoiseSpec.extendMark (L j) x) 1 ^ 2)
          ∂partIntensity) ≤ C ∧
        (∫⁻ x, ENNReal.ofReal
          (Complex.arg ((NoiseSpec.extendMark (L j) x : Circle) : ℂ) ^ 2)
          ∂partIntensity) ≤ C

end

end ComplexShiftLimits.RemoveLinearSpec
