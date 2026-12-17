import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.NoiseData
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace ComplexShiftLimits.JumpLawSpec

noncomputable section

open NoiseDataSpec (Angle JumpMeasure jumpExponent IsJumpLaw)

def jumpExponentEntire : Prop :=
  ∀ B : JumpMeasure, Differentiable ℂ (jumpExponent B)

def jumpLawExistsUnique : Prop :=
  ∀ B : JumpMeasure, ∃! J : ProbabilityMeasure Circle, IsJumpLaw B J

def angleDirac (u : Angle) : JumpMeasure :=
  ⟨Measure.dirac u, inferInstance⟩

def centredPoissonLaw : Prop :=
  ∀ (n : ℕ) (u : Fin n → Angle) (m : Fin n → ℝ≥0),
    (∀ i, (u i : ℝ) ≠ 0) →
    let r (i : Fin n) : ℝ≥0 := m i / ⟨(u i : ℝ) ^ 2, sq_nonneg _⟩
    let B : JumpMeasure :=
      ∑ i, m i • angleDirac (u i)
    let counts : ProbabilityMeasure (Fin n → ℕ) :=
      ⟨Measure.pi (fun i => poissonMeasure (r i)), inferInstance⟩
    IsJumpLaw B (counts.map fun c =>
      Circle.exp (∑ i, (u i : ℝ) * ((c i : ℝ) - (r i : ℝ))))

def wrappedGaussianJumpLaw : Prop :=
  ∀ m : ℝ≥0,
    let zeroAngle : Angle := ⟨0, by constructor <;> linarith [Real.pi_pos]⟩
    let B : JumpMeasure := m • angleDirac zeroAngle
    IsJumpLaw B
      (ProbabilityMeasure.map (⟨gaussianReal 0 m, inferInstance⟩ : ProbabilityMeasure ℝ)
        Circle.exp)

def jumpLawContinuous : Prop :=
  ∀ J : JumpMeasure → ProbabilityMeasure Circle, (∀ B, IsJumpLaw B (J B)) → Continuous J

def jumpLawConvolution : Prop :=
  ∀ (B C : JumpMeasure) (J K : ProbabilityMeasure Circle),
    IsJumpLaw B J → IsJumpLaw C K →
    IsJumpLaw (B + C) (ProbabilityMeasure.map
      (⟨(J : Measure Circle).prod (K : Measure Circle), inferInstance⟩ :
        ProbabilityMeasure (Circle × Circle)) (fun z => z.1 * z.2))

end
end ComplexShiftLimits.JumpLawSpec
