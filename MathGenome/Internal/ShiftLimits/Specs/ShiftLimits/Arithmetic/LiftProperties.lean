import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.Lifting
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.Moments

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace ShiftLimits.LiftPropertiesSpec

open LiftingSpec

noncomputable section

def measurableRootKernelStatement : Prop :=
  ∀ r : ℕ+, Measurable (rootKernel r : Circle → Measure Circle)

def rootFiberStatement : Prop :=
  ∀ (r : ℕ+) (s : Circle), Function.Injective (fun j => s * rootOfUnity r j) ∧
    Set.range (fun j => s * rootOfUnity r j) = {w | w ^ (r : ℕ) = s ^ (r : ℕ)}

def rootKernelUniformStatement : Prop :=
  ∀ (r : ℕ+) (z s : Circle), s ^ (r : ℕ) = z →
    rootKernel r z =
      ((r : ℕ) : ℝ≥0∞)⁻¹ • ∑ j : Fin (r : ℕ), Measure.dirac (s * rootOfUnity r j)

def mapPowerLiftStatement : Prop :=
  ∀ (r : ℕ+) (ρ : ProbabilityMeasure Circle),
    (liftLaw r ρ).map (fun w => w ^ (r : ℕ)) = ρ

def liftMapPowerStatement : Prop :=
  ∀ (r : ℕ+) (μ : ProbabilityMeasure Circle),
    (liftLaw r (μ.map (fun w => w ^ (r : ℕ))) : Measure Circle) =
      ((r : ℕ) : ℝ≥0∞)⁻¹ • ∑ j : Fin (r : ℕ),
        (ProcessSpec.rotateLaw (rootOfUnity r j) μ : Measure Circle)

def rotateLiftStatement : Prop :=
  ∀ (r : ℕ+) (ρ : ProbabilityMeasure Circle) (ω : Circle), ω ^ (r : ℕ) = 1 →
    ProcessSpec.rotateLaw ω (liftLaw r ρ) = liftLaw r ρ

def fourierMomentLiftStatement : Prop :=
  ∀ (r : ℕ+) (ρ : ProbabilityMeasure Circle) (a : ℤ),
    MomentsSpec.fourierMoment (liftLaw r ρ) a =
      if (r : ℤ) ∣ a then MomentsSpec.fourierMoment ρ (a / (r : ℤ)) else 0

def continuousRootAverageStatement : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (r : ℕ+) (f : Circle → E), Continuous f →
    Continuous (fun z => ∫ w, f w ∂rootKernel r z)

def continuousLiftLawStatement : Prop :=
  ∀ r : ℕ+, Continuous (liftLaw r)

def squareLiftOppositeExponentsStatement : Prop :=
  ∀ (ρ : ProbabilityMeasure Circle) (Y : ProcessSpec.ProcessLaw Circle) (i j : ℤ), i ≠ j →
    (1 : ℤ) + (-1) = 0 ∧
    MomentsSpec.fourierMoment (liftLaw 2 ρ) 1 = 0 ∧
    MomentsSpec.fourierMoment (liftLaw 2 ρ) (-1) = 0 ∧
    (∫ p : ProcessSpec.Path Circle × ProcessSpec.Path Circle,
      ((p.1 i * p.2 i : Circle) : ℂ) ^ (1 : ℤ) *
        ((p.1 j * p.2 j : Circle) : ℂ) ^ (-1 : ℤ)
      ∂(Y : Measure (ProcessSpec.Path Circle)).prod
        (ProcessSpec.iid (liftLaw 2 ρ) : Measure (ProcessSpec.Path Circle))) = 0

end

end ShiftLimits.LiftPropertiesSpec
