import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Entropy.ArcContinuity
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.FiniteFourier
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Filter MeasureTheory Set
open scoped Topology

namespace ShiftLimits.ArcInjectionSpec

open ArcSpec ProcessSpec

noncomputable section

/-- Probability that the word hits every prescribed translated arc. -/
def arcWordHitProbability {m : ℕ} (α : ℝ) (μ : ProbabilityMeasure (Fin m → Circle))
    (u : Fin m → Circle) : ℝ :=
  (μ : Measure (Fin m → Circle)).real {x | ∀ i, x i ∈ translatedArc α (u i)}

/-- The multiplier for a signed moment when averaging over starts. -/
def arcFourierFactor (α : ℝ) (k : ℤ) : ℂ :=
  ∫ t in (0 : ℝ)..α, (↑(circleExp (-(k : ℝ) * t)) : ℂ)

/-- The Fourier multiplier formula for the joint all-hit probabilities. -/
def arcWordHitFourierStatement : Prop :=
  ∀ α : ℝ, IsArcLength α → ∀ {m : ℕ}
    (μ : ProbabilityMeasure (Fin m → Circle)) (a : Fin m → ℤ),
    (∫ u, (arcWordHitProbability α μ u : ℂ) * FiniteFourierSpec.monomial a u
      ∂arcWordHaar m) =
    FiniteFourierSpec.moment μ a * ∏ i, arcFourierFactor α (a i)

def arcFourierFactorNormStatement : Prop :=
  ∀ α : ℝ, IsArcLength α → ∀ k : ℤ,
    ‖arcFourierFactor α k‖ =
      if k = 0 then α else |Real.sin (Real.pi * (k : ℝ) * α)| / (Real.pi * |(k : ℝ)|)

def arcWordHitInjectiveStatement : Prop :=
  ∀ α : ℝ, IsArcLength α → ∀ {m : ℕ} {μ ν : ProbabilityMeasure (Fin m → Circle)},
    arcWordHitProbability α μ =ᵐ[arcWordHaar m] arcWordHitProbability α ν → μ = ν

def arcProbabilityInjectiveStatement : Prop :=
  ∀ α : ℝ, IsArcLength α → ∀ {μ ν : ProbabilityMeasure Circle},
    arcProbability α μ =ᵐ[(circleHaar : Measure Circle)] arcProbability α ν → μ = ν

def arcDistanceMetricStatement : Prop :=
  ∀ α : ℝ, IsArcLength α →
    (∀ μ ν, 0 ≤ arcDistance α μ ν) ∧
    (∀ μ ν, arcDistance α μ ν = 0 ↔ μ = ν) ∧
    (∀ μ ν, arcDistance α μ ν = arcDistance α ν μ) ∧
    (∀ μ ν ρ, arcDistance α μ ρ ≤ arcDistance α μ ν + arcDistance α ν ρ)

def arcDistanceWeakConvergenceStatement : Prop :=
  ∀ α : ℝ, IsArcLength α → ∀ {ι : Type*} (l : Filter ι)
    (μs : ι → ProbabilityMeasure Circle) (μ : ProbabilityMeasure Circle),
    WeakConverges l μs μ ↔ Tendsto (fun i => arcDistance α (μs i) μ) l (𝓝 0)

def arcDistanceRotateStatement : Prop :=
  ∀ α : ℝ, IsArcLength α → ∀ (v : Circle) (μ ν : ProbabilityMeasure Circle),
    arcDistance α (rotateLaw v μ) (rotateLaw v ν) = arcDistance α μ ν

abbrev arcWordHitProbabilityType := type_of% @arcWordHitProbability
abbrev arcFourierFactorType := type_of% @arcFourierFactor

end

end ShiftLimits.ArcInjectionSpec
