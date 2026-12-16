import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Entropy.Arc
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Function.LpSpace.Basic

open MeasureTheory Set Filter
open scoped Topology

namespace ShiftLimits.ArcContinuitySpec

open ArcSpec ProcessSpec EntropySpec

/-- A hit is a jointly measurable relation on starts and circle points. -/
def measurableArcHit : Prop :=
  ∀ α : ℝ, IsArcLength α →
    MeasurableSet {p : Circle × Circle | p.2 ∈ translatedArc α p.1}

def measurableArcWordBits : Prop :=
  ∀ (α : ℝ), IsArcLength α → ∀ m : ℕ,
    Measurable (fun p : (Fin m → Circle) × (Fin m → Circle) => arcWordBits α p.1 p.2)

def measurableArcProbability : Prop :=
  ∀ α : ℝ, IsArcLength α →
    Measurable (fun p : Circle × ProbabilityMeasure Circle => arcProbability α p.2 p.1)

def measurableArcWordProbability : Prop :=
  ∀ α : ℝ, IsArcLength α → ∀ (m : ℕ) (b : Fin m → Bool),
    Measurable (fun p : (Fin m → Circle) × ProbabilityMeasure (Fin m → Circle) =>
      (p.2 : Measure (Fin m → Circle)).real (arcWordBits α p.1 ⁻¹' {b}))

def measurableArcEntropyIntegrand : Prop :=
  ∀ α : ℝ, IsArcLength α →
    Measurable (fun p : Circle × ProbabilityMeasure Circle =>
      binaryEntropy (arcProbability α p.2 p.1))

def measurableArcWordEntropyIntegrand : Prop :=
  ∀ α : ℝ, IsArcLength α → ∀ m : ℕ,
    Measurable (fun p : (Fin m → Circle) × ProbabilityMeasure (Fin m → Circle) =>
      letterEntropyBits (p.2 : Measure (Fin m → Circle)) (arcWordBits α p.1))

def aeArcFrontierNull : Prop :=
  ∀ α : ℝ, IsArcLength α → ∀ μ : ProbabilityMeasure Circle,
    ∀ᵐ u ∂(circleHaar : Measure Circle), (μ : Measure Circle) (frontier (translatedArc α u)) = 0

/-- One common conull set of starts works for every law and every bit pattern. -/
def aeArcWordFrontierNull : Prop :=
  ∀ α : ℝ, IsArcLength α → ∀ (m : ℕ) {ι : Type} [Countable ι]
    (μ : ι → ProbabilityMeasure (Fin m → Circle)),
    ∀ᵐ u ∂arcWordHaar m, ∀ (i : ι) (b : Fin m → Bool),
      (μ i : Measure (Fin m → Circle)) (frontier (arcWordBits α u ⁻¹' {b})) = 0

def continuousArcWordEntropy : Prop :=
  ∀ α : ℝ, IsArcLength α → ∀ m : ℕ, Continuous (arcWordEntropy (m := m) α)

def arcProbabilityMemLp : Prop :=
  ∀ α : ℝ, IsArcLength α → ∀ μ : ProbabilityMeasure Circle,
    MemLp (arcProbability α μ) 2 (circleHaar : Measure Circle)

/-- The arc distance is the Haar L² norm of the difference of the hit functions. -/
def continuousArcProbabilityL2 : Prop :=
  ∀ α : ℝ, IsArcLength α → ∀ μ : ProbabilityMeasure Circle,
    Tendsto (fun ν => arcDistance α ν μ) (𝓝 μ) (𝓝 0)

def arcWordEntropyOne : Prop :=
  ∀ α : ℝ, IsArcLength α → ∀ μ : ProbabilityMeasure (Fin 1 → Circle),
    arcWordEntropy α μ = arcEntropy α (μ.map (fun w => w 0))

def continuousArcEntropy : Prop :=
  ∀ α : ℝ, IsArcLength α → Continuous (arcEntropy α)

def arcEntropyRotate : Prop :=
  ∀ α : ℝ, IsArcLength α → ∀ (v : Circle) (μ : ProbabilityMeasure Circle),
    arcEntropy α (rotateLaw v μ) = arcEntropy α μ

def integralArcProbability : Prop :=
  ∀ α : ℝ, IsArcLength α → ∀ μ : ProbabilityMeasure Circle,
    (∫ u, arcProbability α μ u ∂(circleHaar : Measure Circle)) = α

end ShiftLimits.ArcContinuitySpec
