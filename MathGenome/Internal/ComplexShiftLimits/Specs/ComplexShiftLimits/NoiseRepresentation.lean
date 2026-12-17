import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.NoiseData

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.NoiseRepresentationSpec

open NoiseSpec NoiseDataSpec

/-- Every subsequential one-site limit of the completely multiplicative phase rows
under the two prime conditions has the compensated partition and jump representation. -/
def primeNoiseRepresentationStatement : Prop :=
  ∀ (N : ℕ → ShiftSpec.Positive) (g : ℕ → ShiftSpec.Phase),
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    (∀ p : ℕ, p.Prime → Tendsto (fun j => g j p) atTop (𝓝 1)) →
    (∃ C : ℝ, ∀ j, ShiftSpec.delta (N j) (g j) 1 ≤ C) →
    ∀ (ρ : ProbabilityMeasure Circle) (φ : ℕ → ℕ), StrictMono φ →
      Tendsto (fun j => (ShiftSpec.uniformPrefix (N (φ j))).map (fun n => g (φ j) n))
        atTop (𝓝 ρ) →
      IsRepresentedNoise ρ

/-- All rotations of the independent jump and compensated partition product
belong to the weak closure of the interval step laws. -/
def noiseRepresentationMemCircleNoiseStatement : Prop :=
  ∀ ρ : ProbabilityMeasure Circle, IsRepresentedNoise ρ → ρ ∈ circleNoise

/-- Trivial rotational stabilizer suffices for a law in the weak closure to
have the compensated partition and jump representation. -/
def circleNoiseRepresentationStatement : Prop :=
  ∀ ρ : ProbabilityMeasure Circle, ρ ∈ circleNoise →
    stabilizer ρ = {1} → IsRepresentedNoise ρ

end ComplexShiftLimits.NoiseRepresentationSpec
