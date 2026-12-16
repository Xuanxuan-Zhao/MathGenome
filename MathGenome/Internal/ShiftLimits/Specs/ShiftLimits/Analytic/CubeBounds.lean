import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubeConductor
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubeDistance

namespace ShiftLimits.Analytic.CubeBoundsSpec

open LocalUniformity (ModelPair modelCutoff roughDistanceSq)
open OrdinaryV89 (ArithmeticSequence OneBounded Multiplicative characterTwist
  pretentiousDistanceSq)
open OrdinaryV89.CubeFactorsSpec (factorProductMean)
open OrdinaryV89.CubeDistanceSpec (smallPrimeDistanceSq)

/-- A positive uniform mean of the absolute local factors bounds both the
conductor and the squared distance at primes through the cutoff outside it.
A model pair consists of a primitive character of positive level and a real
frequency. The value at the p-adic origin is set to zero. -/
def localBoundsStatement : Prop :=
  ∀ (j : ℕ), 2 ≤ j → ∀ δ : ℝ, 0 < δ →
    ∃ (Q N₀ : ℕ) (D : ℝ), 1 ≤ Q ∧ 0 < N₀ ∧ 0 < D ∧
      ∀ (N : ℕ) (f : ArithmeticSequence) (R : ℝ) (a : ModelPair),
        N₀ ≤ N → OneBounded f → Multiplicative f →
        (a.xi.character.conductor : ℝ) ≤ R →
        δ ≤ OrdinaryV89.CubeConductorSpec.localProductMean (j := j)
          a.xi.character f a.tau R (fun _ => 0) N →
        a.xi.character.conductor ≤ Q ∧ smallPrimeDistanceSq f R a ≤ D

/-- The same two bounds hold with the absolute real factor in the mean
at the cutoff exp((log log X)^2). -/
def weightedLocalBoundsStatement : Prop :=
  ∀ (j : ℕ), 2 ≤ j → ∀ δ : ℝ, 0 < δ →
    ∃ (Q N₀ : ℕ) (D : ℝ), 1 ≤ Q ∧ 0 < N₀ ∧ 0 < D ∧
      ∀ (N : ℕ) (f : ArithmeticSequence) (X : ℝ) (a : ModelPair),
        N₀ ≤ N → OneBounded f → Multiplicative f → 0 < X →
        (a.xi.character.conductor : ℝ) ≤ modelCutoff X →
        δ ≤ factorProductMean (j := j) f X a (fun _ => 0) N →
        a.xi.character.conductor ≤ Q ∧ smallPrimeDistanceSq f (modelCutoff X) a ≤ D

/-- The weighted mean also bounds the frequency for the same pair.
The integer length may differ from the real length by at most one. -/
def heightBoundStatement : Prop :=
  ∀ (j : ℕ), 2 ≤ j → ∀ δ : ℝ, 0 < δ →
    ∃ K H₀ : ℝ, 0 < K ∧ 2 ≤ H₀ ∧
      ∀ (N : ℕ) (f : ArithmeticSequence) (X H : ℝ) (a : ModelPair),
        OneBounded f → Multiplicative f → H₀ ≤ H → H ≤ X → |(N : ℝ) - H| ≤ 1 →
        δ ≤ factorProductMean (j := j) f X a (fun _ => 0) N →
        |a.tau| ≤ K * (X / H) ^ j

/-- Add the contribution of the conductor primes and of the primes above the
cutoff to recover the full squared distance. -/
def fullDistanceBoundStatement : Prop :=
  ∀ (f : ArithmeticSequence) (X R : ℝ) (a : ModelPair) (Q : ℕ) (D K : ℝ),
    R ≤ X → a.xi.character.conductor ≤ Q →
    smallPrimeDistanceSq f R a ≤ D →
    roughDistanceSq X R f a.xi.character a.tau ≤ K →
    pretentiousDistanceSq f (characterTwist a.xi.character a.tau) X ≤ D + (Q + 1) + K

end ShiftLimits.Analytic.CubeBoundsSpec
