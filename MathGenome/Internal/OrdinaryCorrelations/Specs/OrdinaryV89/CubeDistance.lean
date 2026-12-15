import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubeFactors

open scoped BigOperators
open LocalUniformity (ModelPair primesUpTo archimedeanTwist modelCutoff roughDistanceSq
  finiteAverage)
open LocalUniformity.CubeDataSpec (CubeTuple)
open LocalUniformity.PadicSpec (cutoffPrimes)

namespace OrdinaryV89.CubeDistanceSpec

noncomputable section

def localProductMeanType := ℕ → ArithmeticSequence → ℝ → ModelPair → (ℕ → ℂ) → ℕ → ℝ

/-- The uniform cube mean of the product of the absolute prime-local factors. -/
def localProductMean : localProductMeanType := fun j f R a z N =>
  finiteAverage (CubeFactorsSpec.positiveCubes j N) fun c =>
    ∏ p : cutoffPrimes R,
      ‖@CubeFactorsSpec.localCubeIntegral j p.val.val ⟨p.val.property⟩
        (@CubeFactorsSpec.localFactor _ a.xi.character f a.tau p.val.val
          ⟨p.val.property⟩ (z p.val.val)) c‖

def smallPrimeDistanceSqType := ArithmeticSequence → ℝ → ModelPair → ℝ

/-- The squared distance contribution of primes through the cutoff outside the conductor. -/
def smallPrimeDistanceSq : smallPrimeDistanceSqType := fun f R a =>
  ∑ p ∈ (primesUpTo R).filter (fun p => ¬ p ∣ (a.xi.level : ℕ)),
    (1 - (f p * star (characterSequence a.xi.character p) *
      archimedeanTwist (-a.tau) p).re) / (p : ℝ)

def smallPrimeDistanceBoundStatement : Prop :=
  ∀ (j : ℕ), 0 < j → ∀ δ : ℝ, 0 < δ →
    ∃ D : ℝ, 0 < D ∧ ∃ N₀ : ℕ, 0 < N₀ ∧
      ∀ (N : ℕ) (f : ArithmeticSequence) (R : ℝ) (a : ModelPair) (z : ℕ → ℂ),
        N₀ ≤ N → OneBounded f → Multiplicative f →
        δ ≤ localProductMean j f R a z N → smallPrimeDistanceSq f R a ≤ D

/-- The real factor has modulus at most one, so it preserves the inference from a positive mean. -/
def weightedSmallPrimeDistanceBoundStatement : Prop :=
  ∀ (j : ℕ), 0 < j → ∀ δ : ℝ, 0 < δ →
    ∃ D : ℝ, 0 < D ∧ ∃ N₀ : ℕ, 0 < N₀ ∧
      ∀ (N : ℕ) (f : ArithmeticSequence) (X : ℝ) (a : ModelPair) (z : ℕ → ℂ),
        N₀ ≤ N → 0 < X → OneBounded f → Multiplicative f →
        δ ≤ CubeFactorsSpec.factorProductMean (j := j) f X a z N →
        smallPrimeDistanceSq f (modelCutoff X) a ≤ D

/-- Add the bounded conductor contribution and the contribution of primes above the cutoff. -/
def fullDistanceBoundStatement : Prop :=
  ∀ (f : ArithmeticSequence) (X R : ℝ) (a : ModelPair) (Q : ℕ) (D K : ℝ),
    R ≤ X → a.xi.character.conductor ≤ Q →
    smallPrimeDistanceSq f R a ≤ D → roughDistanceSq X R f a.xi.character a.tau ≤ K →
    pretentiousDistanceSq f (characterTwist a.xi.character a.tau) X ≤ D + (Q + 1) + K

end
end OrdinaryV89.CubeDistanceSpec
