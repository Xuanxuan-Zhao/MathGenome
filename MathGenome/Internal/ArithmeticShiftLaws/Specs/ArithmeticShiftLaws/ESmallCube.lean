import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.EData
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.SmallPrimeCube

open Filter
open scoped Topology

namespace ArithmeticShiftLaws.ESmallCubeSpec

open ComplexShiftLimits.Companion.SmallPrimeCubeSpec (dyadicAverage)
open EDataSpec (CompletePhase roughCutoff)

noncomputable section

/-- Mean of the length-`m` word norms on `(X, 2X]`, centred by the mean of
the phase on that same interval. The word norm uses all integer cubes. -/
def centredDyadicWordMean (s m : ℕ) (X : ℝ) (w : CompletePhase) : ℝ :=
  let β := dyadicAverage X w.toArithmeticSequence
  dyadicAverage X (fun u =>
    ACubeDataSpec.aValue s m (fun n => w.toArithmeticSequence n - β) (u : ℤ))

/-- The centred small-prime estimate along arbitrary diverging cutoffs.
The word length is fixed when taking the upper limit. -/
def centredBoundStatement : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∃ C : ℝ, 0 < C ∧
    ∀ (X : ℕ → ℝ) (w : ℕ → CompletePhase), Tendsto X atTop atTop →
      (∀ k p : ℕ, p.Prime → roughCutoff (X k) < (p : ℝ) → w k p = 1) →
      (∀ p : ℕ, p.Prime → Tendsto (fun k => w k p) atTop (𝓝 (1 : Circle))) →
      ∀ m : ℕ, 1 ≤ m →
        limsup (fun k => centredDyadicWordMean s m (X k) (w k)) atTop ≤
          C * (m : ℝ) ^ (-(2 ^ s : ℝ)⁻¹)

/-- The centred small-prime estimate with the phase indexed by the real cutoff. -/
def centredBoundAtTopStatement : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∃ C : ℝ, 0 < C ∧
    ∀ w : ℝ → CompletePhase,
      (∀ (X : ℝ) (p : ℕ), p.Prime → roughCutoff X < (p : ℝ) → w X p = 1) →
      (∀ p : ℕ, p.Prime → Tendsto (fun X => w X p) atTop (𝓝 (1 : Circle))) →
      ∀ m : ℕ, 1 ≤ m →
        limsup (fun X => centredDyadicWordMean s m X (w X)) atTop ≤
          C * (m : ℝ) ^ (-(2 ^ s : ℝ)⁻¹)

end

end ArithmeticShiftLaws.ESmallCubeSpec
