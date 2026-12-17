import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.AnalyticData

open Filter
open scoped Topology BigOperators

namespace ComplexShiftLimits.Companion.SmallPrimeCubeSpec

noncomputable section

/-- The uniform mean on the integer points in the real interval `(X, 2X]`. -/
def dyadicAverage {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (X : ℝ) (f : ℕ → E) : E :=
  let S := Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊
  ((S.card : ℝ)⁻¹) • ∑ n ∈ S, f n

/-- The centred small-prime cube estimate, companion equation (smallcent).
The constant depends only on the cube order, and the upper limit is taken
with the window length held fixed. -/
def centredBoundStatement : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∃ C : ℝ, 0 < C ∧
    ∀ (X : ℕ → ℝ) (w : ℕ → ShiftSpec.Phase), Tendsto X atTop atTop →
      (∀ k p : ℕ, p.Prime → AnalyticDataSpec.roughCutoff (X k) < (p : ℝ) → w k p = 1) →
      ShiftLimits.Phase.PrimeConvergence w →
      ∀ m : ℕ, 1 ≤ m →
        limsup (fun k ↦
          let β := dyadicAverage (X k) (w k).toArithmeticSequence
          dyadicAverage (X k)
            (CubeWindowsSpec.aValue s m (fun n ↦ (w k).toArithmeticSequence n - β))) atTop ≤
          C * (m : ℝ) ^ (-(2 ^ s : ℝ)⁻¹)

/-- Equation (smallcent) for an array indexed by the real cutoff itself. -/
def centredBoundAtTopStatement : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∃ C : ℝ, 0 < C ∧
    ∀ (w : ℝ → ShiftSpec.Phase),
      (∀ X : ℝ, ∀ p : ℕ, p.Prime → AnalyticDataSpec.roughCutoff X < (p : ℝ) → w X p = 1) →
      (∀ p : ℕ, p.Prime → Tendsto (fun X ↦ w X p) atTop (𝓝 (1 : Circle))) →
      ∀ m : ℕ, 1 ≤ m →
        limsup (fun X ↦
          let β := dyadicAverage X (w X).toArithmeticSequence
          dyadicAverage X
            (CubeWindowsSpec.aValue s m (fun n ↦ (w X).toArithmeticSequence n - β))) atTop ≤
          C * (m : ℝ) ^ (-(2 ^ s : ℝ)⁻¹)

end

end ComplexShiftLimits.Companion.SmallPrimeCubeSpec
