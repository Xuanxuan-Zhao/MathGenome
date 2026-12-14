import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SieveWeights

namespace LocalUniformity.UpperSieveSpec

open SieveWeightSpec

/-- The proportion of the box on which no prime in the sieve range divides any affine value. -/
noncomputable def siftedProportion {m d : ℕ} (A : Rows m d) (t : Fin m → ℤ)
    (S q₀ R : ℕ) : ℝ := by
  classical
  exact boxAverage S d fun z =>
    if ∀ q ∈ sievePrimes q₀ R, ∀ i, ¬ (q : ℤ) ∣ affineValue A t z i
    then 1 else 0

/-- Lemma 15.2, with the cutoff and implied constant chosen before the affine translations. -/
def avoidingLinearCongruencesStatement : Prop :=
  ∀ (m d : ℕ) (A : Rows m d), RowHypotheses A →
    ∃ (q₀ : ℕ) (C : ℝ), 2 * m < q₀ ∧ 0 ≤ C ∧
      ∀ (t : Fin m → ℤ) (S : ℕ), 2 ≤ S →
        siftedProportion A t S q₀ ⌊(S : ℝ) ^ (1 / 12 : ℝ)⌋₊ ≤
          C / (Real.log (S : ℝ)) ^ m

end LocalUniformity.UpperSieveSpec
