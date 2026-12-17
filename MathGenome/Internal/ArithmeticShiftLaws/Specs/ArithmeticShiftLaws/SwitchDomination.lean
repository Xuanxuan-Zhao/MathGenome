import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.SwitchLaw

open scoped ENNReal BigOperators

namespace ArithmeticShiftLaws.SwitchDominationSpec

open CoreSpec SwitchLawSpec BinExperimentSpec

noncomputable section
open Classical

/-- Positive cofactors avoiding the selected primes and having a large prime divisor. -/
def eligibleCofactors (P : Finset ℕ) (threshold cutoff : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊cutoff⌋₊).filter fun r => Avoids r P ∧ HasLargePrime threshold r

abbrev eligibleCofactorsType := type_of% @eligibleCofactors

def cofactorCountStatement : Prop :=
  ∀ (β : ℝ) (k : ℕ), 0 < β → β < 1 / 4 →
    ∃ C : ℝ, 0 < C ∧ ∀ (N m : ℕ), 3 ≤ N → 0 < m →
      ∀ P : Finset ℕ, IsPrimeSet P → (∀ p ∈ P, (p : ℝ) ≤ (N : ℝ) ^ β) →
      ((eligibleCofactors P ((N : ℝ) ^ β) (Real.exp (2 * k) * N / m)).card : ℝ) ≤
        C * ((N : ℝ) / m) * ∏ p ∈ P, (1 - 1 / (p : ℝ))

abbrev PairSample (k : ℕ) := (Fin k → ℤ) × (Fin k → ℕ) × (Fin k → ℕ)

/-- Domination on every event after marginalizing the common cofactor. -/
def switchDominationStatement : Prop :=
  ∀ (ε β : ℝ) (k : ℕ), 0 < ε → ε < 1 / 4 → 0 < β → β < 1 / 4 → 0 < k →
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (α : ℝ) (P : Finset ℕ) (Q : Fin k → Finset ℕ)
      (w : ℝ → ℝ), 3 ≤ N → 0 < α → α < β →
      (∀ p ∈ P, (p : ℝ) ≤ (N : ℝ) ^ α) → IsPrimeSplit P Q → IsBinWindow w →
      (((Finset.Icc 1 N).filter fun n => ¬ HasLargePrime ((N : ℝ) ^ β) n).card : ℝ)
        ≤ ε * N / 2 →
      ∀ E : Set (PairSample k),
        let T := ∑' x, switchMass N β P Q w x
        (∑' y : PairSample k, if y ∈ E then
          ∑' r : ℕ, switchDoubleMass N β P Q w (r, y.1, y.2.1) y.2.2 / T else 0) ≤
          ENNReal.ofReal C *
            ∑' y : PairSample k, if y ∈ E then
              ∏ i, binJoint (Q i) w (y.2.1 i) (y.1 i) (y.2.2 i) else 0

end
end ArithmeticShiftLaws.SwitchDominationSpec
