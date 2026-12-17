import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BinExperiment
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PrimeEstimates

open scoped ENNReal BigOperators

namespace ArithmeticShiftLaws.SwitchLawSpec

open CoreSpec BinExperimentSpec

noncomputable section
open Classical

/-- A prime divisor strictly above the real threshold. -/
def HasLargePrime (x : ℝ) (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ x < (p : ℝ)

def fewSmoothStatement : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
    ∃ α β : ℝ, 0 < α ∧ α < β ∧ β < 1 / 4 ∧
      ∃ N₀ : ℕ, ∀ N ≥ N₀,
        (((Finset.Icc 1 N).filter fun n => ¬ HasLargePrime ((N : ℝ) ^ β) n).card : ℝ)
          ≤ ε * N / 2

/-- The colours partition P. Empty colours are allowed. -/
def IsPrimeSplit {k : ℕ} (P : Finset ℕ) (Q : Fin k → Finset ℕ) : Prop :=
  IsPrimeSet P ∧ (∀ p, p ∈ P ↔ ∃ i, p ∈ Q i) ∧
    Pairwise (fun i j => Disjoint (Q i) (Q j))

abbrev SwitchSample (k : ℕ) := ℕ × (Fin k → ℤ) × (Fin k → ℕ)

def switchInteger {k : ℕ} (x : SwitchSample k) : ℕ :=
  x.1 * ∏ i, x.2.2 i

def switchMass {k : ℕ} (N : ℕ) (β : ℝ) (P : Finset ℕ) (Q : Fin k → Finset ℕ)
    (w : ℝ → ℝ) (x : SwitchSample k) : ℝ≥0∞ :=
  let (r, b, m) := x
  if 0 < r ∧ Avoids r P ∧ HasLargePrime ((N : ℝ) ^ β) r ∧
      (r : ℝ) * Real.exp (∑ i, (b i : ℝ)) ≤ Real.exp k * N ∧
      (∀ i, 0 < m i ∧ SupportedOnPrimes (m i) (Q i)) then
    ∏ i, (ENNReal.ofReal (Real.exp (b i)) / (m i : ℝ≥0∞)) * binWeight w (m i) (b i)
  else 0

def switchBinMass {k : ℕ} (N : ℕ) (β : ℝ) (P : Finset ℕ) (Q : Fin k → Finset ℕ)
    (w : ℝ → ℝ) (r : ℕ) (b : Fin k → ℤ) : ℝ≥0∞ :=
  ∑' m, switchMass N β P Q w (r, b, m)

def switchDoubleMass {k : ℕ} (N : ℕ) (β : ℝ) (P : Finset ℕ) (Q : Fin k → Finset ℕ)
    (w : ℝ → ℝ) (x : SwitchSample k) (m' : Fin k → ℕ) : ℝ≥0∞ :=
  switchMass N β P Q w x * ∏ i, binConditional (Q i) w (x.2.1 i) (m' i)

def switchMass_upperStatement : Prop :=
  ∀ {k : ℕ} (N : ℕ) (β : ℝ) (P : Finset ℕ) (Q : Fin k → Finset ℕ)
    (w : ℝ → ℝ), IsPrimeSplit P Q → IsBinWindow w →
    (∑' x, switchMass N β P Q w x) ≤ ENNReal.ofReal (Real.exp (3 * k) * N)

def switchMass_lowerStatement : Prop :=
  ∀ {k : ℕ} (N : ℕ) (α β ε : ℝ) (P : Finset ℕ) (Q : Fin k → Finset ℕ)
    (w : ℝ → ℝ), 0 < ε → α < β →
    (∀ p ∈ P, (p : ℝ) ≤ (N : ℝ) ^ α) → IsPrimeSplit P Q → IsBinWindow w →
    (((Finset.Icc 1 N).filter fun n => ¬ HasLargePrime ((N : ℝ) ^ β) n).card : ℝ)
      ≤ ε * N / 2 →
    ∀ E : Finset ℕ, E ⊆ Finset.Icc 1 N → ε * N ≤ (E.card : ℝ) →
      ENNReal.ofReal (Real.exp (-(k : ℝ)) * (ε * N / 2)) ≤
        ∑' x, if switchInteger x ∈ E then switchMass N β P Q w x else 0

/-- Given the common data, both sample vectors have independent coordinates,
and the two vectors are conditionally independent. -/
def switchConditionalsStatement : Prop :=
  ∀ {k : ℕ} (N : ℕ) (β : ℝ) (P : Finset ℕ) (Q : Fin k → Finset ℕ)
    (w : ℝ → ℝ), IsPrimeSplit P Q → IsBinWindow w →
    ∀ r b m m',
      switchMass N β P Q w (r, b, m) =
        switchBinMass N β P Q w r b * ∏ i, binConditional (Q i) w (b i) (m i) ∧
      switchDoubleMass N β P Q w (r, b, m) m' =
        switchBinMass N β P Q w r b *
          ((∏ i, binConditional (Q i) w (b i) (m i)) *
            ∏ i, binConditional (Q i) w (b i) (m' i))

/-- Normalize both masses by the same total. -/
def switchLawsStatement : Prop :=
  ∀ {k : ℕ} (N : ℕ) (β : ℝ) (P : Finset ℕ) (Q : Fin k → Finset ℕ)
    (w : ℝ → ℝ), IsPrimeSplit P Q → IsBinWindow w →
    let T := ∑' x, switchMass N β P Q w x
    0 < T →
    ∃ (law : PMF (SwitchSample k)) (doubled : PMF (SwitchSample k × (Fin k → ℕ))),
      (∀ x, law x = switchMass N β P Q w x / T) ∧
      (∀ x m', doubled (x, m') = switchDoubleMass N β P Q w x m' / T) ∧
      (∀ x, (∑' m', doubled (x, m')) = law x)

def switchEventStatement : Prop :=
  ∀ {k : ℕ} (N : ℕ) (α β ε : ℝ) (P : Finset ℕ) (Q : Fin k → Finset ℕ)
    (w : ℝ → ℝ), 0 < N → 0 < ε → α < β →
    (∀ p ∈ P, (p : ℝ) ≤ (N : ℝ) ^ α) → IsPrimeSplit P Q → IsBinWindow w →
    (((Finset.Icc 1 N).filter fun n => ¬ HasLargePrime ((N : ℝ) ^ β) n).card : ℝ)
      ≤ ε * N / 2 →
    ∀ E : Finset ℕ, E ⊆ Finset.Icc 1 N → ε * N ≤ (E.card : ℝ) →
      let T := ∑' x, switchMass N β P Q w x
      0 < T ∧ ENNReal.ofReal (Real.exp (-4 * (k : ℝ)) * ε / 2) ≤
        (∑' x, if switchInteger x ∈ E then switchMass N β P Q w x else 0) / T

abbrev HasLargePrimeType := type_of% @HasLargePrime
abbrev IsPrimeSplitType := type_of% @IsPrimeSplit
abbrev switchIntegerType := type_of% @switchInteger
abbrev switchMassType := type_of% @switchMass
abbrev switchBinMassType := type_of% @switchBinMass
abbrev switchDoubleMassType := type_of% @switchDoubleMass

end
end ArithmeticShiftLaws.SwitchLawSpec
