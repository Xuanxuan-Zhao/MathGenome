import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Approximation
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.PowerSubgroup

open Filter
open scoped BigOperators Topology

namespace ComplexShiftLimits.ApproximationAlgebraSpec

open ShiftSpec ResidueSpec ApproximationSpec

/-- The frequencies add on the same cutoffs, with one primitive product character. -/
def FixedCharacterCombinations : Prop :=
  ∀ {ι : Type} [Fintype ι] (N : ℕ → Positive)
    (v : ι → Phase) (χ : ι → ModelCharacter) (t : ι → ℕ → ℝ) (m : ι → ℤ),
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    (∀ i, IsFixedCharacterApproximation (v i) N (χ i) (t i)) →
    ∃ ξ : ModelCharacter,
      IsFixedCharacterApproximation (∏ i, v i ^ m i) N ξ
        (fun j => ∑ i, (m i : ℝ) * t i j)

/-- A common polynomial exponent stays fixed under integer combinations.
The coefficient bound may depend on the chosen combination. -/
def FixedCharacterCombinationsAtHeight : Prop :=
  ∀ {ι : Type} [Fintype ι] (N : ℕ → Positive)
    (v : ι → Phase) (χ : ι → ModelCharacter) (t : ι → ℕ → ℝ) (m : ι → ℤ)
    (D C K : ℝ),
    (∀ᶠ j in atTop, ∀ i, delta (N j : ℕ) (v i) (characterStar (χ i) * twist (t i j)) ≤ C ∧
      |t i j| ≤ K * ((N j : ℕ) : ℝ) ^ D) →
    ∃ (ξ : ModelCharacter) (E : ℝ), ∀ᶠ j in atTop,
      delta (N j : ℕ) (∏ i, v i ^ m i)
        (characterStar ξ * twist (∑ i, (m i : ℝ) * t i j)) ≤ E ∧
      |∑ i, (m i : ℝ) * t i j| ≤ (∑ i, ((m i).natAbs : ℝ)) * K * ((N j : ℕ) : ℝ) ^ D

/-- The product has admissible error and the stated combined frequency. -/
def ExactCombinations : Prop :=
  ∀ {ι : Type} [Fintype ι] (v : ι → Phase) (χ : ι → ModelCharacter)
    (w : ι → Phase) (t : ι → ℝ) (m : ι → ℤ),
    (∀ i, IsExactPretence (v i) (χ i) (w i) (t i)) →
    ∃ (ξ : ModelCharacter) (u : Phase),
      IsExactPretence (∏ i, v i ^ m i) ξ u (∑ i, (m i : ℝ) * t i)

/-- Finitely many varying characters of bounded conductor can all be fixed
on the same subsequence, retaining their frequencies there. -/
def SimultaneousFixedCharacters : Prop :=
  ∀ {ι : Type} [Fintype ι] (N : ℕ → Positive) (v : ι → Phase)
    (χ : ι → ℕ → ModelCharacter) (t : ι → ℕ → ℝ) (C : ℝ),
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    (∀ᶠ j in atTop, ∀ i, ((χ i j).character.conductor : ℝ) ≤ C ∧
      delta (N j : ℕ) (v i) (characterStar (χ i j) * twist (t i j)) ≤ C ∧
      |t i j| ≤ ((N j : ℕ) : ℝ) ^ C) →
    ∃ (σ : ℕ → ℕ) (ξ : ι → ModelCharacter), StrictMono σ ∧
      (∀ i j, χ i (σ j) = ξ i) ∧
      ∀ i, IsFixedCharacterApproximation (v i) (N ∘ σ) (ξ i) (t i ∘ σ)

def ExactPowersSubgroup : Prop :=
  ∀ f : Phase, ∃ H : AddSubgroup ℤ, (H : Set ℤ) = exactPowers f

def FixedCharacterPowersSubgroup : Prop :=
  ∀ (f : Phase) (N : ℕ → Positive), Tendsto (fun j => (N j : ℕ)) atTop atTop →
    ∃ H : AddSubgroup ℤ, ∀ a : ℤ,
      a ∈ H ↔ HasFixedCharacterApproximation (f ^ a) N

def UniformPowersSubgroup : Prop :=
  ∀ (f : Phase) (N : ℕ → Positive),
    ∃ H : AddSubgroup ℤ, ∀ a : ℤ,
      a ∈ H ↔ ShiftLimits.PowerSubgroupSpec.UniformPowerApproximation f N a

end ComplexShiftLimits.ApproximationAlgebraSpec
