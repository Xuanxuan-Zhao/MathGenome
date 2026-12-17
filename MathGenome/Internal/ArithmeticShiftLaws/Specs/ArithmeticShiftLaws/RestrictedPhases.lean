import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CharacterPhase
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PhaseClass

open Filter
open scoped BigOperators

namespace ArithmeticShiftLaws.RestrictedPhasesSpec

open CoreSpec

/-- One bound controls both the comparison frequencies and the squared prime distances. -/
def IsRestrictedPhaseRow (N : ℕ → ℕ) (v : ℕ → Phase) : Prop :=
  (∀ j, IsMultiplicative (v j)) ∧
    ∃ (C : ℝ) (t : ℕ → ℝ), ∀ j,
      |t j| ≤ C ∧ CharacterPhaseSpec.primeDistance (N j) (v j)
        (fun n => CharacterPhaseSpec.twist (t j) n) ≤ C

/-- Phase approximation in prefix mean with a common restriction bound for the
approximating phases at each fixed accuracy. -/
def IsRestrictedPhaseApproximable (N : ℕ → ℕ) (T : ℕ → ℕ → ℂ) : Prop :=
  PhaseClassSpec.IsUniformlyBounded T ∧
    ∀ ε : ℝ, 0 < ε → ∃ (M : ℕ) (c : ℕ → Fin M → ℂ) (v : ℕ → Fin M → Phase)
        (C : ℝ) (t : ℕ → Fin M → ℝ),
      (∀ j a, ‖c j a‖ ≤ (M : ℝ)) ∧
      (∀ j a, IsMultiplicative (v j a)) ∧
      (∀ j a, |t j a| ≤ C ∧ CharacterPhaseSpec.primeDistance (N j) (v j a)
        (fun n => CharacterPhaseSpec.twist (t j a) n) ≤ C) ∧
      limsup (fun j => prefixAverage (N j) (fun n =>
        ‖T j n - ∑ a : Fin M, c j a * (v j a n : ℂ)‖)) atTop < ε

/-- Restricted approximation after every bounded continuous one-site test. -/
def RestrictedPhaseApproximationTests {E : Type*} [TopologicalSpace E]
    (N : ℕ → ℕ) (X : ℕ → ℕ → E) : Prop :=
  ∀ ψ : BoundedContinuousFunction E ℂ,
    IsRestrictedPhaseApproximable N (fun j n => ψ (X j n))

abbrev IsRestrictedPhaseRowType := type_of% @IsRestrictedPhaseRow
abbrev IsRestrictedPhaseApproximableType := type_of% @IsRestrictedPhaseApproximable
abbrev RestrictedPhaseApproximationTestsType := type_of% @RestrictedPhaseApproximationTests

def IsRestrictedPhaseRow.mulStatement : Prop :=
  ∀ {N : ℕ → ℕ} {v w : ℕ → Phase}, IsRestrictedPhaseRow N v →
    IsRestrictedPhaseRow N w → IsRestrictedPhaseRow N (fun j n => v j n * w j n)

def IsRestrictedPhaseRow.prodStatement : Prop :=
  ∀ {ι : Type*} {N : ℕ → ℕ} (s : Finset ι) (v : ι → ℕ → Phase),
    (∀ i ∈ s, IsRestrictedPhaseRow N (v i)) →
    IsRestrictedPhaseRow N (fun j n => ∏ i ∈ s, v i j n)

def IsRestrictedPhaseRow.conjStatement : Prop :=
  ∀ {N : ℕ → ℕ} {v : ℕ → Phase}, IsRestrictedPhaseRow N v →
    IsRestrictedPhaseRow N (fun j n => (v j n)⁻¹)

end ArithmeticShiftLaws.RestrictedPhasesSpec
