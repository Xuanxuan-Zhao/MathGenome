import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.VaryingPhases
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ApproxRule

open Filter MeasureTheory

namespace ArithmeticShiftLaws.PhaseTransferSpec

open ShiftLawSpec PhaseClassSpec FixedProblemSpec ResidueSpecs
set_option synthInstance.maxSize 1024

local instance {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] : SecondCountableTopology E :=
  (Module.finBasis ℂ E).equivFunL.toHomeomorph.secondCountableTopology

/-- Every row and its selected fixed positive divisibility lifts use the same sample.
The identity selection records all lifts, and divisor one records the original row. -/
def phaseTransferStatement : Prop :=
  fixedPhaseProductValue →
  ∀ {E : ℕ → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    [∀ i, FiniteDimensional ℂ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    (N : ℕ → ℕ+) (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (F : ℕ → (i : ℕ) → ℕ → E i) (D : ℕ → ℕ+ → ℕ+),
    (∀ i, InPhaseApproximationClass (fun j => (N j : ℕ))
      ⟨fun j => (N j).pos, hN⟩ (fun j => F j i)) →
    ∀ (default : (i : ℕ) → ℕ+ → E i)
      (μ : ProcessLaw (profiniteIntValue × ℝ × ((i : ℕ) → ℕ+ → E i))),
    IsExpandedMarkedShiftLimit default
      (fun j n i a => divisibilityLift (D i a) (F j i) n) N μ →
    ConditionalLawSpec.hasConditionalProductValue.{0, 0} μ

/-- The unmarked limit of any countable collection is also conditional product. -/
def ordinaryPhaseTransferStatement : Prop :=
  fixedPhaseProductValue →
  ∀ {E : ℕ → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    [∀ i, FiniteDimensional ℂ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    (N : ℕ → ℕ+) (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (F : ℕ → (i : ℕ) → ℕ → E i) (D : ℕ → ℕ+ → ℕ+),
    (∀ i, InPhaseApproximationClass (fun j => (N j : ℕ))
      ⟨fun j => (N j).pos, hN⟩ (fun j => F j i)) →
    ∀ (default : (i : ℕ) → ℕ+ → E i)
      (μ : ProcessLaw ((i : ℕ) → ℕ+ → E i)),
    IsOrdinaryShiftLimit default
      (fun j n i a => divisibilityLift (D i a) (F j i) n) N μ →
    ConditionalLawSpec.hasConditionalProductValue.{0, 0} μ

/-- A fixed divisibility lift preserves uniform tightness on the given cutoffs. -/
def divisibilityLiftTightStatement : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] (N : ℕ → ℕ+) 
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (F : ℕ → ℕ → E) (d : ℕ+),
    let h := And.intro (fun j => (N j).pos) hN
    IsTight (fun j => (N j : ℕ)) h F →
    IsTight (fun j => (N j : ℕ)) h (fun j => divisibilityLift d (F j))

end ArithmeticShiftLaws.PhaseTransferSpec
