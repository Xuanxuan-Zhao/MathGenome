import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.StableSpan
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PhaseClass
import Mathlib.Probability.ConditionalProbability

open Filter MeasureTheory

namespace ArithmeticShiftLaws.RecoverDilatesSpec

open CoreSpec PhaseClassSpec StableSpanSpec

/-- Enlarge every positive integral cutoff by the same real factor. -/
theorem enlargedCutoff (N : ℕ → ℕ) (hN : IsCutoffSequence N) (C : ℝ) (hC : 1 ≤ C) :
    IsCutoffSequence (fun j => ⌊C * (N j : ℝ)⌋₊) := by
  have hle (j : ℕ) : N j ≤ ⌊C * (N j : ℝ)⌋₊ :=
    Nat.le_floor (by simpa using mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg (N j)))
  exact ⟨fun j => (hN.1 j).trans_le (hle j), tendsto_atTop_mono hle hN.2⟩

def stableRecoverySpanStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    (V : ℕ → A), IsMultiplicative V →
    ∃ (Q : Finset ℕ) (W : Subalgebra ℂ A),
      IsStablePrimeSet V Q ∧ W.toSubmodule = primeAvoidingSpan V Q

def recoverDilatesStatement : Prop :=
  ∀ {A E : Type*} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (V : ℕ → A), IsMultiplicative V →
    ∀ (Q : Finset ℕ), IsStablePrimeSet V Q →
    ∀ (W : Subalgebra ℂ A), W.toSubmodule = primeAvoidingSpan V Q →
    ∀ (N : ℕ → ℕ) (hN : IsCutoffSequence N) (L : ℕ → A →ₗ[ℂ] E),
      IsTight N hN (fun j => observe V (L j)) →
    ∀ (P : Finset ℕ), IsPrimeSet P → Q ⊆ P →
    ∀ (s : ℕ), 0 < s → SupportedOnPrimes s P →
    ∀ (w : W) (C : ℝ) (hC : 1 ≤ C),
      IsTight _ (enlargedCutoff N hN C hC)
        (fun j n => L j (V s * (w : A) * primeReducedMap V P n))

def tight_enlargedPrefixStatement : Prop :=
  ∀ {A E : Type*} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (V : ℕ → A), IsMultiplicative V →
    ∀ (N : ℕ → ℕ) (hN : IsCutoffSequence N) (L : ℕ → A →ₗ[ℂ] E),
      IsTight N hN (fun j => observe V (L j)) →
    ∀ (C : ℝ) (hC : 1 ≤ C),
      IsTight _ (enlargedCutoff N hN C hC) (fun j => observe V (L j))

/-- The enlarged-prefix law conditioned on a fixed residue class. An empty
intersection has zero conditional measure, so the uniform tail bound also
covers the finitely many rows where the progression has no sample point. -/
def tight_enlargedProgressionStatement : Prop :=
  ∀ {A E : Type*} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (V : ℕ → A), IsMultiplicative V →
    ∀ (N : ℕ → ℕ) (hN : IsCutoffSequence N) (L : ℕ → A →ₗ[ℂ] E),
      IsTight N hN (fun j => observe V (L j)) →
    ∀ (C : ℝ) (hC : 1 ≤ C) (a b : ℕ), 0 < a → b < a →
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ j : ℕ,
      ProbabilityTheory.cond (uniformPrefix _ ((enlargedCutoff N hN C hC).1 j) : Measure ℕ)
        {n | n % a = b} {n | K < ‖L j (V n)‖} < ENNReal.ofReal ε

end ArithmeticShiftLaws.RecoverDilatesSpec
