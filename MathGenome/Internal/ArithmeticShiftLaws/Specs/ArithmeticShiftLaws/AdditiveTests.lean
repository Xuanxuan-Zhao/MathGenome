import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PhaseClass

open scoped BigOperators

namespace ArithmeticShiftLaws.AdditiveTestsSpec

open CoreSpec PhaseClassSpec
open Classical

/-- An exponential test of translated real additive coordinates is a phase
times the corresponding translation factor. Frequencies are in radians. -/
def additiveCharacterStatement : Prop :=
  ∀ (k : ℕ) (A : ℕ → ℕ → Fin k → ℝ) (b : ℕ → Fin k → ℝ)
    (t : Fin k → ℝ), (∀ j i, IsAdditive (fun n => A j n i)) →
    ∃ v : ℕ → Phase, (∀ j, IsMultiplicative (v j)) ∧
      ∀ j n, 0 < n →
        (Circle.exp (∑ i, t i * (A j n i - b j i)) : ℂ) =
          (Circle.exp (-(∑ i, t i * b j i)) : ℂ) * (v j n : ℂ)

/-- All bounded continuous tests of a tight translated additive vector admit
phase approximation with the bounds in the common phase approximation class. -/
def additivePhaseApproximationTestsStatement : Prop :=
  ∀ (N : ℕ → ℕ) (hN : IsCutoffSequence N) (k : ℕ)
    (A : ℕ → ℕ → Fin k → ℝ) (b : ℕ → Fin k → ℝ),
    (∀ j i, IsAdditive (fun n => A j n i)) →
    IsTight N hN (fun j n i => A j n i - b j i) →
    PhaseApproximationTests N (fun j n i => A j n i - b j i)

/-- The indicator of a local valuation event is the sum of two terms using
the constant phase and the sign normalized at one. -/
def valuationIndicatorPhaseStatement : Prop :=
  ∀ (p : ℕ) (_ : p.Prime) (S : Set ℕ),
    ∃ v : Phase, IsMultiplicative v ∧
      ∀ n, 0 < n →
        v n = (if 0 ∈ S then (-1 : Circle) else 1) *
          (if primeExponent p n ∈ S then (-1 : Circle) else 1) ∧
        Set.indicator {n | primeExponent p n ∈ S} (fun _ => (1 : ℂ)) n =
          (1 - (if 0 ∈ S then (-1 : ℂ) else 1) * (v n : ℂ)) / 2

/-- A fixed pattern of k local valuation events has an exact expansion
with 2^k phases and coefficients of modulus at most one. -/
def valuationPatternExpansionStatement : Prop :=
  ∀ (k : ℕ) (p : Fin k → ℕ) (S : Fin k → Set ℕ), (∀ i, (p i).Prime) →
    ∃ (c : Fin (2 ^ k) → ℂ) (v : Fin (2 ^ k) → Phase),
      (∀ a, ‖c a‖ ≤ 1) ∧ (∀ a, IsMultiplicative (v a)) ∧
      ∀ n, 0 < n →
        Set.indicator {n | ∀ i, primeExponent (p i) n ∈ S i} (fun _ => (1 : ℂ)) n =
          ∑ a, c a * (v a n : ℂ)

/-- Fixed finite valuation patterns give phase-approximable indicator rows. -/
def valuationPatternPhaseApproximableStatement : Prop :=
  ∀ (N : ℕ → ℕ) (_ : IsCutoffSequence N) (k : ℕ)
    (p : Fin k → ℕ) (S : Fin k → Set ℕ), (∀ i, (p i).Prime) →
    IsPhaseApproximable N (fun _ =>
      Set.indicator {n | ∀ i, primeExponent (p i) n ∈ S i} (fun _ => (1 : ℂ)))

end ArithmeticShiftLaws.AdditiveTestsSpec
