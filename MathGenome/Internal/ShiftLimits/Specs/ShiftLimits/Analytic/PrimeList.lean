import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.KernelDefs
import Mathlib.NumberTheory.MulChar.Lemmas

open scoped BigOperators
open OrdinaryV89
open LocalUniformity (primesUpTo)

namespace ShiftLimits.Analytic.PrimeListSpec

/-- On primes, the vector is supported within the finite summation domain. -/
def vectorSupportStatement : Prop :=
  ∀ (Φ : ℝ → ℝ), GramCutoff Φ →
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (P t : ℝ), 2 ≤ P →
      ∀ p : ℕ, p.Prime → p ∉ primesUpTo (3 * P) →
        primeVector Φ P χ t p = 0

/-- The first vector is conjugated in the inner product. -/
def gramEntryStatement : Prop :=
  ∀ (Φ : ℝ → ℝ), GramCutoff Φ →
    ∀ {q : ℕ} [NeZero q] (χj χk : DirichletCharacter ℂ q) (P tj tk : ℝ), 2 ≤ P →
      primeInner P (primeVector Φ P χk tk) (primeVector Φ P χj tj) =
        primeKernel (fun x => (Φ x : ℂ)) (star χj * χk) P (tk - tj)

def primeGramStatement : Prop :=
  ∀ (Φ : ℝ → ℝ), GramCutoff Φ →
    ∃ C : ℝ, 0 < C ∧
      ∀ (q : ℕ) [NeZero q] (P V : ℝ) (J : ℕ)
        (χ : Fin J → DirichletCharacter ℂ q) (t : Fin J → ℝ) (a : ℕ → ℂ),
        2 ≤ P → TwistList V χ t →
        (∑ j, ‖primeInner P a (primeVector Φ P (χ j) (t j))‖ ^ 2) ≤
          C * (P + (J : ℝ) * kernelError P q V) *
            (∑ p ∈ primesUpTo (3 * P), ‖a p‖ ^ 2)

/-- The endpoint switches `false, true` give the band `(P, 2P]`. -/
def sparsePrimeListStatement : Prop :=
  ∃ C P₀ : ℝ, 0 < C ∧ 2 ≤ P₀ ∧
    ∀ (q : ℕ) [NeZero q] (P V : ℝ) (J : ℕ)
      (χ : Fin J → DirichletCharacter ℂ q) (t : Fin J → ℝ),
      P₀ ≤ P → TwistList V χ t → SparseTwistList P q J V →
        (J : ℝ) * kernelError P q V ≤ P ∧
        ∀ (includeLeft includeRight : Bool) (c : ℕ → ℂ),
          (∀ p ∈ primeBand P includeLeft includeRight, ‖c p‖ ≤ 1) →
          (∑ j, ‖bandAverage P includeLeft includeRight c (χ j) (t j)‖ ^ 2) ≤ C

end ShiftLimits.Analytic.PrimeListSpec
