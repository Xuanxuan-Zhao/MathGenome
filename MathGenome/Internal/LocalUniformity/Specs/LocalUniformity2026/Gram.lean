import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.PrimeKernel
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.PrimeEstimates
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open Set Filter MeasureTheory
open scoped ContDiff Topology BigOperators

namespace LocalUniformity.GramSpec

/-- The single fixed smooth cutoff used for the prime band. -/
def Cutoff (Φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ Φ ∧ HasCompactSupport Φ ∧
    tsupport Φ ⊆ Ioo (1 / 2 : ℝ) 3 ∧
    (∀ x, 0 ≤ Φ x) ∧ ∀ x ∈ Icc (1 : ℝ) 2, 1 ≤ Φ x

noncomputable def twist (p : ℕ) (t : ℝ) : ℂ :=
  (p : ℂ) ^ ((t : ℂ) * Complex.I)

noncomputable def primeVector (Φ : ℝ → ℝ) (T : ℝ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t : ℝ) (p : ℕ) : ℂ :=
  (Real.sqrt (Φ ((p : ℝ) / T) * Real.log p) : ℂ) *
    star (χ p) * twist p (-t)

noncomputable def kernelError (Δ T : ℝ) (q : ℕ) (V : ℝ) : ℝ :=
  T ^ (1 - WidthSpec.rho0 Δ) * Real.log (2 * q * (3 + 2 * V)) +
    Real.sqrt T * Real.log (2 * T) ^ 2

/-- The scalar products use the convention linear in the coefficient vector.
Projecting the coefficient vector onto primes up to 3T suffices for the norm. -/
def primeGramStatement : Prop :=
  ∀ Δ : ℝ, 0 < Δ → Δ ≤ WidthSpec.delta →
  ∀ Φ : ℝ → ℝ, Cutoff Φ →
    ∃ C : ℝ, 0 < C ∧
      ∀ (q : ℕ) [NeZero q] (T V : ℝ) (J : ℕ)
        (χ : Fin J → DirichletCharacter ℂ q) (t : Fin J → ℝ) (a : ℕ → ℂ),
        2 ≤ T → 0 ≤ V → (∀ j, |t j| ≤ V) →
        (∀ j k, j ≠ k → χ j = χ k → 1 ≤ |t j - t k|) →
        (∑ j, ‖∑ p ∈ primesUpTo (3 * T),
          a p * star (primeVector Φ T (χ j) (t j) p)‖ ^ 2) ≤
          C * (T + (J : ℝ) * kernelError Δ T q V) *
            (∑ p ∈ primesUpTo (3 * T), ‖a p‖ ^ 2)

/-- Either endpoint can be included or excluded. -/
noncomputable def primeBand (T : ℝ) (includeLeft includeRight : Bool) : Finset ℕ :=
  open Classical in
  (primesUpTo (2 * T)).filter fun p =>
    (if includeLeft then T ≤ (p : ℝ) else T < (p : ℝ)) ∧
    (if includeRight then (p : ℝ) ≤ 2 * T else (p : ℝ) < 2 * T)

noncomputable def bandSum (T : ℝ) (includeLeft includeRight : Bool)
    (c : ℕ → ℂ) {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  ∑ p ∈ primeBand T includeLeft includeRight, c p * χ p * twist p t

noncomputable def largeValueSet (T V S A : ℝ) (includeLeft includeRight : Bool)
    (c : ℕ → ℂ) {q : ℕ} (χ : DirichletCharacter ℂ q) : Set ℝ :=
  {t | |t| ≤ V ∧
    ((primeBand T includeLeft includeRight).card : ℝ) * S ^ (-A) ≤
      ‖bandSum T includeLeft includeRight c χ t‖}

noncomputable def kappa (Δ N T : ℝ) : ℝ :=
  Real.log N * T ^ (-WidthSpec.rho0 Δ) + T ^ (-(1 / 2 : ℝ)) * Real.log (2 * T) ^ 2

/-- The constant is uniform over the moving modulus, height, scale and coefficients.
The little-o hypothesis is written as convergence after multiplication by S^(2 A₁). -/
def largeValueMeasureStatement : Prop :=
  ∀ Δ : ℝ, 0 < Δ → Δ ≤ WidthSpec.delta →
  ∀ Φ : ℝ → ℝ, Cutoff Φ →
  ∀ A₁ A B : ℝ, 100 ≤ A₁ → 0 < A → A ≤ A₁ → 0 ≤ B →
  ∃ C : ℝ, 0 < C ∧
    ∀ (T V : ℝ → ℝ) (q : ℝ → ℕ),
      (∀ᶠ N in atTop, 2 ≤ T N ∧ 0 ≤ V N ∧ 0 < q N ∧
        (q N : ℝ) ≤ N ^ B ∧ V N ≤ N ^ B) →
      Tendsto (fun N => kappa Δ N (T N) * Real.log N ^ (2 * A₁)) atTop (𝓝 0) →
      ∀ᶠ N in atTop, ∀ (includeLeft includeRight : Bool) (c : ℕ → ℂ),
        (∀ p ∈ primeBand (T N) includeLeft includeRight, ‖c p‖ ≤ 1) →
        (∑' χ : DirichletCharacter ℂ (q N),
          volume (largeValueSet (T N) (V N) (Real.log N) A
            includeLeft includeRight c χ)) ≤ ENNReal.ofReal (C * Real.log N ^ (2 * A))

end LocalUniformity.GramSpec
