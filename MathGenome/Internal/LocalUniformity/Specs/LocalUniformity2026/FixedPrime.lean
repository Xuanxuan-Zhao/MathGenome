import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Padic

open scoped BigOperators ENNReal

namespace LocalUniformity.FixedPrimeSpec

noncomputable section

/-- The signed numerator obtained by clearing the cube's logarithmic derivative.
Coordinate zero is the base and successor coordinates are the shifts. -/
def derivativeNumerator (j : ℕ) : MvPolynomial (Fin (j + 1)) ℤ :=
  ∑ ω : CubeVertex j,
    (if Even ω.card then 1 else -1) *
      ∏ ω' ∈ Finset.univ.erase ω,
        (MvPolynomial.X 0 + ∑ i ∈ ω', MvPolynomial.X i.succ)

def derivativeNumeratorType := (j : ℕ) → MvPolynomial (Fin (j + 1)) ℤ

def numeratorNonzeroStatement : Prop := ∀ j : ℕ, derivativeNumerator j ≠ 0

/-- Mean of the absolute local cube correlation over the integer cubes on `[N]`. -/
def meanLocalNorm {j : ℕ} (p : ℕ) [Fact p.Prime] (N : ℕ) (b : ℤ_[p] → ℂ) : ℝ :=
  finiteAverage (CubeDataSpec.cubes j N) (fun c => ‖PadicSpec.localCubeIntegral p b c‖)

def meanLocalNormType := ∀ {_j : ℕ} (p : ℕ) [Fact p.Prime], ℕ → (ℤ_[p] → ℂ) → ℝ

/-- The bound after the valuation cutoff and the residue count. -/
def fixedPrimeBoundStatement : Prop :=
  ∀ j : ℕ, 2 ≤ j → ∃ C : ℝ, 0 < C ∧
    ∀ (p : ℕ) [Fact p.Prime] (M ℓ N : ℕ), 1 ≤ M → 1 ≤ ℓ → 0 < N →
    ∀ {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q), ξ.IsPrimitive →
      2 * (ℓ + M) + 2 ≤ q.factorization p →
    ∀ (f : ArithmeticSequence), OneBounded f →
    ∀ (τ : ℝ) (atZero : ℂ), ‖atZero‖ ≤ 1 →
      meanLocalNorm (j := j) p N (PadicSpec.localFactor ξ f τ p atZero) ≤
        (2 : ℝ) ^ j / (p : ℝ) ^ (M + 1) +
        C * ((Compatible.rootProportion p (j + 1) (derivativeNumerator j) ℓ).toReal +
          (p : ℝ) ^ ℓ / (N : ℝ))

/-- At each fixed prime the mean correlation vanishes uniformly as the cube length
and the conductor exponent independently tend to infinity. -/
def fixedPrimeStatement : Prop :=
  ∀ (j : ℕ), 2 ≤ j → ∀ (p : ℕ) [Fact p.Prime],
    ∀ ε : ℝ, 0 < ε → ∃ E N₀ : ℕ,
      ∀ {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q), ξ.IsPrimitive →
        E ≤ q.factorization p →
      ∀ N : ℕ, N₀ ≤ N →
      ∀ (f : ArithmeticSequence), OneBounded f →
      ∀ (τ : ℝ) (atZero : ℂ), ‖atZero‖ ≤ 1 →
        meanLocalNorm (j := j) p N (PadicSpec.localFactor ξ f τ p atZero) < ε

end

end LocalUniformity.FixedPrimeSpec
