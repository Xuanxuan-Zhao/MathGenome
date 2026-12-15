import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticInverseSeries
import Mathlib.Topology.Instances.Real.Lemmas

/-! The normalized polynomials and the truncation estimates in Appendix B,
paper.tex 6094–6109. -/

namespace OrdinaryV89.SexticTruncationSpec

open SexticSeriesSpec SexticInverseSeriesSpec
open Filter
open scoped Topology

noncomputable section

def normalizedTruncationType :=
  ∀ {q : ℕ} [NeZero q], DirichletCharacter ℂ q → ℝ → ℕ → Polynomial ℂ

/-- The polynomial (P) in the truncation argument. -/
def testPolynomial : normalizedTruncationType := fun ψ v N =>
  let A := characterSeries ψ v
  Polynomial.C (PowerSeries.constantCoeff A)⁻¹ * truncLe (2 * N) A

/-- The polynomial (Q) with the ideal Möbius series cut off strictly below (N). -/
def inversePolynomial : normalizedTruncationType := fun ψ v N =>
  let A := characterSeries ψ v
  Polynomial.C (PowerSeries.constantCoeff A) *
    truncLe (2 * N) (correctionSeries ψ v * (truncLt N (mobiusSeries ψ v) : PowerSeries ℂ))

/-- The constant in the estimate for (C) may depend on the finite set of excluded primes. -/
def correctionNormStatement : Prop :=
  ∀ S : Finset ℕ, ∃ K : ℝ, 0 < K ∧
    ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ),
      ψ.IsPrimitive → ¬ sexticExceptional ψ v → excludedPrimes ψ = S →
      HasFiniteCoeffNorm (3 / 2) (correctionSeries ψ v) ∧
        coeffNorm (3 / 2) (correctionSeries ψ v) ≤ K * sexticHeight ψ v

def constantTermsStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ) (N : ℕ), 1 ≤ N →
    (testPolynomial ψ v N).coeff 0 = 1 ∧ (inversePolynomial ψ v N).coeff 0 = 1

def tailNormStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ),
    ψ.IsPrimitive → ¬ sexticExceptional ψ v →
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 1 ≤ N →
      coeffNorm (3 / 2) (testPolynomial ψ v N) *
        coeffNorm (3 / 2) (inversePolynomial ψ v N) ≤ K * (3 / 2 : ℝ) ^ N

def errorBound (N : ℕ) : ℝ :=
  (N : ℝ) * sexticRadius ^ (2 * N) * Real.exp (-(4 / 10 ^ 6 : ℝ) * N) +
    (sexticRadius ^ 2 / (3 / 2)) ^ N

def errorEstimateStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ),
    ψ.IsPrimitive → ¬ sexticExceptional ψ v →
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 1 ≤ N →
      (∀ k : ℕ, N ≤ k → k ≤ 2 * N →
        ‖mobiusCoefficient ψ v k‖ ≤ Real.exp (-(4 / 10 ^ 6 : ℝ) * N)) →
      coeffNorm sexticRadius
        ((1 - testPolynomial ψ v N * inversePolynomial ψ v N : Polynomial ℂ) :
          PowerSeries ℂ) ≤ K * errorBound N

def errorBoundTendstoStatement : Prop :=
  Tendsto errorBound atTop (𝓝 0)

end
end OrdinaryV89.SexticTruncationSpec
