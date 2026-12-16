import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticCoefficients
import Mathlib.NumberTheory.LSeries.DirichletContinuation

open Filter
open scoped Topology

namespace ShiftLimits.Analytic.ZeroFreeSpec

/-- Theorem 6.5, including the principal residue and the explicit primitive disc. -/
def zeroFreeStrip : Prop :=
  (∃ Δ : ℝ, 0 < Δ ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      1 - Δ < s.re → (χ ≠ 1 ∨ s ≠ 1) → χ.LFunction s ≠ 0) ∧
  (∀ (q : ℕ) [NeZero q],
    (∏ p ∈ q.primeFactors, (1 - (p : ℂ)⁻¹)) ≠ 0 ∧
    Tendsto (fun s ↦ (s - 1) * (1 : DirichletCharacter ℂ q).LFunction s)
      (𝓝[≠] 1) (𝓝 (∏ p ∈ q.primeFactors, (1 - (p : ℂ)⁻¹)))) ∧
  (∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ),
    ψ.IsPrimitive → ¬ OrdinaryV89.sexticExceptional ψ v →
    ∀ z : ℂ, ‖z‖ < Real.exp (5 / 10 ^ 7) →
      ψ.LFunction (2 - (v : ℂ) * Complex.I - z) ≠ 0)

/-- A common bounded-height width, including the filled-in value at the pole. -/
def exceptionalZeroFreeStrip : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℂ, 1 - δ < s.re → |s.im| ≤ 2 →
    DirichletCharacter.LFunctionTrivChar₁ 1 s ≠ 0 ∧
    OrdinaryV89.epsilonThree.LFunction s ≠ 0

/-- The finite factors in the change-of-level formula are nonzero in the open right half-plane. -/
def eulerFactorsNonvanishing : Prop :=
  ∀ (q Q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q) (s : ℂ), 0 < s.re →
    (∏ p ∈ Q.primeFactors, (1 - ψ (p : ZMod q) * (p : ℂ) ^ (-s))) ≠ 0

end ShiftLimits.Analytic.ZeroFreeSpec
