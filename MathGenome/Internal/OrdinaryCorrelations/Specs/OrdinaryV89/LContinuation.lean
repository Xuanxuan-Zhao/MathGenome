import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CharacterDefs
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Analysis.Complex.LocallyUniformLimit

open Complex Filter Finset MeasureTheory Set
open scoped Topology

namespace OrdinaryV89
namespace LContinuationSpec

variable {q : ℕ} [NeZero q]

/-- The mean over the positive representatives 1 through q. -/
noncomputable def periodMean (χ : DirichletCharacter ℂ q) : ℂ :=
  (∑ n ∈ range q, characterSequence χ (n + 1)) / (q : ℂ)

/-- The discrepancy between the character prefix and its linear mean term. -/
noncomputable def characterDiscrepancy (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  (∑ n ∈ prefixIndices x, characterSequence χ n) - periodMean χ * (x : ℂ)

noncomputable def continuationKernel (χ : DirichletCharacter ℂ q) (s : ℂ) (x : ℝ) : ℂ :=
  characterDiscrepancy χ x * (x : ℂ) ^ (-(s + 1))

def seriesAgreement : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), 1 < s.re →
    χ.LFunction s = LSeries (characterSequence χ) s

def holomorphy : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    (s ≠ 1 ∨ χ ≠ 1) → AnalyticAt ℂ χ.LFunction s

def principalPole : Prop :=
  ∀ (q : ℕ) [NeZero q],
    (∏ p ∈ q.primeFactors, (1 - (p : ℂ)⁻¹)) ≠ 0 ∧
    Tendsto (fun s ↦ (s - 1) * DirichletCharacter.LFunctionTrivChar q s) (𝓝[≠] 1)
      (𝓝 (∏ p ∈ q.primeFactors, (1 - (p : ℂ)⁻¹)))

def meanZero : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → periodMean χ = 0

def discrepancyBound : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℝ), 1 ≤ x →
    ‖characterDiscrepancy χ x‖ ≤ 2 * (q : ℝ)

def integralFormula : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    0 < s.re → (s ≠ 1 ∨ χ ≠ 1) →
    χ.LFunction s = periodMean χ * s / (s - 1) +
      s * ∫ x in Ioi (1 : ℝ), continuationKernel χ s x

def integralDerivative : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ) (s : ℂ), 0 < s.re →
    IntegrableOn (fun x ↦ iteratedDeriv n (fun z ↦ continuationKernel χ z x) s) (Ioi (1 : ℝ)) ∧
    iteratedDeriv n (fun z ↦ ∫ x in Ioi (1 : ℝ), continuationKernel χ z x) s =
      ∫ x in Ioi (1 : ℝ), iteratedDeriv n (fun z ↦ continuationKernel χ z x) s

def integralLocallyUniform : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ),
    TendstoLocallyUniformlyOn
      (fun R : ℝ ↦ iteratedDeriv n (fun s ↦ ∫ x in Ioc (1 : ℝ) R, continuationKernel χ s x))
      (iteratedDeriv n (fun s ↦ ∫ x in Ioi (1 : ℝ), continuationKernel χ s x))
      atTop {s : ℂ | 0 < s.re}

end LContinuationSpec
end OrdinaryV89
