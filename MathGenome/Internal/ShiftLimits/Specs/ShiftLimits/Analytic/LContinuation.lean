import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.LContinuation
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.LDisc

open Filter MeasureTheory Set
open scoped Topology

namespace ShiftLimits.Analytic.LContinuationSpec

open OrdinaryV89
open OrdinaryV89.LContinuationSpec (periodMean continuationKernel)
open OrdinaryV89.LDiscSpec (discRadius logarithmicSeries)

/-- The summatory function at a real cutoff differs from its linear mean by
at most twice the conductor. For a primitive character its level is its conductor. -/
def discrepancyBound : Prop :=
  ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q), ψ.IsPrimitive →
    ∀ x : ℝ, 1 ≤ x →
      ‖(∑ n ∈ prefixIndices x, characterSequence ψ n) - periodMean ψ * (x : ℂ)‖ ≤
        2 * (q : ℝ)

def holomorphy : Prop :=
  ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q), ψ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → (s ≠ 1 ∨ ψ ≠ 1) → AnalyticAt ℂ ψ.LFunction s

/-- The continuation kernel is `(A(x) - b x) x^(-s-1)`, with `b` the period mean. -/
def integralFormula : Prop :=
  ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q), ψ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → (s ≠ 1 ∨ ψ ≠ 1) →
      ψ.LFunction s = periodMean ψ * s / (s - 1) +
        s * ∫ x in Ioi (1 : ℝ), continuationKernel ψ s x

def integralDerivative : Prop :=
  ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q), ψ.IsPrimitive →
    ∀ (n : ℕ) (s : ℂ), 0 < s.re →
      IntegrableOn (fun x ↦ iteratedDeriv n (fun z ↦ continuationKernel ψ z x) s)
        (Ioi (1 : ℝ)) ∧
      iteratedDeriv n (fun z ↦ ∫ x in Ioi (1 : ℝ), continuationKernel ψ z x) s =
        ∫ x in Ioi (1 : ℝ), iteratedDeriv n (fun z ↦ continuationKernel ψ z x) s

/-- Order zero gives local uniform convergence of the integral itself. -/
def integralLocallyUniform : Prop :=
  ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q), ψ.IsPrimitive →
    ∀ n : ℕ, TendstoLocallyUniformlyOn
      (fun R : ℝ ↦ iteratedDeriv n (fun s ↦ ∫ x in Ioc (1 : ℝ) R, continuationKernel ψ s x))
      (iteratedDeriv n (fun s ↦ ∫ x in Ioi (1 : ℝ), continuationKernel ψ s x))
      atTop {s : ℂ | 0 < s.re}

/-- At fixed character and height the size condition of Lemma B.1 is eventually met. -/
def eventualCoefficientDecay : Prop :=
  ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ),
    ψ.IsPrimitive → ¬ sexticExceptional ψ v →
    ∀ᶠ m : ℕ in atTop, 1 ≤ m ∧
      ‖sexticCoefficient ψ v m‖ ≤ Real.exp (-(5 / 10 ^ 7 : ℝ) * m)

def absoluteConvergence : Prop :=
  ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ),
    ψ.IsPrimitive → ¬ sexticExceptional ψ v →
    ∀ z : ℂ, ‖z‖ < discRadius →
      Summable (fun m : ℕ+ ↦ ‖sexticCoefficient ψ v m * z ^ (m : ℕ)‖)

def logIdentity : Prop :=
  ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ),
    ψ.IsPrimitive → ¬ sexticExceptional ψ v →
    ∀ z : ℂ, ‖z‖ < discRadius →
      ψ.LFunction (2 - (v : ℂ) * Complex.I - z) =
        ψ.LFunction (2 - (v : ℂ) * Complex.I) * Complex.exp (logarithmicSeries ψ v z)

def discNonvanishing : Prop :=
  ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ),
    ψ.IsPrimitive → ¬ sexticExceptional ψ v →
    ∀ z : ℂ, ‖z‖ < discRadius → ψ.LFunction (2 - (v : ℂ) * Complex.I - z) ≠ 0

def lineNonvanishing : Prop :=
  ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ),
    ψ.IsPrimitive → ¬ sexticExceptional ψ v →
    ∀ s : ℂ, s.im = -v → 2 - discRadius < s.re → ψ.LFunction s ≠ 0

end ShiftLimits.Analytic.LContinuationSpec
