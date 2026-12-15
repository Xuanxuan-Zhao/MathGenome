import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticCoefficients
import Mathlib.NumberTheory.LSeries.DirichletContinuation

namespace OrdinaryV89.LDiscSpec

/-- The radius obtained from the decay exponent in Lemma B.1. -/
noncomputable def discRadius : ℝ := Real.exp (5 / 10 ^ 7)

/-- The logarithmic series has one term for each positive degree. -/
noncomputable def logarithmicSeries {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (v : ℝ) (z : ℂ) : ℂ :=
  ∑' m : ℕ+, sexticCoefficient ψ v m * z ^ (m : ℕ)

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

end OrdinaryV89.LDiscSpec
