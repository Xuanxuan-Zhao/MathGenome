import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.Localization
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.KernelException

open MeasureTheory OrdinaryV89
open scoped ContDiff

namespace ShiftLimits.Analytic.LocalizationSpec

open OrdinaryV89.KernelTransformSpec (factor transform window)

noncomputable section

def windowType := (ℝ → ℂ) → ℝ → ℝ → ℂ
def prefactorType := ℝ → ℝ

def windowValue : windowType := window
def prefactorValue : prefactorType := factor
def angularTransformValue : windowType := transform

def smoothWindowStatement : Prop :=
  ∀ (Φ : ℝ → ℂ), KernelCutoff Φ → ∀ P : ℝ, Real.exp 4 ≤ P →
    ContDiff ℝ ∞ (window Φ P) ∧ tsupport (window Φ P) ⊆ Set.Icc (-2) 2

def windowDerivativeBoundsStatement : Prop :=
  ∀ (Φ : ℝ → ℂ), KernelCutoff Φ → ∀ k : ℕ,
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℝ, Real.exp 4 ≤ P → ∀ u : ℝ,
      ‖iteratedDeriv k (window Φ P) u‖ ≤ C

def prefactorBoundStatement : Prop :=
  ∃ C P₀ : ℝ, 0 < C ∧ Real.exp 1 ≤ P₀ ∧ ∀ P : ℝ, P₀ ≤ P →
    factor P ≤ C * P * (⌊Real.log P⌋₊ : ℝ) ^ (3 / 2 : ℝ)

def angularTransformBoundsStatement : Prop :=
  ∀ (Φ : ℝ → ℂ), KernelCutoff Φ →
    (∀ P : ℝ, Real.exp 4 ≤ P → ContDiff ℝ ∞ (transform Φ P)) ∧
    ∀ k N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ P : ℝ, Real.exp 4 ≤ P → ∀ t : ℝ,
      (1 + |t|) ^ N * ‖iteratedDeriv k (transform Φ P) t‖ ≤ C

/-- Absolute integrability of the localization integrand and of its coefficient
expansion, with a summable sequence of termwise integrals of the norms. -/
def absoluteConvergenceStatement : Prop :=
  ∀ (Φ : ℝ → ℂ), KernelCutoff Φ →
    ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q), ψ.IsPrimitive →
      ∀ P w : ℝ, Real.exp 4 ≤ P →
        let m := ⌊Real.log P⌋₊
        let M := fun t : ℝ => transform Φ P t *
          Complex.exp (↑(-(t * Real.log P)) * Complex.I)
        Integrable (fun t => M t * sexticCoefficient ψ (w + t) m) ∧
        (∀ n : ℕ, Integrable (fun t => M t * sexticVonMangoldtTerm ψ (w + t) m n)) ∧
        Summable (fun n : ℕ => ∫ t : ℝ, ‖M t * sexticVonMangoldtTerm ψ (w + t) m n‖)

def localizationIdentityStatement : Prop :=
  ∀ (Φ : ℝ → ℂ), KernelCutoff Φ →
    ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q), ψ.IsPrimitive →
      ∀ P w : ℝ, Real.exp 4 ≤ P →
        (∑' n : ℕ, Φ ((n : ℝ) / P) * (ArithmeticFunction.vonMangoldt n : ℂ) *
          characterSequence ψ n * LocalUniformity.archimedeanTwist w n) =
        ((factor P / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ t : ℝ, transform Φ P t * Complex.exp (↑(-(t * Real.log P)) * Complex.I) *
            sexticCoefficient ψ (w + t) ⌊Real.log P⌋₊

def cutoffOscillatoryIntegralBoundStatement : Prop :=
  ∀ (Φ h : ℝ → ℂ), KernelCutoff Φ → KernelExceptionSpec.FrequencyCutoff h →
    ∀ J : ℝ, 1 ≤ J → ∃ C : ℝ, 0 < C ∧
      ∀ P : ℝ, Real.exp 4 ≤ P → ∀ w u : ℝ,
        ‖∫ t : ℝ, transform Φ P t * h (w + t) *
            Complex.exp (↑(t * u) * Complex.I)‖ ≤
          C / ((1 + |w|) ^ J * (1 + |u|) ^ (2 : ℕ))

/-- The contribution to the right-hand side of the localization identity after
inserting the fixed frequency cutoff. -/
def cutoffContributionStatement : Prop :=
  ∀ (Φ h : ℝ → ℂ), KernelCutoff Φ → KernelExceptionSpec.FrequencyCutoff h →
    ∀ J : ℝ, 1 ≤ J →
      ∃ C P₀ : ℝ, 0 < C ∧ Real.exp 4 ≤ P₀ ∧
        ∀ P : ℝ, P₀ ≤ P →
          ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (w : ℝ),
            ‖((factor P / (2 * Real.pi) : ℝ) : ℂ) *
              ∫ t : ℝ, transform Φ P t *
                Complex.exp (↑(-(t * Real.log P)) * Complex.I) *
                sexticCoefficient ψ (w + t) ⌊Real.log P⌋₊ * h (w + t)‖ ≤
            C * P / (1 + |w|) ^ J

end
end ShiftLimits.Analytic.LocalizationSpec
