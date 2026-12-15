import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.KernelTransform
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticAbsolute

open scoped ContDiff
open MeasureTheory

namespace OrdinaryV89.KernelExceptionSpec

/-- The smooth auxiliary cutoff in the exceptional part of the kernel integral. -/
def FrequencyCutoff (h : ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ h ∧ tsupport h ⊆ Set.Icc (-3) 3

/-- The oscillatory integral obtained on inserting a term of the coefficient series.
Its estimate holds for arbitrary real log-frequency. -/
def oscillatoryIntegralBoundStatement : Prop :=
  ∀ (Φ h : ℝ → ℂ), KernelCutoff Φ → FrequencyCutoff h →
    ∀ J : ℝ, 1 ≤ J → ∃ C : ℝ, 0 < C ∧
      ∀ P : ℝ, Real.exp 4 ≤ P → ∀ w u : ℝ,
        ‖∫ t : ℝ, KernelTransformSpec.transform Φ P t * h (w + t) *
            Complex.exp (↑(t * u) * Complex.I)‖ ≤
          C / ((1 + |w|) ^ J * (1 + |u|) ^ (2 : ℕ))

/-- The cutoff contribution with the localization prefactor. The upper bound is
uniform over all characters, in particular the primitive characters in
`sexticExceptionalCharacters`. The proof needs only the support and smoothness
of the cutoff, so it also applies to the cutoff equal to one on `[-2,2]`. -/
def cutoffContributionBoundStatement : Prop :=
  ∀ (Φ h : ℝ → ℂ), KernelCutoff Φ → FrequencyCutoff h →
    ∀ J : ℝ, 1 ≤ J → ∃ C P₀ : ℝ, 0 < C ∧ Real.exp 4 ≤ P₀ ∧
      ∀ P : ℝ, P₀ ≤ P → ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (w : ℝ),
        ‖(KernelTransformSpec.factor P : ℂ) *
          ∫ t : ℝ, KernelTransformSpec.transform Φ P t * h (w + t) *
            Complex.exp (↑(-(t * Real.log P)) * Complex.I) *
            sexticCoefficient ψ (w + t) ⌊Real.log P⌋₊‖ ≤
          C * P / (1 + |w|) ^ J

end OrdinaryV89.KernelExceptionSpec
