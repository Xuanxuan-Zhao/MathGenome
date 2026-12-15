import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.KernelTransform
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticAbsolute

open MeasureTheory

namespace OrdinaryV89.LocalizationSpec

open KernelTransformSpec (factor transform)

/-- The integral in the localization formula exists, and its coefficient expansion
is absolutely summable in the integral of the norm. -/
def absoluteStatement : Prop :=
  ∀ (Φ : ℝ → ℂ), KernelCutoff Φ →
    ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q), ψ.IsPrimitive →
      ∀ P w : ℝ, Real.exp 4 ≤ P →
        let m := ⌊Real.log P⌋₊
        let M := fun t : ℝ => transform Φ P t *
          Complex.exp (↑(-(t * Real.log P)) * Complex.I)
        Integrable (fun t => M t * sexticCoefficient ψ (w + t) m) ∧
        (∀ n : ℕ, Integrable (fun t => M t * sexticVonMangoldtTerm ψ (w + t) m n)) ∧
        Summable (fun n : ℕ => ∫ t : ℝ, ‖M t * sexticVonMangoldtTerm ψ (w + t) m n‖)

/-- The exact localization identity in angular frequency, with the large-scale
threshold of the logarithmic window inversion. The terms at zero and one vanish. -/
def identityStatement : Prop :=
  ∀ (Φ : ℝ → ℂ), KernelCutoff Φ →
    ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q), ψ.IsPrimitive →
      ∀ P w : ℝ, Real.exp 4 ≤ P →
        (∑' n : ℕ, Φ ((n : ℝ) / P) * (ArithmeticFunction.vonMangoldt n : ℂ) *
          characterSequence ψ n * LocalUniformity.archimedeanTwist w n) =
        ((factor P / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ t : ℝ, transform Φ P t *
            Complex.exp (↑(-(t * Real.log P)) * Complex.I) *
            sexticCoefficient ψ (w + t) ⌊Real.log P⌋₊

end OrdinaryV89.LocalizationSpec
