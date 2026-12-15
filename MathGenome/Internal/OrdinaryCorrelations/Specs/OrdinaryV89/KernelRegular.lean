import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.KernelTransform
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticCoefficients

open MeasureTheory

namespace OrdinaryV89.KernelRegularSpec

noncomputable section

/-- A fixed smooth cutoff equal to one on `[-2,2]` and supported on `[-3,3]`. -/
def exceptionBump : ContDiffBump (0 : ℝ) where
  rIn := 2
  rOut := 3
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- The frequency cutoff for the two exceptional primitive characters. -/
def exceptionCutoff {d : ℕ} (ψ : DirichletCharacter ℂ d) : ℝ → ℝ := by
  classical
  exact if (⟨d, ψ⟩ : Σ n : ℕ, DirichletCharacter ℂ n) ∈ sexticExceptionalCharacters
  then exceptionBump else 0

/-- The integrand of the regular part of the angular-frequency localization. -/
def integrand (Φ : ℝ → ℂ) (P : ℝ)
    {d : ℕ} [NeZero d] (ψ : DirichletCharacter ℂ d) (w t : ℝ) : ℂ :=
  KernelTransformSpec.transform Φ P t *
    Complex.exp (↑(-(t * Real.log P)) * Complex.I) *
    sexticCoefficient ψ (w + t) ⌊Real.log P⌋₊ *
    (1 - (exceptionCutoff ψ (w + t) : ℂ))

/-- The regular part of the localization formula, uniformly in the modulus and twist. -/
def regularBoundStatement : Prop :=
  ∀ Φ : ℝ → ℂ, KernelCutoff Φ →
    ∃ C P₀ : ℝ, 0 < C ∧ 2 ≤ P₀ ∧
      ∀ (P : ℝ), P₀ ≤ P →
        ∀ {q d : ℕ} [NeZero q] [NeZero d]
          (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ d),
          ψ.IsPrimitive → ∀ hd : d ∣ q, DirichletCharacter.changeLevel hd ψ = χ →
          ∀ w : ℝ, Real.log (2 * (q : ℝ) * (3 + |w|)) ≤ P ^ (8 * rho0) →
            Integrable (integrand Φ P ψ w) ∧
              ‖((KernelTransformSpec.factor P / (2 * Real.pi) : ℝ) : ℂ) *
                  ∫ t : ℝ, integrand Φ P ψ w t‖ ≤
                C * (P ^ (-2 : ℤ) +
                  P * (⌊Real.log P⌋₊ : ℝ) ^ (3 / 2 : ℝ) *
                    Real.exp (-(5 / 10 ^ 7 : ℝ) * ⌊Real.log P⌋₊))

end
end OrdinaryV89.KernelRegularSpec
