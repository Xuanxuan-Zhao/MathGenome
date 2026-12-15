import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticSeries
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticAbsolute
import Mathlib.NumberTheory.LSeries.DirichletContinuation

namespace OrdinaryV89.SexticEulerLogSpec

noncomputable section

/-- The value of the series from Appendix B, evaluated in its disk of absolute
convergence. -/
def characterSeriesValue {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (v : ℝ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, PowerSeries.coeff k (SexticSeriesSpec.characterSeries ψ v) * z ^ k

/-- The formal normalization of the series by its constant coefficient. -/
def normalizedCharacterSeries {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (v : ℝ) : PowerSeries ℂ :=
  PowerSeries.C (PowerSeries.constantCoeff (SexticSeriesSpec.characterSeries ψ v))⁻¹ *
    SexticSeriesSpec.characterSeries ψ v

/-- The half-plane Euler logarithm expanded about `2 - iv`.
The identities hold for all characters, including the two exceptional
primitive characters at bounded height. -/
def diskIdentityStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ) (z : ℂ), ‖z‖ < 1 →
    Summable (fun k : ℕ => ‖PowerSeries.coeff k (SexticSeriesSpec.characterSeries ψ v) * z ^ k‖) ∧
    Summable (fun m : ℕ+ => ‖sexticCoefficient ψ v m * z ^ (m : ℕ)‖) ∧
    characterSeriesValue ψ v z = ψ.LFunction (2 - (v : ℂ) * Complex.I - z) ∧
    characterSeriesValue ψ v z =
      characterSeriesValue ψ v 0 * Complex.exp (∑' m : ℕ+, sexticCoefficient ψ v m * z ^ (m : ℕ))

/-- Nonvanishing and the reciprocal bound at the center of the expansion. -/
def centerBoundStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ),
    characterSeriesValue ψ v 0 ≠ 0 ∧
    ‖(characterSeriesValue ψ v 0)⁻¹‖ ≤ ∑' n : ℕ, 1 / ((n + 1 : ℕ) : ℝ) ^ 2

/-- The formal logarithm of the normalized series has coefficients `B_m`. -/
def formalCoefficientsStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ),
    PowerSeries.constantCoeff (normalizedCharacterSeries ψ v) = 1 ∧
    PowerSeries.constantCoeff (PowerSeries.logOf (normalizedCharacterSeries ψ v)) = 0 ∧
    ∀ m : ℕ, 1 ≤ m →
      PowerSeries.coeff m (PowerSeries.logOf (normalizedCharacterSeries ψ v)) =
        sexticCoefficient ψ v m

end
end OrdinaryV89.SexticEulerLogSpec
