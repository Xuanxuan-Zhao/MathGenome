import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticInverseSeries

/-! Absolute convergence and inversion of the series in Appendix B,
paper.tex 6077–6094. -/

namespace OrdinaryV89.SexticIdealInverseSpec

open LocalUniformity.Eisenstein

/-- All three series converge absolutely at each positive radius below one. -/
def absoluteConvergence : Prop :=
  ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v r : ℝ), 0 < r → r < 1 →
    SexticSeriesSpec.HasFiniteCoeffNorm r (SexticSeriesSpec.characterSeries ψ v) ∧
    SexticSeriesSpec.HasFiniteCoeffNorm r (SexticInverseSeriesSpec.correctionSeries ψ v) ∧
    SexticSeriesSpec.HasFiniteCoeffNorm r (SexticInverseSeriesSpec.mobiusSeries ψ v)

/-- The formal product identity asserts equality in every degree. -/
def inverseIdentity : Prop :=
  ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ),
    SexticSeriesSpec.characterSeries ψ v *
      SexticInverseSeriesSpec.correctionSeries ψ v *
      SexticInverseSeriesSpec.mobiusSeries ψ v = 1

/-- The ideal Möbius coefficients are bounded by one absolute constant. -/
def uniformCoefficientBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (v : ℝ) (k : ℕ), ‖SexticInverseSeriesSpec.mobiusCoefficient ψ v k‖ ≤ C

end OrdinaryV89.SexticIdealInverseSpec
