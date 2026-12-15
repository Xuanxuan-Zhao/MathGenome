import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticSeries
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticCoefficients

namespace OrdinaryV89.SexticPeriodicSpec

open DirichletCharacter

noncomputable section

def periodMeanType := ∀ {q : ℕ} [NeZero q], DirichletCharacter ℂ q → ℂ

/-- Every residue occurs once in a period. -/
def periodMean : periodMeanType :=
  fun {q} _ η => (∑ a : ZMod q, η a) / (q : ℂ)

def epsilonTwistType := ∀ {q : ℕ}, DirichletCharacter ℂ q → DirichletCharacter ℂ (q * 3)

/-- Extend both characters to the common period before multiplying. -/
def epsilonTwist : epsilonTwistType :=
  fun {q} ψ => changeLevel (dvd_mul_right q 3) ψ *
    changeLevel (dvd_mul_left 3 q) epsilonThree

def EpsilonTwistApply : Prop :=
  ∀ {q : ℕ} (ψ : DirichletCharacter ℂ q) (n : ℕ),
    epsilonTwist ψ (n : ZMod (q * 3)) = ψ (n : ZMod q) * epsilonThree (n : ZMod 3)

def PeriodicCoefficientEstimate : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (η : DirichletCharacter ℂ q)
      (v : ℝ) (k : ℕ),
    ‖PowerSeries.coeff k (SexticSeriesSpec.characterSeries η v) -
        periodMean η / (1 - (v : ℂ) * Complex.I) ^ (k + 1)‖ ≤
      C * (q : ℝ) * (3 + |v|) * (1 / 2 : ℝ) ^ k

def MeanEqZeroOfNonprincipal : Prop :=
  ∀ {q : ℕ} [NeZero q] (η : DirichletCharacter ℂ q), η ≠ 1 → periodMean η = 0

def PrimitiveMeanExceptions : Prop :=
  ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q), ψ.IsPrimitive →
    (periodMean ψ ≠ 0 → (⟨q, ψ⟩ : Σ d : ℕ, DirichletCharacter ℂ d) = ⟨1, 1⟩) ∧
    (periodMean (epsilonTwist ψ) ≠ 0 →
      (⟨q, ψ⟩ : Σ d : ℕ, DirichletCharacter ℂ d) = ⟨3, epsilonThree⟩)

def NonexceptionalCoeffNorm : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
      (v : ℝ), ψ.IsPrimitive → ¬ sexticExceptional ψ v →
    let A := SexticSeriesSpec.characterSeries ψ v
    let B := SexticSeriesSpec.characterSeries (epsilonTwist ψ) v
    SexticSeriesSpec.HasFiniteCoeffNorm (3 / 2) A ∧
    SexticSeriesSpec.HasFiniteCoeffNorm (3 / 2) B ∧
    SexticSeriesSpec.coeffNorm (3 / 2) A + SexticSeriesSpec.coeffNorm (3 / 2) B ≤
      C * sexticHeight ψ v

end

end OrdinaryV89.SexticPeriodicSpec
