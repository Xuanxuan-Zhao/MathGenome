import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ModelDefs
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.MainProd

open scoped BigOperators
open MeasureTheory
open LocalUniformity (CubeVertex ModelPair archimedeanTwist modelCutoff primesUpTo)
open LocalUniformity.CubeDataSpec (CubeTuple)

namespace OrdinaryV89.CubeFactorsSpec

noncomputable section

def positiveCubesType := LocalUniformity.CubeDataSpec.cubesType
def primeComponentsType := LocalUniformity.PadicSpec.primeComponentsType
def localCharacterType := LocalUniformity.PadicSpec.localCharacterType
def localCoefficientType := LocalUniformity.PadicSpec.localCoefficientType
def localFactorType := LocalUniformity.PadicSpec.localFactorType
def localCubeIntegralType := LocalUniformity.PadicSpec.localCubeIntegralType
def realFactorType := LocalUniformity.CubePhaseSpec.realFactorType

set_option linter.unusedVariables false in
def factorProductMeanType :=
  ∀ {j : ℕ}, ArithmeticSequence → ℝ → ModelPair → (ℕ → ℂ) → ℕ → ℝ

/-- The cubes in Section 30 use positive integer offsets through the given length. -/
abbrev positiveCubes : LocalUniformity.CubeDataSpec.cubesType :=
  LocalUniformity.CubeDataSpec.cubes

abbrev primeComponents : LocalUniformity.PadicSpec.primeComponentsType :=
  LocalUniformity.PadicSpec.primeComponents

abbrev localCharacter : LocalUniformity.PadicSpec.localCharacterType :=
  LocalUniformity.PadicSpec.localCharacter

abbrev localCoefficient : LocalUniformity.PadicSpec.localCoefficientType :=
  LocalUniformity.PadicSpec.localCoefficient

abbrev localFactor : LocalUniformity.PadicSpec.localFactorType :=
  LocalUniformity.PadicSpec.localFactor

abbrev localCubeIntegral : LocalUniformity.PadicSpec.localCubeIntegralType :=
  LocalUniformity.PadicSpec.localCubeIntegral

abbrev realFactor : LocalUniformity.CubePhaseSpec.realFactorType :=
  LocalUniformity.CubePhaseSpec.realFactor

abbrev factorProductMean : factorProductMeanType :=
  @LocalUniformity.MainProdSpec.factorProductMean

def memPositiveCubesStatement : Prop :=
  ∀ {j N : ℕ} {c : CubeTuple j}, c ∈ positiveCubes j N ↔
    ∀ ω : CubeVertex j,
      1 ≤ LocalUniformity.CubeSpec.position c.1 c.2 ω ∧
        LocalUniformity.CubeSpec.position c.1 c.2 ω ≤ (N : ℤ)

def primeComponentsStatement : Prop :=
  LocalUniformity.PadicSpec.primeComponentsStatement

def localCharacterStatement : Prop :=
  LocalUniformity.PadicSpec.localCharacterStatement

def localCoefficientZeroStatement : Prop :=
  ∀ {q : ℕ} (ξ : DirichletCharacter ℂ q) (f : ArithmeticSequence),
    Multiplicative f → ∀ (τ : ℝ) (p : ℕ), localCoefficient ξ f τ p 0 = 1

def localFactorAtZeroStatement : Prop :=
  ∀ {q : ℕ} (ξ : DirichletCharacter ℂ q) (f : ArithmeticSequence)
    (τ : ℝ) (p : ℕ) [Fact p.Prime] (z : ℂ), localFactor ξ f τ p z 0 = z

def localFactorBoundStatement : Prop :=
  LocalUniformity.PadicSpec.localFactorBoundStatement

def localFactorMeasurableStatement : Prop :=
  LocalUniformity.PadicSpec.localFactorMeasurableStatement

/-- The model in (29) after removal of its real twist, at each positive integer. -/
def modelDecompositionStatement : Prop :=
  ∀ (f : ArithmeticSequence) (X : ℝ) (a : ModelPair),
    OneBounded f → Multiplicative f → (a.xi.character.conductor : ℝ) ≤ modelCutoff X →
    ∀ z : ℕ → ℂ, (∀ p ∈ primesUpTo (modelCutoff X), ‖z p‖ ≤ 1) →
    ∀ n : ℕ, 0 < n →
      LocalUniformity.ModelSpec.model f X a n * archimedeanTwist (-a.tau) n =
        ∏ p ∈ LocalUniformity.PadicSpec.cutoffPrimes (modelCutoff X),
          (letI : Fact p.val.Prime := ⟨p.property⟩
           localFactor a.xi.character f a.tau p.val (z p.val) (n : ℤ_[p.val]))

def localCubeBoundStatement : Prop :=
  ∀ {j q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q)
    (f : ArithmeticSequence), OneBounded f →
    ∀ (τ : ℝ) (p : ℕ) [Fact p.Prime] (z : ℂ), ‖z‖ ≤ 1 →
    ∀ c : CubeTuple j,
      Integrable (LocalUniformity.PadicSpec.localCubeIntegrand p (localFactor ξ f τ p z) c)
        (LocalUniformity.Compatible.haar p) ∧
      ‖localCubeIntegral p (localFactor ξ f τ p z) c‖ ≤ 1

def realFactorBoundStatement : Prop :=
  LocalUniformity.CubePhaseSpec.normRealFactorStatement

def factorProductMeanBoundsStatement : Prop :=
  ∀ {j : ℕ} (f : ArithmeticSequence) (X : ℝ) (a : ModelPair) (N : ℕ),
    OneBounded f → 0 < X →
    ∀ z : ℕ → ℂ, (∀ p ∈ primesUpTo (modelCutoff X), ‖z p‖ ≤ 1) →
      0 ≤ factorProductMean (j := j) f X a z N ∧ factorProductMean (j := j) f X a z N ≤ 1

end
end OrdinaryV89.CubeFactorsSpec
