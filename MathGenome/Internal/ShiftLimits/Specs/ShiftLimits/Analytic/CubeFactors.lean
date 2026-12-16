import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ArithDefs
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.TruncCube
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CubePhase
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Model

open Filter MeasureTheory
open LocalUniformity
open LocalUniformity.CubeDataSpec (CubeTuple)
open LocalUniformity.PadicSpec (cutoffPrimes localCubeIntegrand)
open scoped BigOperators Topology

namespace ShiftLimits.Analytic.CubeFactorsSpec

noncomputable section

/-- The factor `b_p` from the CRT component at `p`, with value zero at the origin. -/
def localFactorType :=
  ∀ {q : ℕ}, DirichletCharacter ℂ q → ArithmeticSequence → ℝ →
    (p : ℕ) → [Fact p.Prime] → ℤ_[p] → ℂ

def localFactor : localFactorType :=
  fun ξ f τ p => PadicSpec.localFactor ξ f τ p 0

/-- The Haar average `C_p` of the conjugated local factors at the cube vertices. -/
def localCubeFactorType :=
  ∀ {j q : ℕ}, DirichletCharacter ℂ q → ArithmeticSequence → ℝ →
    (p : ℕ) → [Fact p.Prime] → CubeTuple j → ℂ

def localCubeFactor : localCubeFactorType :=
  fun ξ f τ p => PadicSpec.localCubeIntegral p (localFactor ξ f τ p)

/-- The normalized integral of the logarithmic oscillation on `[X, 2X]`. -/
abbrev realFactorType := CubePhaseSpec.realFactorType

def realFactor : realFactorType := CubePhaseSpec.realFactor

/-- The mean over integer centres in `(X, 2X]`, normalized by the real length `X`. -/
def cubeMean {j : ℕ} (g : ArithmeticSequence) (X : ℝ) (c : CubeTuple j) : ℂ :=
  (X : ℂ)⁻¹ * ∑ n ∈ TruncCubeSpec.centers X,
    ∏ ω : CubeVertex j, CubeSpec.conjugateAt ω
      (g (n + (CubeSpec.position c.1 c.2 ω).toNat))

def localProduct {j : ℕ} (f : ArithmeticSequence) (X : ℝ) (a : ModelPair)
    (c : CubeTuple j) : ℂ :=
  ∏ p : cutoffPrimes (modelCutoff X),
    letI : Fact p.val.val.Prime := ⟨p.val.property⟩
    localCubeFactor a.xi.character f a.tau p.val.val c

def modelDecompositionStatement : Prop :=
  ∀ (f : ArithmeticSequence) (X : ℝ) (a : ModelPair),
    OneBounded f → OrdinaryV89.Multiplicative f →
    (a.xi.character.conductor : ℝ) ≤ modelCutoff X →
    ∀ n : ℕ, 0 < n →
      ModelSpec.model f X a n * archimedeanTwist (-a.tau) n =
        ∏ p ∈ cutoffPrimes (modelCutoff X),
          letI : Fact p.val.Prime := ⟨p.property⟩
          localFactor a.xi.character f a.tau p.val (n : ℤ_[p.val])

def localCubeBoundStatement : Prop :=
  ∀ {j q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q) (f : ArithmeticSequence),
    OneBounded f → ∀ (τ : ℝ) (p : ℕ) [Fact p.Prime] (c : CubeTuple j),
      Integrable (localCubeIntegrand p (localFactor ξ f τ p) c) (Compatible.haar p) ∧
        ‖localCubeFactor ξ f τ p c‖ ≤ 1

def realFactorBoundStatement : Prop :=
  ∀ {j N : ℕ} {c : CubeTuple j} {X : ℝ},
    0 < X → c ∈ CubeDataSpec.cubes j N → ∀ τ : ℝ, ‖realFactor X τ c‖ ≤ 1

/-- The same error threshold applies to every permitted character, function and cube. -/
def uniformSeparationStatement : Prop :=
  ∀ (j : ℕ), 2 ≤ j → ∀ A C ε : ℝ, 0 < ε →
    ∀ᶠ X : ℝ in atTop,
      ∀ (f : ArithmeticSequence) (a : ModelPair),
        OneBounded f → OrdinaryV89.Multiplicative f →
        (a.xi.character.conductor : ℝ) ≤ Real.log X ^ C → |a.tau| ≤ X ^ A →
        ∀ (N : ℕ) (c : CubeTuple j), (N : ℝ) ≤ X + 1 →
          c ∈ CubeDataSpec.cubes j N →
          ‖cubeMean (ModelSpec.model f X a) X c -
            realFactor X a.tau c * localProduct f X a c‖ ≤ ε

def oscillationBoundStatement : Prop :=
  ∀ {j N : ℕ} {X τ x : ℝ} {c : CubeTuple j},
    1 ≤ j → 1 ≤ X → (N : ℝ) ≤ X + 1 →
    c ∈ CubeDataSpec.cubes j N → x ∈ Set.Icc X (2 * X) →
    ‖CubePhaseSpec.oscillation τ c x - 1‖ ≤
      ((j - 1).factorial : ℝ) * (|τ| * ((N : ℝ) / X) ^ j)

def shortFactorStatement : Prop :=
  ∀ (A C : ℝ) (j : ℕ), A + 1 < (j : ℝ) → 2 ≤ j →
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ X : ℝ in atTop,
        ∀ (f : ArithmeticSequence) (a : ModelPair),
          OneBounded f → OrdinaryV89.Multiplicative f →
          (a.xi.character.conductor : ℝ) ≤ Real.log X ^ C → |a.tau| ≤ X ^ A →
          ∀ (N : ℕ) (c : CubeTuple j), (N : ℝ) ≤ Real.log X →
            c ∈ CubeDataSpec.cubes j N →
            ‖cubeMean (ModelSpec.model f X a) X c - localProduct f X a c‖ ≤ ε

end

end ShiftLimits.Analytic.CubeFactorsSpec
