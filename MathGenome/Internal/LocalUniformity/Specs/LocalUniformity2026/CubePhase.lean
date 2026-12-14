import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CubeData
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open scoped BigOperators

namespace LocalUniformity.CubePhaseSpec

noncomputable section

open CubeDataSpec (CubeTuple cubes)

/-- The real logarithmic phase at the integer offsets of a cube. -/
def phaseType := ∀ {j : ℕ}, ℝ → CubeTuple j → ℝ → ℝ

def phase : phaseType :=
  fun {j} τ c x =>
    τ * ∑ ω : CubeVertex j, (-1 : ℝ) ^ ω.card *
      Real.log (x + (CubeSpec.position (G := ℤ) c.1 c.2 ω : ℝ))

def oscillationType := ∀ {j : ℕ}, ℝ → CubeTuple j → ℝ → ℂ

def oscillation : oscillationType :=
  fun τ c x => Complex.exp (Complex.I * (phase τ c x : ℂ))

def realFactorType := ∀ {j : ℕ}, ℝ → ℝ → CubeTuple j → ℂ

/-- The oscillatory integral on the dyadic interval, normalized by its length. -/
def realFactor : realFactorType :=
  fun X τ c => (X : ℂ)⁻¹ * (∫ x in X..2 * X, oscillation τ c x)

def continuousPhaseStatement : Prop :=
  ∀ {j N : ℕ} {c : CubeTuple j} {X : ℝ},
    0 < X → c ∈ cubes j N → ∀ τ : ℝ,
    ContinuousOn (phase τ c) (Set.Icc X (2 * X))

def continuousOscillationStatement : Prop :=
  ∀ {j N : ℕ} {c : CubeTuple j} {X : ℝ},
    0 < X → c ∈ cubes j N → ∀ τ : ℝ,
    ContinuousOn (oscillation τ c) (Set.Icc X (2 * X))

def normRealFactorStatement : Prop :=
  ∀ {j N : ℕ} {c : CubeTuple j} {X : ℝ},
    0 < X → c ∈ cubes j N → ∀ τ : ℝ, ‖realFactor X τ c‖ ≤ 1

end

end LocalUniformity.CubePhaseSpec
