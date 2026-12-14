import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Width
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Filter
open scoped Asymptotics

namespace LocalUniformity.SpScaleSpec

abbrev realMapType := ℝ → ℝ

abbrev realBinaryMapType := ℝ → ℝ → ℝ

abbrev dimensionExponentType := ℕ → ℕ

abbrev scalePredicateType :=
  ∀ {ι : Type*}, Filter ι → (ι → ℝ) → (ι → ℝ) → Prop

abbrev structuralParametersType := ℕ → ℕ → ℝ → Prop

abbrev graphExponentType := ℕ → ℝ → ℝ → Prop

abbrev gramErrorType := ℝ → ℝ → ℝ → ℝ

abbrev gramRequirementType :=
  ∀ {ι : Type*}, Filter ι → ℕ → ℝ → (ι → ℝ) → (ι → ℝ) → Prop

/-- The logarithmic scale of §8. A family of scales tends to infinity when
`Tendsto X l atTop`. -/
noncomputable def L : realMapType := Real.log

/-- The spectral growth parameter, evaluated at the original scale `X`. -/
noncomputable def tStar : realMapType :=
  fun X => Real.log (Real.log (L X))

/-- Number of windows at scale `Y` with length `h`, as a real normalization. -/
noncomputable def N : realBinaryMapType := fun Y h => Y / h

noncomputable def S : realBinaryMapType := fun Y h => Real.log (N Y h)

/-- Two-sided fixed log-power size relative to the original scale `X`.
Fixed multiplicative constants can be absorbed into the exponent as `X → ∞`. -/
def HasFixedLogPowerSize : scalePredicateType :=
  fun l X u =>
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in l, (L (X i)) ^ (-C) ≤ u i ∧ u i ≤ (L (X i)) ^ C

/-- The two-sided convention `Y = X L^{O(1)}`. -/
def IsLogarithmicScale : scalePredicateType :=
  fun l X Y => HasFixedLogPowerSize l X (fun i => Y i / X i)

/-- The envelope denoted by 𝔟, with a fixed exponent chosen before the moving data. -/
noncomputable def spectralEnvelope : realBinaryMapType :=
  fun C X => Real.exp (tStar X ^ C)

/-- A magnitude bounded by some allowed spectral envelope. -/
def IsSpectralBound : scalePredicateType :=
  fun l X u => ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, |u i| ≤ spectralEnvelope C (X i)

/-- The small-error convention, with constants and cutoffs allowed to depend on
the fixed requested exponent. -/
def IsSmall : scalePredicateType :=
  fun l X u =>
    ∀ A : ℝ, 0 < A → u =O[l] (fun i => Real.exp (-(tStar (X i) ^ A)))

/-- The upper-bound convention for general `L^{o(1)}` losses. -/
def IsSubpowerBound : scalePredicateType :=
  fun l X u => ∀ ε : ℝ, 0 < ε → u =O[l] (fun i => L (X i) ^ ε)

/-- Dimension bound, original degree bound, and positive strip width. These are
fixed parameters for structural constants. -/
def StructuralParametersAdmissible : structuralParametersType :=
  fun D k Δ => 1 ≤ D ∧ 1 ≤ k ∧ 0 < Δ

/-- The exponents in (gapbudget) depend only on the fixed dimension bound. -/
def a0 : dimensionExponentType := fun D => 4 * D + 10

def A1 : dimensionExponentType := fun D => 100 + 10 * a0 D

def K0 : dimensionExponentType := fun D => a0 D + 2 * A1 D + 20

/-- The lower bound on the structural choice `b_g` before the lift. -/
def IsGraphExponent : graphExponentType :=
  fun D Δ b => max 1100 ((2 * (A1 D : ℝ) + 3) / WidthSpec.rho0 Δ) < b

/-- The left side of (gramterminal), with inputs the strip width, `S`, and `T`. -/
noncomputable def gramError : gramErrorType :=
  fun Δ s T => s * T ^ (-WidthSpec.rho0 Δ) + T ^ (-(1 / 2 : ℝ)) * Real.log (2 * T) ^ (2 : ℕ)

/-- The prime Gram requirement at the fixed exponent `A₁` in (gapbudget).
Inputs after the fixed dimension bound and strip width are the families `S` and `T`. -/
def GramRequirement : gramRequirementType :=
  fun l D Δ s T =>
    (fun i => gramError Δ (s i) (T i)) =o[l] (fun i => s i ^ (-(2 * (A1 D : ℝ))))

end LocalUniformity.SpScaleSpec
