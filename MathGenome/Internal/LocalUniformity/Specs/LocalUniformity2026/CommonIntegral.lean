import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.LongConvolution
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Perron
import Mathlib.NumberTheory.LSeries.Convolution

open scoped BigOperators
local infixl:70 " ⍟ " => LSeries.convolution

namespace LocalUniformity.CommonIntegralSpec

open LongConvolutionSpec PerronSpec

noncomputable section

/-- The shift of a sequence by a real amount in the Dirichlet variable. -/
def shift (a : ArithmeticSequence) (r : ℝ) : ArithmeticSequence :=
  fun n => a n * (↑((n : ℝ) ^ (-r)) : ℂ)

def polynomialCoefficients (f : ArithmeticSequence) (X y : ℝ) : ArithmeticSequence :=
  fun n => if n ∈ (positiveUpTo (X / y)).filter
    (fun n : ℕ => y < (n : ℝ) ∧ (n : ℝ) < X / y) then roughMangoldt f y n else 0

/-- Coefficients of the series before shifting the Perron line, with β = 2u. -/
def coefficients (f : ArithmeticSequence) (X y α u : ℝ) : ArithmeticSequence :=
  smoothPart f y ⍟ (shift (polynomialCoefficients f X y) α ⍟
    (shift (polynomialCoefficients f X y) (α + 2 * u) ⍟
      shift (roughPart f y) (α + 2 * u)))

def truncationHeight (X : ℝ) : ℝ := Real.log X ^ 3

/-- The contour formula parametrized by real height, with the factor two
from the change of variable β = 2u included in the normalization. -/
def verticalIntegral (f : ArithmeticSequence) (X y z : ℝ) : ℂ :=
  let η := shiftLimit y
  let c := integrationLine X
  let T := truncationHeight X
  (∫ α in (0 : ℝ)..η, ∫ u in (0 : ℝ)..η, ∫ t in -T..T,
    let s := onLine c t
    let q := s - (α : ℂ) - (u : ℂ)
    smoothSeries f y q * roughSeries f y (s + (u : ℂ)) *
      roughPolynomial f X y (s - (u : ℂ)) * roughPolynomial f X y (s + (u : ℂ)) *
      positivePower z q / q) / (Real.pi : ℂ)

def errorTerm (f : ArithmeticSequence) (X y z α u : ℝ) (n : ℕ) : ℝ :=
  ‖coefficients f X y α u (n + 1)‖ *
    (z / (n + 1 : ℝ)) ^ (integrationLine X - α - u) *
    weight (truncationHeight X) (z / (n + 1 : ℝ))

/-- The near range includes both boundaries as well as any integer endpoint z. -/
def integratedError (near : Bool) (f : ArithmeticSequence) (X y z : ℝ) : ℝ :=
  2 * (∫ α in (0 : ℝ)..shiftLimit y, ∫ u in (0 : ℝ)..shiftLimit y,
    ∑' n : ℕ, if decide (n + 1 ∈ comparableIntegers z) = near then
      errorTerm f X y z α u n else 0)

def commonIntegralStatement : Prop :=
  ∀ Δ : ℝ, 0 < Δ → Δ ≤ WidthSpec.delta →
    ∃ C X₀ : ℝ, 0 < C ∧ 2 ≤ X₀ ∧
      ∀ X w : ℝ, X₀ ≤ X → 1 ≤ w → w ≤ X ^ (1 / 3 : ℝ) →
        ∀ f : ArithmeticSequence, OneBounded f → CompletelyMultiplicative f → f 1 = 1 →
          ∀ z : ℝ, (z = X ∨ z = X / w) →
            let y := splitPoint Δ X w
            let logX := Real.log X
            let T := truncationHeight X
            let R := C * (z * Real.log y / logX)
            ‖(∑ j ∈ positiveUpTo z, f j) - verticalIntegral f X y z‖ ≤ R ∧
            ‖firstRemainder f y z‖ ≤ R ∧ ‖secondRemainder f y z‖ ≤ R ∧
            integratedError true f X y z ≤ C * (z * logX / T) ∧
            integratedError false f X y z ≤ C * (z * logX * Real.log y / T) ∧
            ∀ α u t : ℝ, α ∈ Set.Icc 0 (shiftLimit y) → u ∈ Set.Icc 0 (shiftLimit y) →
              smoothSeries f y (onLine (integrationLine X + u) t) ≠ 0 ∧
              ‖smoothSeries f y (onLine (integrationLine X - α - u) t) /
                smoothSeries f y (onLine (integrationLine X + u) t)‖ ≤ C

end

end LocalUniformity.CommonIntegralSpec
