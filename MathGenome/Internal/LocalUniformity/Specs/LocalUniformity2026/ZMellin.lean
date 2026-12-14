import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZMask
import Mathlib.Analysis.MellinTransform

open MeasureTheory Set
open scoped ContDiff

namespace LocalUniformity.Eisenstein.ZMellinSpec

open Hyperbolic CompletedSpec ZMaskSpec
open CuspSpec (coordinatesAt)
open KubSpec (Group level)
open ZSeriesSpec (integralAction criticalParameter)
open ZTranslatesSpec (NonzeroIndex CoefficientBound DerivativesSummable)

noncomputable section

/-- The horizontal Wirtinger derivative with height held fixed. -/
def dz (θ : Coordinates → ℂ) (z : ℂ) (y : ℝ) : ℂ :=
  let D := fderiv ℝ (fun u : ℂ => θ (coordinatesAt u y)) z
  (D 1 - Complex.I * D Complex.I) / 2

def dzBar (θ : Coordinates → ℂ) (z : ℂ) (y : ℝ) : ℂ :=
  let D := fderiv ℝ (fun u : ℂ => θ (coordinatesAt u y)) z
  (D 1 + Complex.I * D Complex.I) / 2

abbrev gammaFactorType := ℂ → ℂ

def gammaFactor : gammaFactorType := fun s =>
  Complex.Gamma (s + 1 / 3) * Complex.Gamma (s + 2 / 3)

abbrev translateIntegralType := (Coordinates → ℂ) → ℂ → ℂ → ℂ

/-- The unweighted Mellin integral of the derivative of a horizontal translate. -/
def translateIntegral : translateIntegralType := fun θ z s =>
  mellin (dzBar θ z) (2 * s)

abbrev rowIntegralType :=
  ∀ {F : NonzeroIdeal} {S : Set (Ideal Integer)} {w : Integer},
    NonzeroIdeal → (Integer ⧸ F.val → ℂ) → (Coordinates → ℂ) → ℂ → ℂ

/-- The weighted sum of the Mellin integrals, with the finite Fourier weights. -/
def rowIntegral : rowIntegralType := fun {F S w} W φ θ s =>
  ∑ᶠ ℓ : shiftIndices F S w, shiftWeight W φ ℓ * translateIntegral θ (shift ℓ) s

def infinityFrequency (h : Integer) : ℂ := embedding h / lambda

def cuspFrequency (h : Integer) : ℂ := embedding h / (lambda * embedding level)

def cuspPoint (g : Group) : ℂ :=
  -(embedding (g.val 1 1)) / embedding (g.val 1 0)

/-- Expansion of the original theta function at infinity, including the
coefficient support and bound from the residue recursion. -/
def InfinityExpansion (h₀ : Integer) (θ : Coordinates → ℂ) : Prop :=
  ∃ (C : ℝ) (c : ℂ), 0 ≤ C ∧ CoefficientBound C (ThetaSpec.coefficient h₀) ∧
    ∀ p ∈ upper, Summable (fun h : NonzeroIndex =>
      ThetaSpec.coefficient h₀ h.val * ThetaSpec.infinityMode h.val p) ∧
      θ p = c * (p 2 : ℂ) ^ (2 - criticalParameter) +
        ∑' h : NonzeroIndex, ThetaSpec.coefficient h₀ h.val * ThetaSpec.infinityMode h.val p

/-- The level-R expansion, with its coefficients in the specified coordinates. -/
def CuspExpansion (θ : Coordinates → ℂ) (g : Group) (d : Integer → ℂ) : Prop :=
  ∃ (C : ℝ) (c : ℂ), 0 ≤ C ∧ CoefficientBound C d ∧ DerivativesSummable d ∧
    ∀ p ∈ upper, θ (integralAction g p) =
      c * (p 2 : ℂ) ^ (2 - criticalParameter) +
        ∑' h : NonzeroIndex, d h.val * ZTranslatesSpec.mode h.val p

def OnClosedVerticalStrips (J : ℂ → ℂ) : Prop :=
  ∀ a b : ℝ, a ≤ b → ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖J s‖ ≤ C

def integralRegularityStatement : Prop :=
  ∀ (h₀ : Integer) (θ : Coordinates → ℂ),
    ContDiffOn ℝ ∞ θ upper → InfinityExpansion h₀ θ →
    ThetaSpec.translatedExpansion θ →
    ∀ (a c : Integer), c ≠ 0 →
      let z := embedding a / embedding c
      (∀ s : ℂ, MellinConvergent (dzBar θ z) (2 * s)) ∧
      Differentiable ℂ (translateIntegral θ z) ∧
      OnClosedVerticalStrips (translateIntegral θ z)

def rowRegularityStatement : Prop :=
  ∀ (h₀ : Integer) (θ : Coordinates → ℂ),
    ContDiffOn ℝ ∞ θ upper → InfinityExpansion h₀ θ →
    ThetaSpec.translatedExpansion θ →
    ∀ (F W : NonzeroIdeal) {S : Set (Ideal Integer)} {w : Integer},
      w ≠ 0 → ∀ φ : Integer ⧸ F.val → ℂ,
      let J := rowIntegral (S := S) (w := w) W φ θ
      Differentiable ℂ J ∧ OnClosedVerticalStrips J

/-- The Dirichlet series in the right half-plane, term by term. -/
def rightTerm {moduli S} (D : ResidueData moduli S) (ξ : ResidueCharacter D)
    (k : NonzeroElement) (f : GoodIdeal S) (s : ℂ)
    (p : SquarefreeGoodIdeal S × GoodIdeal S) : ℂ :=
  let qn : ℝ := idealNorm p.1.val.val
  let qb : ℝ := idealNorm p.2.val
  coefficientValue D ξ k f p.1 p.2 * (Real.sqrt qb : ℂ) *
    ((qn * qb ^ 3 : ℝ) : ℂ) ^ (-s)

def rightStatement : Prop :=
  ∀ (h₀ : Integer) (θ : Coordinates → ℂ),
    admissibleBase h₀ → ThetaSpec.signalAt h₀ →
    ContDiffOn ℝ ∞ θ upper → InfinityExpansion h₀ θ → ThetaSpec.translatedExpansion θ →
    ∀ {moduli S} (D : ResidueData moduli S) (ξ ξ₀ : ResidueCharacter D)
      (k : NonzeroElement) (f : GoodIdeal S) (hw : rowElement k f ≠ 0)
      (L : Integer) (hL : L ≠ 0) (φ : Integer ⧸ principal L → ℂ),
      FixedSpec.Supported S L → level ∣ L → normalizedGenerator (elementIdeal L hL) = L →
      Factorizes D ξ ξ₀ k f (elementIdeal _ hw) →
      IsMask D ξ₀ k f (elementIdeal _ hw) h₀ L φ →
      ∀ s : DirichletHalfPlane,
        Summable (rightTerm D ξ k f s.val) ∧
        rowIntegral (F := elementIdeal L hL) (S := S) (w := rowElement k f)
            (elementIdeal _ hw) φ θ s.val =
          (Complex.I / 4) * (2 * (Real.pi : ℂ)) ^ (-2 * s.val) * gammaFactor s.val *
            star (angular (infinityFrequency h₀)) * (normSquared (infinityFrequency h₀) : ℂ) ^ (-s.val) *
              t0Value D ξ k f s

def derivativeConversionStatement : Prop :=
  ∀ (θ : Coordinates → ℂ), ContDiffOn ℝ ∞ θ upper →
    ∀ (g : Group), g.val 1 0 ≠ 0 → ∀ y > (0 : ℝ),
      let c := embedding (g.val 1 0)
      let z := embedding (g.val 0 0) / c
      dzBar θ z y =
        -((c * (y : ℂ)) ^ 2)⁻¹ *
          dz (θ ∘ integralAction g) (cuspPoint g) (1 / (normSquared c * y))

/-- The reflected Dirichlet series before applying the finite Fourier weight. -/
def leftTerm (g : Group) (d : Integer → ℂ) (s : ℂ) (h : NonzeroIndex) : ℂ :=
  d h.val * angular (cuspFrequency h.val) *
    phase (-(embedding h.val * embedding (g.val 1 1)) / (embedding level * embedding (g.val 1 0))) *
    (normSquared (cuspFrequency h.val) : ℂ) ^ (s - 1)

def leftStatement : Prop :=
  ∀ (θ : Coordinates → ℂ), ContDiffOn ℝ ∞ θ upper →
    ∀ (g : Group), g.val 1 0 ≠ 0 → ∀ (d : Integer → ℂ), CuspExpansion θ g d →
      ∀ s : ℂ, s.re < 0 →
        let c := embedding (g.val 1 0)
        let z := embedding (g.val 0 0) / c
        MellinConvergent (dzBar θ z) (2 * s) ∧ Summable (leftTerm g d s) ∧
        translateIntegral θ z s =
          -(Complex.I / 4) * (2 * (Real.pi : ℂ)) ^ (2 * s - 2) * gammaFactor (1 - s) *
            star (angular c) ^ 2 * (normSquared c : ℂ) ^ (1 - 2 * s) *
              ∑' h : NonzeroIndex, leftTerm g d s h

end
end LocalUniformity.Eisenstein.ZMellinSpec
