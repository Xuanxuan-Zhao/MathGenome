import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZTranslates
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZCoeff

open Set
open scoped ContDiff Topology

namespace LocalUniformity.Eisenstein.ThetaSpec

open Hyperbolic ZSeriesSpec ZQuotientSpec ZEnergySpec
open KubSpec (Group level reduce W)

noncomputable section

def trivial : Character := 1

def normalizingFactor (h₀ : Integer) : ℂ :=
  BesselSpec.B criticalParameter * ZRecursionSpec.d trivial h₀

abbrev normalizedResidueType := Integer → (Coordinates → ℂ) → Coordinates → ℂ

def normalizedResidue (h₀ : Integer) (r : Coordinates → ℂ) (p : Coordinates) : ℂ :=
  star (r p / normalizingFactor h₀)

abbrev coefficientType := Integer → Integer → ℂ

def coefficient (h₀ h : Integer) : ℂ :=
  star (ZRecursionSpec.d trivial h / ZRecursionSpec.d trivial h₀)

def infinityMode (h : Integer) (p : Coordinates) : ℂ :=
  (p 2 : ℂ) * BesselSpec.K (1 / 3) (4 * Real.pi * ‖embedding h / lambda‖ * p 2) *
    ZFourierSpec.characterAt h (horizontal p)

def evenStatement : Prop :=
  ∀ h : Integer, h ≠ 0 → ZRecursionSpec.d trivial (-h) = ZRecursionSpec.d trivial h

def signalAt (h₀ : Integer) : Prop :=
  ∀ (M : Finset (Ideal Integer)) (S : Set (Ideal Integer)) (N B : NonzeroIdeal),
    CoeffSpec.Good M S N → CoeffSpec.Squarefree N → CoeffSpec.Good M S B →
    coefficient h₀ (h₀ * normalizedGenerator N * normalizedGenerator B ^ 3) =
      (cubicSymbol N h₀)⁻¹ * normalizedGaussSum N 2 * (‖embedding (normalizedGenerator B)‖ : ℂ)

def translatedExpansion (θ : Coordinates → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ g : Group, ∃ (c : ℂ) (a : Integer → ℂ),
    ZTranslatesSpec.CoefficientBound C a ∧ ZTranslatesSpec.DerivativesSummable a ∧
    (∀ p ∈ upper, ∀ t : Integer,
      θ (integralAction g (translate (level * t) p)) = θ (integralAction g p)) ∧
    ∀ p ∈ upper, θ (integralAction g p) =
      c * (p 2 : ℂ) ^ (2 - criticalParameter) +
        ∑' h : ZTranslatesSpec.NonzeroIndex, a h.val * ZTranslatesSpec.mode h.val p

def congruenceLaw (θ : Coordinates → ℂ) : Prop :=
  ∀ (g g₀ : Group), Matrix.SpecialLinearGroup.map reduce g =
      Matrix.SpecialLinearGroup.map reduce g₀ →
    ∀ p ∈ upper, θ (integralAction g p) =
      star (W ![-g.val 1 0, g.val 0 0] / W ![-g₀.val 1 0, g₀.val 0 0]) *
        θ (integralAction g₀ p)

def constructionStatement : Prop :=
  ∃ (u : Integerˣ) (m : ℕ),
    let h₀ := (u : Integer) * ramifiedInteger ^ m
    h₀ ≠ 0 ∧ ZRecursionSpec.d trivial h₀ ≠ 0 ∧ normalizingFactor h₀ ≠ 0 ∧
    signalAt h₀ ∧
    ∀ (π : PrimaryPrime) (H : Subgroup Group),
      Geometry H (level * π.val) → ZContinuationSpec.CommonInvariance trivial π H →
      ∀ d : VolumeFrame H,
        ∃ (r : Coordinates → ℂ) (cInf : ℂ),
          ZTranslatesSpec.RepresentsResidue d trivial π r ∧ cInf ≠ 0 ∧
          ContDiffOn ℝ ∞ (normalizedResidue h₀ r) upper ∧
          (∀ p ∈ upper, Summable (fun h : ZTranslatesSpec.NonzeroIndex =>
              coefficient h₀ h.val * infinityMode h.val p) ∧
            normalizedResidue h₀ r p = cInf * (p 2 : ℂ) ^ (2 - criticalParameter) +
              ∑' h : ZTranslatesSpec.NonzeroIndex, coefficient h₀ h.val * infinityMode h.val p) ∧
          translatedExpansion (normalizedResidue h₀ r) ∧
          congruenceLaw (normalizedResidue h₀ r)

end

end LocalUniformity.Eisenstein.ThetaSpec
