import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZTranslatedPeriodTest

open MeasureTheory Set
open scoped ContDiff

namespace LocalUniformity.Eisenstein.ZTranslatedFourierRecoverySpec

open Hyperbolic ZQuotientSpec ZEnergySpec ZSeriesSpec ZContinuationSpec ZHeightTestSpec
open ZTranslatedPeriodTestSpec
open KubSpec (Group level upperShear)
open WeakSpec (HasResidue IsLocalContinuation)

noncomputable section

attribute [local instance] ZEnergySpec.orbitBorel

/-- Product testing on the level-R prism determines its local L² class. -/
def prismUniquenessStatement : Prop :=
  ∀ (a b : ℝ), 0 < a → a < b →
    ∀ (f₁ f₂ : Coordinates → ℂ),
      MemLp f₁ 2 (prismVolume translatedPeriodCell a b) →
      MemLp f₂ 2 (prismVolume translatedPeriodCell a b) →
      (∀ (h : Integer) (φ : ℝ → ℂ), HeightTest a b φ →
        heightPairing a b φ (squareCoefficient h f₁) =
          heightPairing a b φ (squareCoefficient h f₂)) →
      f₁ =ᵐ[prismVolume translatedPeriodCell a b] f₂

/-- The zero profile is included by taking h = 0 in the full series. -/
def modelSeries (A : Integer → ℝ → ℂ) (p : Coordinates) : ℂ :=
  ∑' h : Integer, A h (p 2) * phase (frequency h * horizontal p)

def modelSeriesType := (Integer → ℝ → ℂ) → Coordinates → ℂ

/-- The coefficient formula requires only the absolute summability at the
height being tested, which follows from normal convergence on compact prisms. -/
def modelCoefficientStatement : Prop :=
  ∀ (A : Integer → ℝ → ℂ) (y : ℝ), 0 < y →
    Summable (fun h => ‖A h y‖) →
    ∀ h : Integer, squareCoefficient h (modelSeries A) y = A h y

/-- Product-test agreement on every translate of the level-R prism identifies
the smooth models and gives a single representative on the orbit quotient. -/
def glueModelsStatement : Prop :=
  ∀ (ν : Character) (π : PrimaryPrime) (H : Subgroup Group),
    Geometry H (level * π.val) →
    ∀ (d : VolumeFrame H) (r₀ : OrbitSpace H → ℂ), RawResidue d ν π r₀ →
    ∀ (model : Group → Coordinates → ℂ),
      (∀ g, ContDiffOn ℝ ∞ (model g) upper) →
      (∀ (g : Group) (t : Integer) (p : Coordinates), p ∈ upper →
        model g (translate (level * t) p) = model g p) →
      (∀ (g : Group) (t : Integer) (a b : ℝ), 0 < a → a < b →
        ∀ (h : Integer) (φ : ℝ → ℂ), HeightTest a b φ →
          heightPairing a b φ
            (squareCoefficient h (r₀ ∘ translatedProjection H (g * upperShear (level * t)))) =
          heightPairing a b φ (squareCoefficient h (model g))) →
    (∀ γ ∈ H, ∀ p ∈ upper, model 1 (integralAction γ p) = model 1 p) ∧
    (∀ (g : Group) (p : Coordinates), p ∈ upper →
      model 1 (integralAction g p) = model g p) ∧
    ∃ r : OrbitSpace H → ℂ, r =ᵐ[d.measure] r₀ ∧
      (∀ p : Upper, r (project H p) = model 1 p.val) ∧
      ∀ χ : OrbitSpace H → ℂ, SmoothTest χ →
        (∃ F : ℂ → EnergySpace d, IsLocalContinuation ν π ![1, 0, 0] χ F) ∧
        ∀ F : ℂ → EnergySpace d, IsLocalContinuation ν π ![1, 0, 0] χ F →
          ∃ R : EnergySpace d, HasResidue F R ∧ Represents R (χ * r)

end

end LocalUniformity.Eisenstein.ZTranslatedFourierRecoverySpec
