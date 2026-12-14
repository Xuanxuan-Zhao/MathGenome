import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZFourier

open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal

namespace LocalUniformity.Eisenstein.ZTranslatedPeriodTestSpec

open Hyperbolic ZQuotientSpec ZEnergySpec ZSeriesSpec ZContinuationSpec ZHeightTestSpec
open KubSpec (Group level)
open CuspSpec (coordinatesAt elementNorm)
open WeakSpec (HasResidue IsLocalContinuation)

noncomputable section

attribute [local instance] ZEnergySpec.orbitBorel

def squareCoordinates (y : ℝ) (t : ℝ × ℝ) : Coordinates :=
  coordinatesAt (embedding level * ((t.1 : ℂ) + (t.2 : ℂ) * omega)) y

def squareMeasure : Measure (ℝ × ℝ) :=
  volume.restrict (Ico 0 1 ×ˢ Ico 0 1)

def translatedPeriodCell : PeriodCell where
  origin := 0
  edge₁ := embedding level
  edge₂ := embedding level * omega
  independent := by
    have hR : level = (9 : Integer) := by decide
    rw [hR, map_ofNat, Complex.mul_im, Complex.mul_re]
    have hw := ZFourierSpec.infinityCell.independent
    change (1 : ℂ).re * omega.im - omega.re * (1 : ℂ).im ≠ 0 at hw
    simp only [Complex.one_re, Complex.one_im, one_mul, mul_zero, sub_zero] at hw
    norm_num [hw]

def frequency (h : Integer) : ℂ := embedding h / embedding level

def squareCoefficient (h : Integer) (f : Coordinates → ℂ) (y : ℝ) : ℂ :=
  ∫ t, f (squareCoordinates y t) * star (phase (frequency h * horizontal (squareCoordinates y t)))
    ∂squareMeasure

def prismMeasure (a b : ℝ) : Measure (ℝ × (ℝ × ℝ)) :=
  (volume.restrict (Icc a b)).prod squareMeasure

def prismCoordinates (p : ℝ × (ℝ × ℝ)) : Coordinates := squareCoordinates p.1 p.2

def prismCoordinatesMeasureStatement : Prop :=
  ∀ a b : ℝ, Measure.map prismCoordinates (prismMeasure a b) =
    (ENNReal.ofReal translatedPeriodCell.area)⁻¹ • prismVolume translatedPeriodCell a b

def prismFubiniStatement : Prop :=
  ∀ (a b : ℝ) (f : Coordinates → ℂ), Integrable f (prismVolume translatedPeriodCell a b) →
    (∫ y in Icc a b, ∫ t, f (squareCoordinates y t) ∂squareMeasure) =
      (∫ p, f p ∂prismVolume translatedPeriodCell a b) / (translatedPeriodCell.area : ℂ)

def translatedPrismPullbackStatement : Prop :=
  ∀ (H : Subgroup Group) (m : Integer), Geometry H m →
    ∀ (d : VolumeFrame H) (g : Group) (a b : ℝ), 0 < a → a < b →
      ∀ W : Set (OrbitSpace H), IsOpen W →
        translatedProjection H g '' prism translatedPeriodCell a b ⊆ W →
        let p := translatedProjection H g ∘ prismCoordinates
        QuasiMeasurePreserving p (prismMeasure a b) (d.measure.restrict W) ∧
          ∃ P : L2 (d.measure.restrict W) →L[ℂ] L2 (prismMeasure a b),
            ∀ f : L2 (d.measure.restrict W), P f =ᵐ[prismMeasure a b] fun t => f (p t)

def RawResidue {H : Subgroup Group} (d : VolumeFrame H)
    (ν : Character) (π : PrimaryPrime) (r₀ : OrbitSpace H → ℂ) : Prop :=
  ∀ χ : OrbitSpace H → ℂ, SmoothTest χ →
    (∃ F : ℂ → EnergySpace d, IsLocalContinuation ν π ![1, 0, 0] χ F) ∧
    ∀ F : ℂ → EnergySpace d, IsLocalContinuation ν π ![1, 0, 0] χ F →
      ∃ r : EnergySpace d, HasResidue F r ∧ Represents r (χ * r₀)

def rawResidueStatement : Prop :=
  ∀ (ν : Character) (π : PrimaryPrime) (H : Subgroup Group),
    Geometry H (level * π.val) → CommonInvariance ν π H →
    ∀ d : VolumeFrame H, ∃ r₀ : OrbitSpace H → ℂ, RawResidue d ν π r₀

def heightPairing (a b : ℝ) (φ f : ℝ → ℂ) : ℂ :=
  ∫ y in Icc a b, f y * φ y

def initialTest (ν : Character) (g : Group) (h : Integer)
    (a b : ℝ) (φ : ℝ → ℂ) (s : ℂ) : ℂ :=
  heightPairing a b φ (squareCoefficient h (fun p => E ν (integralAction g p) s))

def ExtendsTest (ν : Character) (g : Group) (h : Integer)
    (a b : ℝ) (φ : ℝ → ℂ) (M : ℂ → ℂ) : Prop :=
  MeromorphicOn M continuationDomain ∧
    ∀ s ∈ convergenceDomain, M =ᶠ[𝓝[≠] s] initialTest ν g h a b φ

def testedTranslatedResidueStatement : Prop :=
  ∀ (ν : Character) (π : PrimaryPrime) (H : Subgroup Group),
    Geometry H (level * π.val) →
    ∀ (d : VolumeFrame H) (r₀ : OrbitSpace H → ℂ), RawResidue d ν π r₀ →
    ∀ (g : Group) (a b : ℝ), 0 < a → a < b →
    ∀ (χ : OrbitSpace H → ℂ), SmoothTest χ →
      EqOn χ (fun _ => 1) (translatedProjection H g '' prism translatedPeriodCell a b) →
    ∀ (h : Integer) (φ : ℝ → ℂ), HeightTest a b φ →
    ∀ M : ℂ → ℂ, ExtendsTest ν g h a b φ M →
      HasResidue M (heightPairing a b φ
        (squareCoefficient h (r₀ ∘ translatedProjection H g)))

def planarFactor (h : Integer) (y : ℝ) (s : ℂ) : ℂ :=
  BesselSpec.B s * (normSquared (frequency h) : ℂ) ^ ((s - 1) / 2) *
    (y : ℂ) * BesselSpec.K (s - 1) (4 * Real.pi * ‖frequency h / lambda‖ * y)

def criticalProfile (h : Integer) (y : ℝ) : ℂ :=
  (y : ℂ) * BesselSpec.K (1 / 3) (4 * Real.pi * ‖frequency h / lambda‖ * y)

def zeroComparisonStatement : Prop :=
  ∀ (ν : Character) (g : Group) (a b : ℝ), 0 < a → a < b →
    ∀ (φ : ℝ → ℂ), HeightTest a b φ →
    ∀ N : ℂ → ℂ, CuspSpec.IsMeanNumerator (CuspSpec.average ν .base g 1) N →
      ∃ M, ExtendsTest ν g 0 a b φ M ∧ HasResidue M
        (heightPairing a b φ (fun y => N criticalParameter * (y : ℂ) ^ (2 - criticalParameter)))

def nonzeroComparisonStatement : Prop :=
  ∀ (ν : Character) (g : Group) (h : Integer), h ≠ 0 →
    ∀ (a b : ℝ), 0 < a → a < b → ∀ (φ : ℝ → ℂ), HeightTest a b φ →
    ∀ (D₀ D : ℂ → ℂ) (A : ℂ),
      ZFourierSpec.ContinuesDirichlet (fun s => (elementNorm h : ℂ) ^ (1 / 6 : ℂ) * D₀ s) D A →
      (∀ s ∈ convergenceDomain, ∀ y > (0 : ℝ),
        squareCoefficient h (fun p => E ν (integralAction g p) s) y = planarFactor h y s * D₀ s) →
      ∃ M, ExtendsTest ν g h a b φ M ∧ HasResidue M
        (heightPairing a b φ (fun y =>
          BesselSpec.B criticalParameter * (elementNorm level : ℂ) ^ (-(1 / 6 : ℂ)) *
            A * criticalProfile h y))

/-- The weak continuation supplies the pole bound for any meromorphic extension
of the normalized scalar factor. -/
def normalizedDirichletResidueStatement : Prop :=
  ∀ (ν : Character) (_π : PrimaryPrime) (g : Group) (h : Integer), h ≠ 0 →
    ∀ D₀ D : ℂ → ℂ, MeromorphicOn D continuationDomain →
      EqOn D (fun s => (elementNorm h : ℂ) ^ (1 / 6 : ℂ) * D₀ s) convergenceDomain →
      (∀ s ∈ convergenceDomain, ∀ y > (0 : ℝ),
        squareCoefficient h (fun p => E ν (integralAction g p) s) y = planarFactor h y s * D₀ s) →
      ∃ A, ZFourierSpec.ContinuesDirichlet (fun s => (elementNorm h : ℂ) ^ (1 / 6 : ℂ) * D₀ s) D A

def nonzeroMeromorphicComparisonStatement : Prop :=
  ∀ (ν : Character) (_π : PrimaryPrime) (g : Group) (h : Integer), h ≠ 0 →
    ∀ D₀ D : ℂ → ℂ, MeromorphicOn D continuationDomain →
      EqOn D (fun s => (elementNorm h : ℂ) ^ (1 / 6 : ℂ) * D₀ s) convergenceDomain →
      (∀ s ∈ convergenceDomain, ∀ y > (0 : ℝ),
        squareCoefficient h (fun p => E ν (integralAction g p) s) y = planarFactor h y s * D₀ s) →
      ∃ A, HasResidue D A ∧
        ∀ (a b : ℝ), 0 < a → a < b → ∀ (φ : ℝ → ℂ), HeightTest a b φ →
          ∃ M, ExtendsTest ν g h a b φ M ∧ HasResidue M
            (heightPairing a b φ (fun y =>
              BesselSpec.B criticalParameter * (elementNorm level : ℂ) ^ (-(1 / 6 : ℂ)) *
                A * criticalProfile h y))

abbrev squareCoordinatesType := ℝ → ℝ × ℝ → Coordinates

abbrev squareMeasureType := Measure (ℝ × ℝ)

abbrev translatedPeriodCellType := PeriodCell

abbrev frequencyType := Integer → ℂ

abbrev squareCoefficientType := Integer → (Coordinates → ℂ) → ℝ → ℂ

abbrev prismMeasureType := ℝ → ℝ → Measure (ℝ × (ℝ × ℝ))

abbrev prismCoordinatesType := ℝ × (ℝ × ℝ) → Coordinates

abbrev RawResidueType := ∀ {H : Subgroup Group}, VolumeFrame H → Character → PrimaryPrime → (OrbitSpace H → ℂ) → Prop

abbrev heightPairingType := ℝ → ℝ → (ℝ → ℂ) → (ℝ → ℂ) → ℂ

abbrev initialTestType := Character → Group → Integer → ℝ → ℝ → (ℝ → ℂ) → ℂ → ℂ

abbrev ExtendsTestType := Character → Group → Integer → ℝ → ℝ → (ℝ → ℂ) → (ℂ → ℂ) → Prop

abbrev planarFactorType := Integer → ℝ → ℂ → ℂ

abbrev criticalProfileType := Integer → ℝ → ℂ

end

end LocalUniformity.Eisenstein.ZTranslatedPeriodTestSpec
