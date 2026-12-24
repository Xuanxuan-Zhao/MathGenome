import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiProfileCount
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Set MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace YeChenII.HiProfileAreaSpec

open DiskSpec RatdefsSpec HistorySpec LimitSpec HiRescaledSpec HiRadialDataSpec
open HiProfileSpec HiProfileCountSpec

variable {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u}

abbrev ProfileIndex (data : RadialData h) (C : HistoryCriticalPoint f → S → S) :=
  Σ c : HistoryCriticalPoint f, radialProfiles data C c

/-- A total extension witnessing membership in the set of disk profiles. -/
def profileRepresentative {data : RadialData h} {C : HistoryCriticalPoint f → S → S}
    (p : ProfileIndex data C) : ℂ → ℂ :=
  Classical.choose p.2.property

/-- The region on which the profile contributes to the area estimate. -/
def radialProfileGoodSet (U P : ℂ → ℂ) (M β : ℝ) : Set ℂ :=
  {z ∈ unitDisk | ‖U z‖ ≤ M ∧ ‖P z‖ < β ∧ 1 ≤ ‖deriv P z / P z‖}

def radialBoundaryWeight (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (1 - ‖z‖))

def radialLogDenominator (β r : ℝ) : ℝ :=
  (1 + max 0 (Real.log (β / r))) ^ 2

/-- The squared function in the source, using nonnegative extended values for the sum. -/
def radialProfileEnergy (data : RadialData h) (C : HistoryCriticalPoint f → S → S)
    (M β : ℝ) (z : ℂ) : ℝ≥0∞ :=
  ∑' p : ProfileIndex data C,
    let P := profileRepresentative p
    (radialProfileGoodSet data.parametrization P M β).indicator
      (fun w => ENNReal.ofReal (‖deriv P w / P w‖ ^ 2 / radialLogDenominator β ‖P w‖)) z

/-- Each profile contributes the weight of its unique preimage when it lies in the good set. -/
def radialProfileMultiplicity (data : RadialData h) (C : HistoryCriticalPoint f → S → S)
    (M β : ℝ) (v : ℂ) : ℝ≥0∞ :=
  ∑' p : ProfileIndex data C,
    let P := profileRepresentative p
    let E := radialProfileGoodSet data.parametrization P M β
    (P '' E).indicator (fun w => radialBoundaryWeight (Function.invFunOn P unitDisk w)) v

def radialProfileDyadicRange_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u}
    (data : RadialData h),
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ (C : HistoryCriticalPoint f → S → S),
        (IsPositiveRescaledHistory h ∨ IsSmallerRescaledHistory h) →
        IsRadialCriticalCoordinates C →
        ∀ c (P : ℂ → ℂ), IsRadialProfile data C c P →
        ∀ (M β : ℝ) (z : ℂ), z ∈ radialProfileGoodSet data.parametrization P M β →
          a * (1 - ‖z‖) ^ 3 ≤ ‖radialProfileDerivative data P z‖ ∧
          ‖radialProfileDerivative data P z‖ ≤ b * (1 - ‖z‖) ^ (-2 : ℤ)

def radialProfileMultiplicity_bound_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u}
    (data : RadialData h) (C : HistoryCriticalPoint f → S → S),
    (IsPositiveRescaledHistory h ∨ IsSmallerRescaledHistory h) →
    IsRadialCriticalCoordinates C →
    ∀ (M σ : ℝ), 1 ≤ M → 0 < σ → RadialRelationGap h data.domain σ →
      ∃ K : ℝ≥0, ∀ (β : ℝ) (v : ℂ), v ≠ 0 →
        radialProfileMultiplicity data C M β v ≤ (K : ℝ≥0∞)

def radialProfileArea_bound_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u}
    (data : RadialData h) (C : HistoryCriticalPoint f → S → S),
    (IsPositiveRescaledHistory h ∨ IsSmallerRescaledHistory h) →
    IsRadialCriticalCoordinates C →
    ∀ (M σ : ℝ), 1 ≤ M → 0 < σ → RadialRelationGap h data.domain σ →
    ∃ K : ℝ≥0, ∀ β : ℝ, 0 < β →
      let J := ∫⁻ r in Ioo (0 : ℝ) β,
        ENNReal.ofReal (1 / (r * (1 + Real.log (β / r)) ^ 2))
      (∫⁻ z in unitDisk, radialProfileEnergy data C M β z * radialBoundaryWeight z ∂planeArea)
        ≤ (K : ℝ≥0∞) * J ∧ J < ⊤


abbrev radialProfileGoodSet_type := (ℂ → ℂ) → (ℂ → ℂ) → ℝ → ℝ → Set ℂ
abbrev radialBoundaryWeight_type := ℂ → ℝ≥0∞
abbrev radialLogDenominator_type := ℝ → ℝ → ℝ
abbrev radialProfileEnergy_type :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u},
    RadialData h → (HistoryCriticalPoint f → S → S) → ℝ → ℝ → ℂ → ℝ≥0∞
abbrev radialProfileMultiplicity_type := radialProfileEnergy_type

end YeChenII.HiProfileAreaSpec
