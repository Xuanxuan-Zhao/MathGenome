import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiProfile
import Mathlib.Data.Set.Card

open Set

noncomputable section

namespace YeChenII.HiProfileCountSpec

open DiskSpec RatdefsSpec HistorySpec LimitSpec HiRescaledSpec HiRadialDataSpec HiProfileSpec

variable {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u}

/-- A specified separation constant for the local relation gap on `O`. -/
def RadialRelationGap (h : RescaledHistory f u) (O : Set ℂ) (σ : ℝ) : Prop :=
  ∀ (j : RescaledLag h) (V : Set ℂ) (a : ℝ) (b : ℂ),
    IsPositiveRescaledLag j → a ≠ 0 → V ⊆ O →
    MapsTo (fun z : ℂ => (a : ℂ) * z + b) V O →
    IsRescaledLocalRelation j V (fun z => (a : ℂ) * z + b) →
    σ ≤ |a - 1| + ‖b‖

/-- Profiles are functions on the unit disk, independent of their extensions. -/
def radialProfiles (data : RadialData h)
    (C : HistoryCriticalPoint f → S → S) (c : HistoryCriticalPoint f) :
    Set (unitDisk → ℂ) :=
  {p | ∃ P : ℂ → ℂ, IsRadialProfile data C c P ∧ p = fun z : unitDisk => P z}

/-- Occurrences of a value in a bounded position region and a dyadic bin
for the derivative in the physical coordinate. -/
def radialProfileBin (data : RadialData h)
    (C : HistoryCriticalPoint f → S → S) (c : HistoryCriticalPoint f)
    (M : ℝ) (v : ℂ) (k : ℤ) : Set ((unitDisk → ℂ) × ℂ) :=
  {p | ∃ P : ℂ → ℂ, IsRadialProfile data C c P ∧ p.1 = (fun z : unitDisk => P z) ∧
    p.2 ∈ unitDisk ∧ P p.2 = v ∧ ‖data.parametrization p.2‖ ≤ M ∧
    (2 : ℝ) ^ k ≤ ‖radialProfileDerivative data P p.2‖ ∧
    ‖radialProfileDerivative data P p.2‖ < (2 : ℝ) ^ (k + 1)}

def radialProfileBin_bound_type : Prop :=
  ∀ (M σ : ℝ), 1 ≤ M → 0 < σ → ∃ N : ℕ,
    ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u}
      (data : RadialData h) (C : HistoryCriticalPoint f → S → S),
      (IsPositiveRescaledHistory h ∨ IsSmallerRescaledHistory h) →
      IsRadialCriticalCoordinates C → RadialRelationGap h data.domain σ →
      ∀ (c : HistoryCriticalPoint f) (v : ℂ), v ≠ 0 → ∀ k : ℤ,
        (radialProfileBin data C c M v k).encard ≤ (N : ℕ∞)

def radialProfiles_countable_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u}
    (data : RadialData h) (C : HistoryCriticalPoint f → S → S),
    (IsPositiveRescaledHistory h ∨ IsSmallerRescaledHistory h) →
    IsRadialCriticalCoordinates C → HasRescaledRelationGap h data.domain →
    ∀ c : HistoryCriticalPoint f, (radialProfiles data C c).Countable

end YeChenII.HiProfileCountSpec
