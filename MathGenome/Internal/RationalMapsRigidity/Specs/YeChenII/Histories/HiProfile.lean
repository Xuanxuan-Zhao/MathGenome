import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiRadialData
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiLogder
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiRegularSource
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiPrefix
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.Relation

open Filter Set Metric

noncomputable section

namespace YeChenII.HiProfileSpec

open DiskSpec RatdefsSpec HistorySpec LimitSpec HiRescaledSpec HiRadialDataSpec HiLogderSpec
open D12Complex.Mobius (IsMobiusTransformation)

variable {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u}

def IsRadialCriticalCoordinates_type :=
  ∀ {d : ℕ} {f : Rat d}, (HistoryCriticalPoint f → S → S) → Prop

/-- A fixed coordinate at each label, with pole at a different critical point. -/
def IsRadialCriticalCoordinates {d : ℕ} {f : Rat d}
    (M : HistoryCriticalPoint f → S → S) : Prop :=
  ∀ c, ∃ p : HistoryCriticalPoint f, p ≠ c ∧
    IsMobiusTransformation (M c) ∧ M c c.val = sphereFinite 0 ∧ M c p.val = sphereInfty

def radialCriticalPrefix_type (_ : RadialData h) :=
  (HistoryCriticalPoint f → S → S) → ℕ → ℕ → HistoryCriticalPoint f → ℂ → ℂ

def radialCriticalPrefix (data : RadialData h) : radialCriticalPrefix_type data :=
  fun M n l c z =>
    scaledCriticalPrefix f (h.sourceChart n) l (M c) (h.units n c).val
      (data.parametrization z)

def radialCriticalPrefixDomain_type (_ : RadialData h) :=
  (HistoryCriticalPoint f → S → S) → ℕ → ℕ → HistoryCriticalPoint f → Set ℂ

def radialCriticalPrefixDomain (data : RadialData h) : radialCriticalPrefixDomain_type data :=
  fun M n l c => {z ∈ unitDisk |
    let v := M c (ratIterate f l (h.sourceChart n (data.parametrization z)))
    v ≠ sphereInfty ∧ v ≠ sphereFinite 0}

def IsRadialPastTime_type (_ : RescaledHistory f u) := (ℕ → ℕ) → Prop

def IsRadialPastTime (h : RescaledHistory f u) : IsRadialPastTime_type h :=
  fun l => ∀ᶠ n in freeFilter u,
    h.startTime ≤ l n ∧ l n < (h.levels.history n).length

def HasRadialFiniteLimit_type (_ : RadialData h) :=
  (HistoryCriticalPoint f → S → S) → HistoryCriticalPoint f → (ℕ → ℕ) → (ℂ → ℂ) → Prop

def HasRadialFiniteLimit (data : RadialData h) : HasRadialFiniteLimit_type data :=
  fun M c l P =>
    TendstoLocallyUniformlyOn (freeFilter u) dist
      (fun n => radialCriticalPrefixDomain data M n (l n) c)
      (fun n => radialCriticalPrefix data M n (l n) c) unitDisk P

def IsRadialProfile_type (_ : RadialData h) :=
  (HistoryCriticalPoint f → S → S) → HistoryCriticalPoint f → (ℂ → ℂ) → Prop

/-- Agreement on the unit disk identifies representatives of the same profile. -/
def IsRadialProfile (data : RadialData h) : IsRadialProfile_type data :=
  fun M c P => (∃ z ∈ unitDisk, ∃ w ∈ unitDisk, P z ≠ P w) ∧
    ∃ l, IsRadialPastTime h l ∧ HasRadialFiniteLimit data M c l P

def radialProfileDerivative_type (_ : RadialData h) := (ℂ → ℂ) → ℂ → ℂ

def radialProfileDerivative (data : RadialData h) : radialProfileDerivative_type data :=
  fun P z => deriv P z / (P z * deriv data.parametrization z)

abbrev radialCriticalPrefix_binding_type :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u} (data : RadialData h),
    radialCriticalPrefix_type data

abbrev radialCriticalPrefixDomain_binding_type :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u} (data : RadialData h),
    radialCriticalPrefixDomain_type data

abbrev IsRadialPastTime_binding_type :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} (h : RescaledHistory f u),
    IsRadialPastTime_type h

abbrev HasRadialFiniteLimit_binding_type :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u} (data : RadialData h),
    HasRadialFiniteLimit_type data

abbrev IsRadialProfile_binding_type :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u} (data : RadialData h),
    IsRadialProfile_type data

abbrev radialProfileDerivative_binding_type :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u} (data : RadialData h),
    radialProfileDerivative_type data

def radialCriticalPrefix_halfDisk_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u}
    (data : RadialData h) (M : HistoryCriticalPoint f → S → S),
    (IsPositiveRescaledHistory h ∨ IsSmallerRescaledHistory h) →
    IsRadialCriticalCoordinates M →
    ∃ β : ℝ, 0 < β ∧ β < 1 / 2 ∧
      ∀ᶠ n in freeFilter u, ∀ l, h.startTime ≤ l → l < (h.levels.history n).length →
        ∀ c z, z ∈ closedBall (0 : ℂ) (1 / 2) →
          z ∈ radialCriticalPrefixDomain data M n l c ∧
          2 * β ≤ ‖radialCriticalPrefix data M n l c z‖

def radialCriticalPrefix_limit_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u}
    (data : RadialData h) (M : HistoryCriticalPoint f → S → S),
    (IsPositiveRescaledHistory h ∨ IsSmallerRescaledHistory h) →
    IsRadialCriticalCoordinates M →
    ∀ c l, IsRadialPastTime h l →
      TendstoLocallyUniformlyOn (freeFilter u) sphericalDist
        (fun n => radialCriticalPrefixDomain data M n (l n) c)
        (fun n z => sphereFinite (radialCriticalPrefix data M n (l n) c z))
        unitDisk (fun _ => sphereInfty) ∨
      ∃ P, HasRadialFiniteLimit data M c l P ∧ HolomorphicOn unitDisk P ∧
        (∀ z ∈ unitDisk, P z ≠ 0) ∧
        (InjOn P unitDisk ∨ ∃ v : ℂ, EqOn P (fun _ => v) unitDisk)

/-- Distinct profiles force an eventual strict order of their representing times. -/
def radialProfile_times_order_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u}
    (data : RadialData h) (M : HistoryCriticalPoint f → S → S)
    (c : HistoryCriticalPoint f) (l l' : ℕ → ℕ) (P Q : ℂ → ℂ),
      HasRadialFiniteLimit data M c l P → HasRadialFiniteLimit data M c l' Q →
      ¬ EqOn P Q unitDisk →
      (∀ᶠ n in freeFilter u, l n < l' n) ∨ (∀ᶠ n in freeFilter u, l' n < l n)

def radialProfile_overlap_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u}
    (data : RadialData h) (M : HistoryCriticalPoint f → S → S),
    (IsPositiveRescaledHistory h ∨ IsSmallerRescaledHistory h) →
    IsRadialCriticalCoordinates M →
    ∀ (c : HistoryCriticalPoint f) (l l' : ℕ → ℕ) (P Q : ℂ → ℂ),
      IsRadialPastTime h l → IsRadialPastTime h l' →
      HasRadialFiniteLimit data M c l P → HasRadialFiniteLimit data M c l' Q →
      (∃ x ∈ unitDisk, ∃ y ∈ unitDisk, P x ≠ P y) →
      (∃ x ∈ unitDisk, ∃ y ∈ unitDisk, Q x ≠ Q y) →
      ¬ EqOn P Q unitDisk → (∀ᶠ n in freeFilter u, l n < l' n) →
      ∀ z ∈ unitDisk, ∀ w ∈ unitDisk, P z = Q w →
        ∃ (k : RescaledLagSequence h) (V : Set ℂ) (a : ℝ) (b : ℂ),
          (∀ᶠ n in freeFilter u, k.val n = l' n - l n) ∧
          let j : RescaledLag h := Quotient.mk _ k
          IsPositiveRescaledLag j ∧ data.parametrization z ∈ V ∧ V ⊆ data.domain ∧
          MapsTo (fun x : ℂ => (a : ℂ) * x + b) V data.domain ∧
          IsRescaledLocalRelation j V (fun x => (a : ℂ) * x + b) ∧
          (a : ℂ) * data.parametrization z + b = data.parametrization w ∧
          a ≠ 0 ∧ (a : ℂ) = radialProfileDerivative data P z / radialProfileDerivative data Q w

end YeChenII.HiProfileSpec
