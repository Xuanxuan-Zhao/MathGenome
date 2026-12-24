import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtShift
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Koebe

open Filter Set
open scoped Topology

noncomputable section

namespace YeChenII.RtLargestSpec

open DiskSpec (sphereInfty unitDisk UnivalentOn)
open DegreeDefsSpec (criticalSet)
open RatdefsSpec (Rat)
open RtRadiusDefSpec (iterateUnivalenceRadius)
open RtShiftSpec (SmallReturnShift largestDiskReturn smallReturnAffineDomain)
open LimitSpec (FreeUltrafilter freeFilter ScaleIsBigO)

variable {d : ℕ} (f : Rat d) (hd : 2 ≤ d)
  (hi : sphereInfty ∈ criticalSet univ f.val)
  (x ℓ : ℕ → ℂ) (h : ℕ → ℕ) (η : ℕ → ℝ) (v : ℂ)

local notation "R[" hh "]" => fun n => iterateUnivalenceRadius f (h n) hd hi (hh n) (x n)
local notation "H[" hh "]" => fun n => largestDiskReturn f (h n) hd hi (hh n) (x n)

local notation "Shift" => SmallReturnShift
local notation "LocConv" => LimitSpec.TendstoLocallyUniformlyOn

/-- The maximal univalent disk grows in the small-shift units, is bounded in the
fixed affine coordinate, and its normalized return has the claimed center data. -/
def largestDiskScaleProp : Prop :=
  ∀ (l : Filter ℕ) (hh : ∀ n, 1 ≤ h n), Shift l f x ℓ h η v →
    Tendsto (fun n => R[hh] n / ‖ℓ n‖) l atTop ∧
    ScaleIsBigO l R[hh] (fun _ => 1) ∧
    (∀ᶠ n in l, 0 < R[hh] n ∧ UnivalentOn unitDisk (H[hh] n)) ∧
    Tendsto (fun n => H[hh] n 0) l (𝓝 0) ∧
    Tendsto (fun n => deriv (H[hh] n) 0) l (𝓝 1)

/-- Ordinary compact selection of the normalized returns. -/
def largestDiskSubsequenceProp : Prop :=
  ∀ hh : ∀ n, 1 ≤ h n, Shift atTop f x ℓ h η v →
    ∃ (s : ℕ → ℕ) (g : ℂ → ℂ), StrictMono s ∧ KoebeSpec.NormalizedUnivalent g ∧
      LocConv atTop dist
        (fun n => smallReturnAffineDomain f (h (s n)) (x (s n)) (R[hh] (s n) : ℂ))
        (H[hh] ∘ s) unitDisk g

/-- Compact selection when working along a fixed free ultrafilter. -/
def largestDiskUltralimitProp : Prop :=
  ∀ (u : FreeUltrafilter) (hh : ∀ n, 1 ≤ h n), Shift (freeFilter u) f x ℓ h η v →
    ∃ g : ℂ → ℂ, KoebeSpec.NormalizedUnivalent g ∧
      LocConv (freeFilter u) dist
        (fun n => smallReturnAffineDomain f (h n) (x n) (R[hh] n : ℂ))
        H[hh] unitDisk g

/-- Convergence to the identity in the largest disks forces the return times
to escape every bounded range, including along a selected subsequence. -/
def largestDiskIdentityTimeProp : Prop :=
  ∀ (l : Filter ℕ) (hh : ∀ n, 1 ≤ h n), Shift l f x ℓ h η v →
    LocConv l dist (fun n => smallReturnAffineDomain f (h n) (x n) (R[hh] n : ℂ))
      H[hh] unitDisk id →
    Tendsto h l atTop

section BindingTypes

def largestDiskScale_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (hd : 2 ≤ d)
    (hi : sphereInfty ∈ criticalSet univ f.val)
    (x ℓ : ℕ → ℂ) (h : ℕ → ℕ) (η : ℕ → ℝ) (v : ℂ),
    largestDiskScaleProp f hd hi x ℓ h η v

def largestDiskSubsequence_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (hd : 2 ≤ d)
    (hi : sphereInfty ∈ criticalSet univ f.val)
    (x ℓ : ℕ → ℂ) (h : ℕ → ℕ) (η : ℕ → ℝ) (v : ℂ),
    largestDiskSubsequenceProp f hd hi x ℓ h η v

def largestDiskUltralimit_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (hd : 2 ≤ d)
    (hi : sphereInfty ∈ criticalSet univ f.val)
    (x ℓ : ℕ → ℂ) (h : ℕ → ℕ) (η : ℕ → ℝ) (v : ℂ),
    largestDiskUltralimitProp f hd hi x ℓ h η v

def largestDiskIdentityTime_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (hd : 2 ≤ d)
    (hi : sphereInfty ∈ criticalSet univ f.val)
    (x ℓ : ℕ → ℂ) (h : ℕ → ℕ) (η : ℕ → ℝ) (v : ℂ),
    largestDiskIdentityTimeProp f hd hi x ℓ h η v

end BindingTypes

end YeChenII.RtLargestSpec
