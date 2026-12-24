import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiRayWidth
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.RbBands

open Filter Set
open scoped Topology

noncomputable section

namespace YeChenII.HiRayBandsSpec

open DiskSpec (S disk sphericalDisk sphericalDist HolomorphicOn)
open RatdefsSpec (Rat ratIterate)
open HiRescaledSpec HiRadialDataSpec HiRayHistoriesSpec HiRayWidthSpec HiBandSpec HistorySpec
open LimitSpec (FreeUltrafilter freeFilter chartInverse)

variable {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u}

def rayTime (m : ℕ) : ℝ := 1 - (2 : ℝ)⁻¹ ^ m

def rayParameter (θ : ℝ) (t : ℝ) : ℂ :=
  (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

def tailScale (data : RadialData h) (θ : ℝ) (m : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ m * ‖deriv data.targetMap (rayParameter θ (rayTime m))‖

def goodTail (data : RadialData h) (θ C c : ℝ) (m : ℕ) : Prop :=
  let z := rayParameter θ (rayTime m)
  let s := tailScale data θ m
  0 < s ∧
    (∀ t ∈ Ico (rayTime m) 1,
      dist (data.targetMap (rayParameter θ t)) (data.targetMap z) ≤ C * s) ∧
    disk (data.targetMap z) (c * s) ⊆ data.targetMap '' disk z ((2 : ℝ)⁻¹ ^ m / 4)

/-- For a fixed bad ray satisfying the clearance and tail estimates, a fixed
tail index and a single radial parameter give positive-lag actual branches on
an ultrafilter-large set. The band indices and lags may vary with the data index.
The Euclidean half-disk has radius half the spherical test radius divided by
the terminal scale. -/
def rayReturningBands_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u}
    (data : RadialData h) (α θ : ℝ),
    (IsPositiveRescaledHistory h ∨ IsSmallerRescaledHistory h) →
    (h.terminal = .positiveScale → α < h.α₀) → IsBadRadialDirection data α θ →
    ∀ (M : S → S → S),
      (∀ c : HistoryCriticalPoint f,
        D12Complex.Mobius.IsMobiusTransformation (M c.val) ∧
          M c.val c.val = DiskSpec.sphereFinite 0) →
      HasMovingRadialClearance data θ M →
    ∀ C c : ℝ, 0 < C → 0 < c →
      Tendsto (tailScale data θ) atTop (𝓝 0) →
      (∀ b : ℕ, ∃ m ≥ b, goodTail data θ C c m) →
    ∃ κ₀ K₀ : ℝ, 0 < κ₀ ∧ 8 * (C + 1) < κ₀ * K₀ ∧
      ∀ ξ : ℝ, 0 < ξ → ξ < κ₀ →
      ∀ b : ℕ, ∃ m ≥ b, goodTail data θ C c m ∧
      ∃ t ∈ Ioo (rayTime m) 1, ∃ Z : ℕ → ℂ,
        Tendsto Z (freeFilter u) (𝓝 (data.sourcePoint θ t)) ∧
        ∀ᶠ n in freeFilter u,
          let N := (h.levels.history n).length
          let s := terminalScale h n
          let Q := h.terminalChart n
          let p := h.prefix 0 n (Z n)
          let Y := h.physicalPrefix 0 n (Z n)
          0 < s ∧ Q p = Y ∧
          ∃ (k j : ℕ) (e₀ : ℝ) (I : S → S),
            0 < j ∧ j ≤ N - h.startTime ∧
            let e := historyBandScale e₀ k
            let R := κ₀ * e / s
            let D := sphericalDisk Y (κ₀ * e)
            let V := disk p (3 * R / 4)
            let J := chartInverse univ Q ∘ I ∘ Q
            K₀ * tailScale data θ m ≤ e / s ∧ e / s < 2 * K₀ * tailScale data θ m ∧
            DiskSpec.SphereUnivalentOn D I ∧
            I Y = ratIterate f (N - j) (h.sourceChart n (Z n)) ∧
            EqOn (ratIterate f j ∘ I) id D ∧
            (∀ y ∈ D, sphericalDist (I y) y + sphericalDist (ratIterate f j y) y ≤ ξ * e) ∧
            MapsTo Q V D ∧ MapsTo (I ∘ Q) V (range Q) ∧ HolomorphicOn V J ∧
            (∀ w ∈ V, dist (J w) w ≤ 4 * ξ * K₀ * tailScale data θ m) ∧
            ∀ w ∈ disk p (R / 2), ‖deriv J w - 1‖ ≤ 16 * ξ / κ₀

end YeChenII.HiRayBandsSpec
