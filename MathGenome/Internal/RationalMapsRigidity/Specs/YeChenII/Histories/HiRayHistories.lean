import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiRadialData
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiLogder

open Filter Set
open scoped Topology

noncomputable section

namespace YeChenII.HiRayHistoriesSpec

open DiskSpec (S sphericalDist disk)
open DynSpec (juliaSet)
open CoverdefsSpec (coveringRadius)
open RatdefsSpec (Rat ratIterate)
open HiRadialDataSpec HiRescaledSpec HistorySpec
open HiLogderSpec (scaledCriticalPrefix)
open LimitSpec (FreeUltrafilter freeFilter)

variable {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u}

/-- Moving-point radial clearance, the form of Lemma 14.9 used at the Julia
points selected in the proof of the boundary test. -/
def HasMovingRadialClearance (data : RadialData h) (θ : ℝ) (M : S → S → S) : Prop :=
  ∃ ε > 0, ∀ t ∈ Ico (0 : ℝ) 1, ∀ Z : ℕ → ℂ,
    Tendsto Z (freeFilter u) (𝓝 (data.sourcePoint θ t)) →
    ∀ᶠ n in freeFilter u, ∀ l, h.startTime ≤ l → l < (h.levels.history n).length →
      ∀ c : HistoryCriticalPoint f,
        ε ≤ min 1 ‖scaledCriticalPrefix f (h.sourceChart n) l (M c.val) (h.units n c).val (Z n)‖

abbrev HasMovingRadialClearance_type :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u},
    RadialData h → ℝ → (S → S → S) → Prop

/-- The unit source limit puts Julia points in each fixed source neighborhood
eventually, and hence gives a converging choice of Julia points. -/
def rayJuliaPoints_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} (h : RescaledHistory f u),
    HasRescaledHistory h → ∀ z : ℂ,
      ∃ Z : ℕ → ℂ, Tendsto Z (freeFilter u) (𝓝 z) ∧
        ∀ᶠ n in freeFilter u, h.sourceChart n (Z n) ∈ juliaSet f

/-- The histories extracted at fixed radial parameters. The same shift data
and clearance and radius constants are available for all parameters near one. -/
def rayClearHistories_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u}
    (data : RadialData h) (α θ : ℝ),
    (IsPositiveRescaledHistory h ∨ IsSmallerRescaledHistory h) →
    (h.terminal = .positiveScale → α < h.α₀) → IsBadRadialDirection data α θ →
    ∀ (M : S → S → S),
      (∀ c : HistoryCriticalPoint f,
        D12Complex.Mobius.IsMobiusTransformation (M c.val) ∧ M c.val c.val = DiskSpec.sphereFinite 0) →
      HasMovingRadialClearance data θ M →
      ∃ (v : ℂ) (a : ℝ) (j : ℕ → ℕ),
        Tendsto (fun t => h.F (data.sourcePoint θ t)) (𝓝[<] (1 : ℝ)) (𝓝 v) ∧
        (match h.terminal with
        | .positiveScale => 0 < a ∧ ∀ᶠ n in freeFilter u,
            (h.terminalChart n '' disk v a) ⊆ (h.levels.history n).level (j n) ∧
            MapsTo (ratIterate f (j n)) (h.terminalChart n '' disk v a)
              (h.terminalChart n '' disk 0 α) ∧
            ∀ c : HistoryCriticalPoint f, ∀ i : ℕ, 1 ≤ i →
              (i : ℕ∞) < shiftHistoryCutoffs (j n) (h.cutoffs n) c →
              ratIterate f i c.val ∉ h.terminalChart n '' disk v a
        | .smallerScale .. => j = fun _ => 0) ∧
        ∃ η ε lower upper : ℝ, 0 < η ∧ 0 < ε ∧ 0 < lower ∧ 0 < upper ∧
          ∃ t₀ ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ioo t₀ 1,
            ∃ Z : ℕ → ℂ, Tendsto Z (freeFilter u) (𝓝 (data.sourcePoint θ t)) ∧
              ∀ᶠ n in freeFilter u,
                let H := h.levels.history n
                let U := fun i => H.level (j n + i)
                let N := H.length
                h.startTime ≤ N ∧ h.sourceChart n (Z n) ∈ juliaSet f ∧
                ∃ H' : BackwardHistory f U (N - h.startTime),
                  (∀ i, H'.mark i = ratIterate f (N - i.val) (h.sourceChart n (Z n))) ∧
                  lower * h.r n ≤ historyRadius H' 0 ∧ historyRadius H' 0 ≤ upper * h.r n ∧
                  HasHistoryClearance H' η ε (shiftHistoryCutoffs (j n) (h.cutoffs n)) (h.units n)

end YeChenII.HiRayHistoriesSpec
