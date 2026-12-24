import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiRayHistories

open Filter Set
open scoped Topology

noncomputable section

namespace YeChenII.HiRayWidthSpec

open DiskSpec (S sphereSphericalDeriv)
open CoverdefsSpec (coveringRadius planeCoveringRadius)
open HiRescaledSpec HiRadialDataSpec HiLevelSequenceSpec HistorySpec
open LimitSpec (FreeUltrafilter freeFilter)
open RatdefsSpec (Rat ratIterate)

variable {d : ℕ} {f : Rat d} {u : FreeUltrafilter}

/-- The scale of the actual terminal chart. -/
def terminalScale (h : RescaledHistory f u) : ℕ → ℝ :=
  match h.terminal with
  | .positiveScale => h.r
  | .smallerScale _ _ _ s _ => s

/-- The old full width evaluated at a displaced source point, before changing
the levels or deleting the first arrow. -/
def fullWidth (h : RescaledHistory f u) (n : ℕ) (z : ℂ) : ℝ :=
  let H := h.levels.history n
  let x := h.sourceChart n z
  coveringRadius (H.level H.length) x * sphereSphericalDeriv (ratIterate f H.length) x

/-- The normalized width of the first arrow, at a displaced source point. -/
def firstArrowRatio (h : RescaledHistory f u) (n : ℕ) (z : ℂ) : ℝ :=
  let H := h.levels.history n
  let x := h.sourceChart n z
  coveringRadius (H.level H.length) x * sphereSphericalDeriv f.val x /
    coveringRadius (H.level (H.length - 1)) (f.val x)

/-- The full width has the exact physical-chart formula and converges at
moving points of the kernel in both terminal scale settings. -/
def rayFullWidthLimit_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} (h : RescaledHistory f u),
    (IsPositiveRescaledHistory h ∨ IsSmallerRescaledHistory h) →
    ∀ {z : ℂ}, z ∈ h.kernel → ∀ Z : ℕ → ℂ,
      Tendsto Z (freeFilter u) (𝓝 z) →
      (∀ᶠ n in freeFilter u,
        let H := h.levels.history n
        let s := terminalScale h n
        let ρ := h.sourceScale n
        let P := h.prefix 0 n
        fullWidth h n (Z n) / s =
          coveringRadius (H.level H.length) (h.sourceChart n (Z n)) / ρ *
          ((1 + ρ ^ 2 * ‖Z n‖ ^ 2) / (1 + s ^ 2 * ‖P (Z n)‖ ^ 2)) *
          ‖deriv P (Z n)‖) ∧
      Tendsto (fun n => fullWidth h n (Z n) / terminalScale h n) (freeFilter u)
        (𝓝 (planeCoveringRadius h.kernel z * ‖deriv h.F z‖))

/-- Uniformity in the fixed radial parameter is outside the data limit. The
eventual bound for every positive error expresses the upper limit inequality. -/
def rayHistoryWidth_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u}
    (data : RadialData h) (α θ : ℝ),
    (IsPositiveRescaledHistory h ∨ IsSmallerRescaledHistory h) →
    IsBadRadialDirection data α θ →
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧ ∃ t₀ ∈ Ico (0 : ℝ) 1,
      ∀ t ∈ Ioo t₀ 1, ∀ Z : ℕ → ℂ,
        Tendsto Z (freeFilter u) (𝓝 (data.sourcePoint θ t)) →
        ∀ j : ℕ → ℕ,
          (match h.terminal with
          | .positiveScale => True
          | .smallerScale .. => j = fun _ => 0) →
          ∀ ε > 0, ∀ᶠ n in freeFilter u,
            let H := h.levels.history n
            let N := H.length
            let U := fun i => H.level (j n + i)
            (h.startTime = 1 → β ≤ firstArrowRatio h n (Z n)) ∧
            ∀ H' : BackwardHistory f U (N - h.startTime),
              (∀ i, H'.mark i = ratIterate f (N - i.val) (h.sourceChart n (Z n))) →
              historyWidth H' ⟨N - h.startTime, Nat.lt_succ_self _⟩ / terminalScale h n ≤
                C * (planeCoveringRadius h.kernel (data.sourcePoint θ t) *
                  ‖deriv h.F (data.sourcePoint θ t)‖) + ε

end YeChenII.HiRayWidthSpec
