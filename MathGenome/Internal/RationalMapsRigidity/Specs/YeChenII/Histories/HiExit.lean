import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiExitShift
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiSourceFill

open Filter Metric Set

namespace YeChenII.HiExitSpec

open DiskSpec HiRescaledSpec LimitSpec RatdefsSpec

/-- At a regular first exit, a sufficiently small disk has a simply connected
component containing the approaching tail. In the positive-scale case its
closed disk maps compactly inside the shifted target disk. -/
def rescaledExitNeighborhood_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u},
    (IsPositiveRescaledHistory h ∨ IsSmallerRescaledHistory h) →
    ∀ {U : Set ℂ} {H : ℂ → ℂ} {x y : ℂ} (p : Path x y),
      IsOpen U → HolomorphicOn U H →
      y ∈ frontier h.kernel → deriv H y ≠ 0 →
      (∀ t, p t ∈ U) →
      (∀ t : unitInterval, t < 1 → p t ∈ h.kernel) →
      EqOn h.F H (connectedComponentIn (h.kernel ∩ U) x) →
      ∀ (s : ℝ), (h.terminal = .positiveScale → 0 < s) →
        (h.terminal = .positiveScale → ∀ᶠ n in freeFilter u,
          h.terminalChart n '' disk (H y) s ⊆ (h.levels.history n).level 0) →
      ∃ r R : ℝ, 0 < r ∧ r < R ∧ disk y R ⊆ U ∧ UnivalentOn (disk y R) H ∧
        (h.terminal = .positiveScale →
          IsCompact (H '' closedBall y r) ∧ H '' closedBall y r ⊆ disk (H y) s) ∧
        ∃ t₀ : unitInterval, t₀ < 1 ∧
          let O := connectedComponentIn (disk y r ∩ h.kernel) (p t₀)
          (∀ t : unitInterval, t₀ ≤ t → t < 1 → p t ∈ O) ∧
          y ∈ closure O ∧ IsSimplyConnected O ∧ UnivalentOn O h.F ∧ EqOn h.F H O

/-- A univalent extension across the closed exit disk gives a uniform gap
for all positive-lag affine relations with both patches in the component. -/
def rescaledExitRelationGap_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u},
    (IsPositiveRescaledHistory h ∨ IsSmallerRescaledHistory h) →
    ∀ {O : Set ℂ} {H : ℂ → ℂ} {y : ℂ} {r R : ℝ},
      0 < r → r < R → IsDomain O → O ⊆ disk y r → O ⊆ h.kernel →
      UnivalentOn (disk y R) H → EqOn h.F H O → HasRescaledRelationGap h O

end YeChenII.HiExitSpec
