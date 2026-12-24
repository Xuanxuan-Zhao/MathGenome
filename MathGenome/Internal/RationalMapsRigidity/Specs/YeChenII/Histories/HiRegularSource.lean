import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiPatches

open Set Filter

namespace YeChenII.HiRegularSourceSpec

open DiskSpec HiRescaledSpec HiPatchesSpec HistorySpec LimitSpec RatdefsSpec

/-- The past clearance propagates to every compact subset of the regular
source, with one positive constant and one eventual set for all times and
critical labels. -/
def rescaledPastClearanceOnCompacts_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u},
    (IsPositiveRescaledHistory h ∨ IsSmallerRescaledHistory h) →
    ∀ K : Set ℂ, IsCompact K → K ⊆ regularSource h →
      ∃ γ : ℝ, 0 < γ ∧
        ∀ᶠ n in freeFilter u, ∀ z ∈ K, ∀ l : ℕ,
          h.startTime ≤ l → l < (h.levels.history n).length →
          ∀ c : HistoryCriticalPoint f,
            γ * (h.units n c).val ≤ sphericalDist (ratIterate f l (h.sourceChart n z)) c.val

end YeChenII.HiRegularSourceSpec
