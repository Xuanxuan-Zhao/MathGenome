import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiProfileCount

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace YeChenII.TrRadialClearSpec

open DiskSpec HistorySpec LimitSpec RatdefsSpec HiRescaledSpec HiRadialDataSpec
open HiLogderSpec HiProfileSpec

/-- Truncated minimum of the scaled strict prefixes at a physical source
coordinate, with value one when the time or label set is empty. -/
def radialPrefixMinimum {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (h : RescaledHistory f u) (C : HistoryCriticalPoint f → S → S) (n : ℕ) (Z : ℂ) : ℝ :=
  sInf (insert 1 {r : ℝ | ∃ l c, h.startTime ≤ l ∧ l < (h.levels.history n).length ∧
    r = min 1 ‖scaledCriticalPrefix f (h.sourceChart n) l (C c) (h.units n c).val Z‖})

/-- Lemma 14.9, including the moving-source version used in the boundary test.
The constant depends on the direction and works for all fixed radii and all
sequences converging to the corresponding source point along the data filter. -/
def radialClearance_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u}
    (data : RadialData h) (C : HistoryCriticalPoint f → S → S),
    (IsPositiveRescaledHistory h ∨ IsSmallerRescaledHistory h) →
    IsRadialCriticalCoordinates C → HasRescaledRelationGap h data.domain →
    ∀ᵐ θ : ℝ ∂volume, ∃ ε : ℝ, 0 < ε ∧
      ∀ t ∈ Ico (0 : ℝ) 1, ∀ Z : ℕ → ℂ,
        Tendsto Z (freeFilter u) (𝓝 (data.sourcePoint θ t)) →
        ∃ m : ℝ, ε ≤ m ∧
          Tendsto (fun n => radialPrefixMinimum h C n (Z n)) (freeFilter u) (𝓝 m)

end YeChenII.TrRadialClearSpec
