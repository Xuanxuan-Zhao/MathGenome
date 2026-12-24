import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiTargetDefs

open Filter
open scoped Topology

namespace YeChenII.HiTargetMarginSpec

open D12Complex (SphereCoordinate)
open DiskSpec (S A UnitPhase disk sphericalDist)
open CoverdefsSpec (coveringRadius)
open HiLevelSequenceSpec (LevelHistorySequence HasTransferCutoffs)
open HiTargetDefsSpec (HasTransferTarget HasEarlyCriticalDiskExclusion)
open HistorySpec
open LimitSpec (FreeUltrafilter freeFilter)
open RatdefsSpec (Rat ratIterate)

/-- An interior limiting coordinate gives a uniform early margin at all
positive times strictly below the corresponding cutoff. -/
def transferTargetMargin_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} (data : LevelHistorySequence f u)
    (coord : SphereCoordinate) (phase : UnitPhase) (q : S)
    (r : ℕ → ℝ) (α₀ : ℝ) (m : ℕ → HistoryCutoffs f)
    (y : ℕ → S) (z : ℕ → ℂ) (ζ : ℂ),
    HasTransferTarget data coord phase q r α₀ →
    HasEarlyCriticalDiskExclusion u m (fun n => A coord phase q (r n)) α₀ →
    (∀ᶠ n in freeFilter u, A coord phase q (r n) (z n) = y n) →
    Tendsto z (freeFilter u) (𝓝 ζ) → ζ ∈ disk 0 α₀ →
    ∃ lower upper η : ℝ, 0 < lower ∧ 0 < upper ∧ 0 < η ∧
      ∀ᶠ n in freeFilter u,
        0 < r n ∧ y n ∈ (data.history n).level 0 ∧
        lower * r n ≤ coveringRadius ((data.history n).level 0) (y n) ∧
        coveringRadius ((data.history n).level 0) (y n) ≤ upper * r n ∧
        ∀ (c : HistoryCriticalPoint f) (i : ℕ), 1 ≤ i → (i : ℕ∞) < m n c →
          η * r n ≤ sphericalDist (ratIterate f i c.val) (y n)

/-- The early margin and the finite-cutoff radius bounds give history clearance
and a positive final width for histories landing at the given point. The
length can vary and can be zero. -/
def transferTargetHistoryClearance_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} (data : LevelHistorySequence f u)
    (coord : SphereCoordinate) (phase : UnitPhase) (q : S)
    (r : ℕ → ℝ) (α₀ : ℝ) (m : ℕ → HistoryCutoffs f) (s : ℕ → HistoryUnits f)
    (y : ℕ → S) (z : ℕ → ℂ) (ζ : ℂ),
    HasTransferTarget data coord phase q r α₀ →
    HasTransferCutoffs data m s →
    HasEarlyCriticalDiskExclusion u m (fun n => A coord phase q (r n)) α₀ →
    (∀ᶠ n in freeFilter u, A coord phase q (r n) (z n) = y n) →
    Tendsto z (freeFilter u) (𝓝 ζ) → ζ ∈ disk 0 α₀ →
    ∀ γ : ℝ, 0 < γ → ∃ η : ℝ, 0 < η ∧
      ∀ᶠ n in freeFilter u,
        ∀ {N : ℕ} (h : BackwardHistory f ((data.history n).level) N),
          h.mark 0 = y n →
          (∀ (i : Fin (N + 1)), 1 ≤ i.val → ∀ c : HistoryCriticalPoint f,
            γ * (s n c).val ≤ sphericalDist (h.mark i) c.val) →
          HasHistoryClearance h η γ (m n) (s n) ∧
            0 < historyWidth h (Fin.last N) ∧
            historyWidth h (Fin.last N) ≤ coveringRadius ((data.history n).level 0) (y n)

end YeChenII.HiTargetMarginSpec
