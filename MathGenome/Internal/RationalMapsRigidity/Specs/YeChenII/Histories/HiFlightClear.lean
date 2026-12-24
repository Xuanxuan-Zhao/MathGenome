import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiPrepended

open Filter Set Function
open D12Complex (SphereCoordinate sphereCoordinate)

noncomputable section

namespace YeChenII.HiFlightClearSpec

open DiskSpec RatdefsSpec HistorySpec LimitSpec HiFlightDataSpec HiPrependedSpec CompactConvergenceSpec

/-- In the prepended source chart, every sufficiently small nonzero test point
has uniform clearance at all tested times, in the prescribed physical units.
The clearance constant may depend on the test point. -/
def criticalFlightClearance_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} (a : CriticalFlightData f u),
    ∀ (c : SphereCoordinate) (phase : UnitPhase) (R : ℝ) (g : ℂ → ℂ),
      0 < R → (∀ᶠ n in freeFilter u, a.source n ∈ (sphereCoordinate c).source) →
      let P := fun n => A a.pCoord a.pPhase a.p.val (a.toCriticalFlightSegment.sourceRadius n)
      let Sₙ := fun n => A c phase (a.source n) (prependedRadius a n)
      let H := fun n => ratIterate f (a.prefixLength n) ∘ Sₙ n
      let D := fun n => H n ⁻¹' chartInverseDomain univ (P n)
      let G := fun n => chartInverse univ (P n) ∘ H n
      g 0 = 0 → UnivalentOn (disk 0 R) g →
      HolomorphicConvergence (M := .plane) (N := .plane) (freeFilter u) D G (disk 0 R) g →
      (∀ᶠ n in freeFilter u, UnivalentOn (disk 0 R) (G n)) →
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ R ∧ ∀ z ∈ disk 0 ε, z ≠ 0 →
        ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n in freeFilter u,
          ∀ l : ℕ, a.firstClearanceTime ≤ l → l < a.totalLength n →
            ∀ k : HistoryCriticalPoint f,
              γ * (a.units n k).val ≤ sphericalDist
                (ratIterate f l (A c phase (a.source n) (prependedRadius a n) z)) k.val

end YeChenII.HiFlightClearSpec
