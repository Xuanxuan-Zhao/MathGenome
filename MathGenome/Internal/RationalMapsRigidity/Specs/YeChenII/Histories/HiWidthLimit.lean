import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiSourceCompact

open Filter Set
open scoped Topology
open D12Complex (SphereCoordinate sphereCoordinate)

noncomputable section

namespace YeChenII.HiWidthLimitSpec

open DiskSpec CoverdefsSpec HiLevelSequenceSpec LimitSpec RatdefsSpec KerneldefsSpec
open HiSourceCompactSpec CompactConvergenceSpec HistorySpec

/-- The landing chart at the actual final width, with its center at the landing mark. -/
def widthChart {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (data : LevelHistorySequence f u) (c : ℕ → SphereCoordinate) (p : ℕ → UnitPhase)
    (n : ℕ) : ℂ → S :=
  let h := data.history n
  A (c n) (p n) (h.mark 0) (h.width (Fin.last h.length))

/-- The maps at the final width are bounded even on the images of arbitrary
points at bounded source-level hyperbolic distance from the marked source. -/
def levelHistoryWidthLimit_type : Prop :=
  ∀ {d : ℕ} (f : Rat d), 2 ≤ d →
    ∀ {u : FreeUltrafilter} (data : LevelHistorySequence f u)
      (cSource cTarget : ℕ → SphereCoordinate) (pSource pTarget : ℕ → UnitPhase)
      (E : Set S) (m : ℕ → HistoryCutoffs f) (s : ℕ → HistoryUnits f) (η ε : ℝ),
      SourceKernelData data cSource pSource E →
      (∀ᶠ n in freeFilter u, (data.history n).mark 0 ∈ (sphereCoordinate (cTarget n)).source) →
      0 < η → 0 < ε →
      (∀ᶠ n in freeFilter u,
        let h := data.history n
        ∀ (i : Fin (h.length + 1)), 1 ≤ i.val → ∀ a : HistoryCriticalPoint f,
          ( (i.val : ℕ∞) < m n a →
            η * h.radius 0 ≤ sphericalDist (ratIterate f i.val a.val) (h.mark 0)) ∧
          ( m n a ≤ (i.val : ℕ∞) →
            ε * (s n a).val ≤ sphericalDist (h.mark i) a.val ∧
              coveringRadius (h.level i.val) a.val ≤ (s n a).val)) →
      let P := sourceChart data cSource pSource
      let Q := widthChart data cTarget pTarget
      let B := pointedKernel E
      (∀ᶠ n in freeFilter u, 0 < (data.history n).width (Fin.last (data.history n).length)) ∧
      (∀ D : ℝ, 0 ≤ D → ∃ H : ℝ, 0 < H ∧ ∀ᶠ n in freeFilter u,
        let h := data.history n
        ∀ z : S, hyperbolicDistance (sourceLevel h) h.source z ≤ ENNReal.ofReal D →
          ratIterate f h.length z ∈ Q n '' disk 0 H) ∧
      (∀ K : Set ℂ, IsCompact K → K ⊆ B → ∃ H : ℝ, 0 < H ∧
        ∀ᶠ n in freeFilter u, K ⊆ finalCoordinateDomain (data.history n) (P n) (Q n) ∧
          MapsTo (finalCoordinateMap (data.history n) (P n) (Q n)) K (disk 0 H)) ∧
      ∃ T : ℂ → ℂ,
        HolomorphicConvergence (M := .plane) (N := .plane) (freeFilter u)
          (fun n => finalCoordinateDomain (data.history n) (P n) (Q n))
          (fun n => finalCoordinateMap (data.history n) (P n) (Q n)) B T ∧
        HolomorphicOn B T ∧ T 0 = 0 ∧ ‖deriv T 0‖ = 1 ∧
        ∃ a : ℝ, 0 < a ∧ disk 0 a ⊆ B ∧ UnivalentOn (disk 0 a) T

/-- For a history of length zero the source and landing marks coincide.
The width is the covering radius and the same chart is used at both ends. -/
def emptyHistoryWidthLimit_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) {u : FreeUltrafilter}
    (U : ℕ → Set S) (x : ℕ → S) (c : ℕ → SphereCoordinate) (p : ℕ → UnitPhase) (E : Set S),
    IsUniformlyThick (range U) →
    (∀ n, x n ∈ U n ∧ x n ∈ DynSpec.juliaSet f ∧ x n ∈ (sphereCoordinate (c n)).source) →
    let r := fun n => coveringRadius (U n) (x n)
    Tendsto r (freeFilter u) (𝓝 0) →
    IsClosed E →
    TendstoSphericalHausdorff (freeFilter u)
      (fun n => scaledComplement (c n) (p n) (x n) (r n) (U n)) E →
    let P := fun n => A (c n) (p n) (x n) (r n)
    let B := pointedKernel E
    (∀ D : ℝ, 0 ≤ D → ∃ H : ℝ, 0 < H ∧ ∀ᶠ n in freeFilter u,
      ∀ z : S, hyperbolicDistance (U n) (x n) z ≤ ENNReal.ofReal D →
        ratIterate f 0 z ∈ P n '' disk 0 H) ∧
    HolomorphicConvergence (M := .plane) (N := .plane) (freeFilter u)
      (fun n => P n ⁻¹' U n ∩ (ratIterate f 0 ∘ P n) ⁻¹' range (P n))
      (fun n => chartInverse univ (P n) ∘ ratIterate f 0 ∘ P n) B id ∧
    (0 : ℂ) ∈ B ∧ ∃ a : ℝ, 0 < a ∧ disk 0 a ⊆ B ∧ UnivalentOn (disk 0 a) id

end YeChenII.HiWidthLimitSpec
