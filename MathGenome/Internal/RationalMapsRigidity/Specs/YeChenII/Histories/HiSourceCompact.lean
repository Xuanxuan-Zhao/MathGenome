import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiLevelSequence
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.EnKernel
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.CompactConvergence
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Metric

open Filter Set
open D12Complex (SphereCoordinate sphereCoordinate)

noncomputable section

namespace YeChenII.HiSourceCompactSpec

open DiskSpec CoverdefsSpec HiLevelSequenceSpec LimitSpec RatdefsSpec KerneldefsSpec
open CompactConvergenceSpec GermSpec

def sourceLevel {d : ℕ} {f : Rat d} (h : LevelHistory f) := h.level h.length
def sourceRadius {d : ℕ} {f : Rat d} (h : LevelHistory f) :=
  coveringRadius (sourceLevel h) h.source

def sourceChart {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (data : LevelHistorySequence f u) (c : ℕ → SphereCoordinate) (p : ℕ → UnitPhase)
    (n : ℕ) : ℂ → S :=
  A (c n) (p n) (data.history n).source (sourceRadius (data.history n))

def SourceKernelData {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (data : LevelHistorySequence f u) (c : ℕ → SphereCoordinate) (p : ℕ → UnitPhase)
    (E : Set S) : Prop :=
  (∀ n, (data.history n).source ∈ (sphereCoordinate (c n)).source) ∧ IsClosed E ∧
    TendstoSphericalHausdorff (freeFilter u)
      (fun n => scaledComplement (c n) (p n) (data.history n).source
        (sourceRadius (data.history n)) (sourceLevel (data.history n))) E

def levelHistoryRadiiVanish_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} (data : LevelHistorySequence f u),
    ∀ ε > (0 : ℝ), ∀ᶠ n in freeFilter u,
      ∀ i : Fin ((data.history n).length + 1), (data.history n).radius i < ε

def levelHistorySourceCompact_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} (data : LevelHistorySequence f u)
    (c : ℕ → SphereCoordinate) (p : ℕ → UnitPhase) (E : Set S),
    SourceKernelData data c p E →
    sphereFinite 0 ∉ E ∧
    ∀ K : Set ℂ, IsCompact K → K ⊆ pointedKernel E →
      ∃ L C : ℝ, 0 < L ∧ 0 < C ∧ ∀ᶠ n in freeFilter u,
        let h := data.history n
        let P := sourceChart data c p n
        (∀ z ∈ K, P z ∈ sourceLevel h ∧
          hyperbolicDistance (sourceLevel h) h.source (P z) ≤ ENNReal.ofReal L) ∧
        ∀ i : Fin (h.length + 1),
          (ratIterate f (h.length - i.val) ∘ P) '' K ⊆
            sphericalDisk (h.mark i) (C * h.radius i)

/-- The domain of the actual final iterate in the finite target chart. -/
def finalCoordinateDomain {d : ℕ} {f : Rat d} (h : LevelHistory f) (P Q : ℂ → S) :
    Set ℂ :=
  P ⁻¹' sourceLevel h ∩ (ratIterate f h.length ∘ P) ⁻¹' range Q

def finalCoordinateMap {d : ℕ} {f : Rat d} (h : LevelHistory f) (P Q : ℂ → S) :
    ℂ → ℂ :=
  chartInverse univ Q ∘ ratIterate f h.length ∘ P

/-- The positive-scale target hypotheses, including the fixed disk with
margin supplied by the target-disk condition. -/
def PositiveTarget {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (data : LevelHistorySequence f u) (q : S) (c : SphereCoordinate) (p : UnitPhase)
    (r : ℕ → ℝ) (α : ℝ) : Prop :=
  q ∈ DynSpec.juliaSet f ∧ q ∈ DegreeDefsSpec.criticalSet univ f.val ∧
  q ∈ (sphereCoordinate c).source ∧ 0 < α ∧
  ScalesComparable (freeFilter u) r (fun n => coveringRadius ((data.history n).level 0) q) ∧
  ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in freeFilter u,
    let Q := A c p q (r n)
    let h := data.history n
    (∀ z ∈ Metric.closedBall (0 : ℂ) (4 * α),
      Q z ∈ h.level 0 ∧ coveringRadius (h.level 0) (Q z) ≤ M * r n) ∧
    h.mark 0 ∈ Q '' disk 0 α

def levelHistoryFinalBounded_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} (data : LevelHistorySequence f u)
    (c : ℕ → SphereCoordinate) (p : ℕ → UnitPhase) (E : Set S)
    (q : S) (cq : SphereCoordinate) (pq : UnitPhase) (r : ℕ → ℝ) (α : ℝ),
    SourceKernelData data c p E → PositiveTarget data q cq pq r α →
    Tendsto r (freeFilter u) (nhds 0) ∧
    ∀ K : Set ℂ, IsCompact K → K ⊆ pointedKernel E →
      ∃ H : ℝ, 0 < H ∧ ∀ᶠ n in freeFilter u,
        let h := data.history n
        let P := sourceChart data c p n
        let Q := A cq pq q (r n)
        K ⊆ finalCoordinateDomain h P Q ∧
          MapsTo (finalCoordinateMap h P Q) K (disk 0 H)

def levelHistoryFinalLands_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} (data : LevelHistorySequence f u)
    (c : ℕ → SphereCoordinate) (p : ℕ → UnitPhase) (E : Set S)
    (q : S) (cq : SphereCoordinate) (pq : UnitPhase) (r : ℕ → ℝ) (α : ℝ)
    (T : Set S) (F : ℂ → ℂ),
    SourceKernelData data c p E → PositiveTarget data q cq pq r α → IsClosed T →
    TendstoSphericalHausdorff (freeFilter u)
      (fun n => scaledComplement cq pq q (r n) ((data.history n).level 0)) T →
    HolomorphicConvergence (M := .plane) (N := .plane) (freeFilter u)
      (fun n => finalCoordinateDomain (data.history n) (sourceChart data c p n)
        (A cq pq q (r n)))
      (fun n => finalCoordinateMap (data.history n) (sourceChart data c p n)
        (A cq pq q (r n))) (pointedKernel E) F →
    ComponentwiseNonconstant (pointedKernel E) F → F 0 ∈ disk 0 α →
    MapsTo F (pointedKernel E) (pointedKernel T)

end YeChenII.HiSourceCompactSpec
