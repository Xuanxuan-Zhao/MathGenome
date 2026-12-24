import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.KernelDistance

open Filter Set
open D12Complex (SphereCoordinate)

namespace YeChenII.EnKernelSpec

open DiskSpec CoverdefsSpec KerneldefsSpec KernelDistanceSpec LimitSpec

/-- The pointed limit, with Euclidean normalization in the rescaled plane. The
same two radius-to-distance constants for the original family work in the limit. -/
def PointedLimit (U : ℕ → Set S) (x : ℕ → S) (s : ℕ → ℝ)
    (c : ℕ → SphereCoordinate) (u : ℕ → UnitPhase) (E : Set S) : Prop :=
  let O := pointedKernel E
  let D := fun n => scaledDomain (c n) (u n) (x n) (s n) (U n)
  sphereFinite 0 ∉ E ∧ IsDomain O ∧ IsPlaneHyperbolic O ∧
  TendstoLocallyUniformlyOn atTop dist D
    (fun n z => boundaryDistance (U n) (A (c n) (u n) (x n) (s n) z) / s n)
    O (fun z => Metric.infDist z (frontier O)) ∧
  TendstoLocallyUniformlyOn atTop dist D
    (fun n z => coveringRadius (U n) (A (c n) (u n) (x n) (s n) z) / s n)
    O (planeCoveringRadius O) ∧
  ∀ l h : ℝ, 0 < l → 0 < h →
    (∀ n, ∀ y ∈ U n, l * coveringRadius (U n) y ≤ boundaryDistance (U n) y ∧
      boundaryDistance (U n) y ≤ h * coveringRadius (U n) y) →
    ∀ z ∈ O, l * planeCoveringRadius O z ≤ Metric.infDist z (frontier O) ∧
      Metric.infDist z (frontier O) ≤ h * planeCoveringRadius O z

def pointedLimits_type : Prop :=
  ∀ (U : ℕ → Set S) (x : ℕ → S) (s : ℕ → ℝ)
    (c : ℕ → SphereCoordinate) (u : ℕ → UnitPhase) (E : Set S),
    PointedScales U x s c → IsClosed E →
    TendstoSphericalHausdorff atTop
      (fun n => scaledComplement (c n) (u n) (x n) (s n) (U n)) E →
    PointedLimit U x s c u E

def pointedLimits_subsequence_type : Prop :=
  ∀ (U : ℕ → Set S) (x : ℕ → S) (s : ℕ → ℝ)
    (c : ℕ → SphereCoordinate) (u : ℕ → UnitPhase),
    PointedScales U x s c →
    ∃ (φ : ℕ → ℕ) (E : Set S), StrictMono φ ∧ IsClosed E ∧ E.Nonempty ∧
      TendstoSphericalHausdorff atTop
        (fun n => scaledComplement (c (φ n)) (u (φ n)) (x (φ n)) (s (φ n)) (U (φ n))) E ∧
      PointedLimit (U ∘ φ) (x ∘ φ) (s ∘ φ) (c ∘ φ) (u ∘ φ) E

end YeChenII.EnKernelSpec
