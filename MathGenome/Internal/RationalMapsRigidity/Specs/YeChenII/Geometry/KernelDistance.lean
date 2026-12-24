import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.Kerneldefs

open Filter Set
open scoped Topology
open D12Complex (SphereCoordinate sphereCoordinate)

namespace YeChenII.KernelDistanceSpec

open DiskSpec CoverdefsSpec KerneldefsSpec

/-- The physical charts are taken at interior points and at positive shrinking scales
comparable to the covering radii. Coordinate and phase choices are allowed to vary. -/
def PointedScales (U : ℕ → Set S) (x : ℕ → S) (s : ℕ → ℝ)
    (c : ℕ → SphereCoordinate) : Prop :=
  IsUniformlyThick (range U) ∧
    (∀ n, x n ∈ U n ∧ x n ∈ (sphereCoordinate (c n)).source ∧ 0 < s n) ∧
    Tendsto s atTop (𝓝 0) ∧
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ᶠ n in atTop, a * s n ≤ coveringRadius (U n) (x n) ∧
        coveringRadius (U n) (x n) ≤ b * s n

def scaledComplements_subsequence_type : Prop :=
  ∀ (U : ℕ → Set S) (x : ℕ → S) (s : ℕ → ℝ)
    (c : ℕ → SphereCoordinate) (u : ℕ → UnitPhase),
    PointedScales U x s c →
    ∃ (φ : ℕ → ℕ) (E : Set S), StrictMono φ ∧ IsClosed E ∧ E.Nonempty ∧
      TendstoSphericalHausdorff atTop
        (fun n => scaledComplement (c (φ n)) (u (φ n)) (x (φ n)) (s (φ n)) (U (φ n))) E

def scaledComplements_limit_geometry_type : Prop :=
  ∀ (U : ℕ → Set S) (x : ℕ → S) (s : ℕ → ℝ)
    (c : ℕ → SphereCoordinate) (u : ℕ → UnitPhase) (E : Set S),
    PointedScales U x s c → IsClosed E →
    TendstoSphericalHausdorff atTop
      (fun n => scaledComplement (c n) (u n) (x n) (s n) (U n)) E →
    (∃ r > 0, ∀ z ∈ disk 0 r, sphereFinite z ∉ E) ∧
    sphereInfty ∈ E ∧
    (∃ B ε : ℝ, 0 < B ∧ 0 < ε ∧ ∃ a b d : ℂ,
      sphereFinite a ∈ E ∧ sphereFinite b ∈ E ∧ sphereFinite d ∈ E ∧
      ‖a‖ ≤ B ∧ ‖b‖ ≤ B ∧ ‖d‖ ≤ B ∧ ε ≤ dist a b ∧ ε ≤ dist a d ∧ ε ≤ dist b d) ∧
    IsDomain (pointedKernel E) ∧ IsPlaneHyperbolic (pointedKernel E)

def scaledBoundaryDistance_tendsto_type : Prop :=
  ∀ (U : ℕ → Set S) (x : ℕ → S) (s : ℕ → ℝ)
    (c : ℕ → SphereCoordinate) (u : ℕ → UnitPhase) (E : Set S),
    PointedScales U x s c → IsClosed E →
    TendstoSphericalHausdorff atTop
      (fun n => scaledComplement (c n) (u n) (x n) (s n) (U n)) E →
    LimitSpec.TendstoLocallyUniformlyOn atTop dist
      (fun n => scaledDomain (c n) (u n) (x n) (s n) (U n))
      (fun n z => boundaryDistance (U n) (A (c n) (u n) (x n) (s n) z) / s n)
      (pointedKernel E) (pointedKernelBoundaryDistance E)

end YeChenII.KernelDistanceSpec
