import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Branching.Branch
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Branching.IsolationDefs
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.EnFlux
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Ram

open Set Function
open scoped ENNReal

namespace YeChenII.PeriodWeightSpec

open DiskSpec (S disk unitDisk HolomorphicOn PlaneSphereHolomorphicOn PlaneSphereUnivalentOn)
open BranchdefsSpec (IsAnalyticJordanCurve IsProperAnalyticBoundaryMap weightedRamification)
open IsolationSpec (IsolatedUpTo physicalPrefix)
open RatdefsSpec (Rat ratIterate)
open DegreeDefsSpec (criticalSet)

/-- The component at depth i based at the actual orbit point of the return. -/
abbrev returnComponent {d : ℕ} (f : Rat d) (h : ℕ) (y : S) (Dstar : Set S) (i : ℕ) :
    Set S :=
  connectedComponentIn (ratIterate f i ⁻¹' Dstar) (ratIterate f (h - i) y)

/-- The disk parameters can be chosen using only the two fixed disks. -/
def obstacleDiskParameters_type : Prop :=
  ∀ (δ ε : ℝ) (b : ℂ), 0 < ε →
    Metric.closedBall b ε ⊆ disk 0 δ →
    ∃ (ψ : ℂ → ℂ) (r ρ : ℝ), 0 < r ∧ r < 1 ∧ 0 < ρ ∧ ρ < 1 ∧
      HolomorphicOn unitDisk ψ ∧ InjOn ψ unitDisk ∧ ψ '' unitDisk = disk 0 δ ∧
      ψ 0 = b ∧ ψ '' disk 0 ρ ⊆ Metric.closedBall b ε ∧ 0 ∈ ψ '' disk 0 r

/-- The finite-time estimate for the minimized return. P is the physical chart,
Dstar the analytic Jordan target in the sphere, and B₀ the parameter obstacle.
The estimate uses only the local isolation, univalence, and avoidance data of
the minimized return. The fixed radii come from the obstacle disk parameters. -/
def periodWeight_type : Prop :=
  ∀ {d h : ℕ} (f : Rat d) (P : ℂ → S) (δ : ℝ) (B₀ : Set ℂ)
    (Dstar E : Set S) (ψ : ℂ → ℂ) (r ρ : ℝ),
    2 ≤ d → 0 < δ → 0 < r → r < 1 → 0 < ρ → ρ < 1 →
    PlaneSphereHolomorphicOn (disk 0 δ) P →
    PlaneSphereUnivalentOn (disk 0 δ) (physicalPrefix f.val P h) →
    IsolatedUpTo f.val h (P '' disk 0 δ) →
    IsOpen Dstar → IsConnected Dstar → IsAnalyticJordanCurve (frontier Dstar) →
    ratIterate f h (P 0) ∈ Dstar →
    (∀ i, 0 < i → i ≤ h → Disjoint (frontier Dstar)
      (ratIterate f i '' criticalSet univ (ratIterate f i))) →
    MapsTo f.val E E → Disjoint Dstar E →
    (∀ i ≤ h, ∀ j < h, Disjoint (ratIterate f i '' (physicalPrefix f.val P j '' B₀)) Dstar) →
    HolomorphicOn unitDisk ψ → InjOn ψ unitDisk → MapsTo ψ unitDisk (disk 0 δ) →
    ψ '' disk 0 ρ ⊆ B₀ → 0 ∈ ψ '' disk 0 r →
    let V := returnComponent f h (P 0) Dstar
    IsProperAnalyticBoundaryMap (V h) Dstar (ratIterate f h) ∧
    (∀ i < h, IsProperAnalyticBoundaryMap (V (i + 1)) (V i) f.val) ∧
    (∀ i ≤ h, Disjoint (V i) E) ∧
    let t := (1 + r) / 2
    weightedRamification (V h) (ratIterate f h) (P 0) ≤
      ((2 * d - 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((t + r) / (t - r) * Real.log (1 / ρ))

end YeChenII.PeriodWeightSpec
