import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiFlightData
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.TrAngular

open Filter Set Function
open scoped Topology
open D12Complex (SphereCoordinate sphereCoordinate)

noncomputable section

namespace YeChenII.HiCriticalSuffixSpec

open DiskSpec CoverdefsSpec HiFlightDataSpec AngularSpec CoefficientSpec
open DegreeDefsSpec LimitSpec RatdefsSpec GermSpec CompactConvergenceSpec

/-- The two radii at the critical step shrink, and the normalized limit
at the source is regular in either source alternative. -/
def criticalFlightRegularSource_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} (data : CriticalFlightData f u),
    let a := data.toCriticalFlightSegment
    (∀ᶠ n in freeFilter u, 0 < a.sourceRadius n ∧ 0 < a.suffixRadius n) ∧
    Tendsto a.sourceRadius (freeFilter u) (𝓝 0) ∧
    Tendsto a.suffixRadius (freeFilter u) (𝓝 0) ∧
    localDegree f.val a.p.val = 2 ∧
    ∃ θ : ℝ, NormalizedRegularLimit (freeFilter u) data.pCoord data.pPhase
      a.p.val a.sourceRadius data.μ θ

/-- Square scale comparison across the first step, uniform over the level
systems in the sequence. -/
def criticalFlightSquareScales_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} (data : CriticalFlightData f u),
    let a := data.toCriticalFlightSegment
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧
      ∀ᶠ n in freeFilter u, b * (a.sourceRadius n)^2 ≤ a.suffixRadius n ∧
        a.suffixRadius n ≤ B * (a.sourceRadius n)^2

/-- The suffix in its physical charts. Its source is the critical value
and its output scale is the actual width. The length may be zero. -/
def criticalFlightSuffixLimit_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} (data : CriticalFlightData f u)
    (vCoord : SphereCoordinate) (vPhase yPhase : UnitPhase),
    let a := data.toCriticalFlightSegment
    a.criticalValue ∈ (sphereCoordinate vCoord).source →
    let P := fun n => A vCoord vPhase a.criticalValue (a.suffixRadius n)
    let Q := fun n => A data.qCoord yPhase (a.landing n) (a.suffixWidth n)
    let F := fun n => ratIterate f (a.length n - 1)
    let D := fun n => P n ⁻¹' a.level n (a.length n - 1) ∩
      (F n ∘ P n) ⁻¹' range (Q n)
    let Tn := fun n => chartInverse univ (Q n) ∘ F n ∘ P n
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ n in freeFilter u,
      0 < a.suffixWidth n ∧ a.suffixWidth n ≤ C * data.r n) ∧
    (∃ R : ℝ, 0 < R ∧ ∃ T : ℂ → ℂ,
      HolomorphicConvergence (M := .plane) (N := .plane) (freeFilter u)
        D Tn (disk 0 R) T ∧ UnivalentOn (disk 0 R) T ∧ T 0 = 0 ∧ ‖deriv T 0‖ = 1) ∧
    AngularSingularity (freeFilter u) (fun _ => univ)
      (fun n => planeSphereBeltramiPull (P n) data.μ) 0 ∧
    AngularSingularity (freeFilter u) (fun _ => univ)
      (fun n => planeSphereBeltramiPull (Q n) data.μ) 0

end YeChenII.HiCriticalSuffixSpec
