import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiCriticalSuffix
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiPrepended
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.Kerneldefs

open Filter Set Function
open D12Complex (SphereCoordinate sphereCoordinate)

noncomputable section

namespace YeChenII.HiFlightLimitSpec

open DiskSpec HiFlightDataSpec HiPrependedSpec KerneldefsSpec LimitSpec RatdefsSpec
open CoefficientSpec CompactConvergenceSpec DegreeDefsSpec

/-- The first critical step in the two physical charts. -/
def criticalFlightQuadraticLimit_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} (data : CriticalFlightData f u)
    (vCoord : SphereCoordinate) (vPhase : UnitPhase),
    let a := data.toCriticalFlightSegment
    a.criticalValue ∈ (sphereCoordinate vCoord).source →
    let P := fun n => A data.pCoord data.pPhase a.p.val (a.sourceRadius n)
    let V := fun n => A vCoord vPhase a.criticalValue (a.suffixRadius n)
    let H := fun n => f.val ∘ P n
    ∃ b : ℂ, b ≠ 0 ∧
      HolomorphicConvergence (M := .plane) (N := .plane) (freeFilter u)
        (fun n => H n ⁻¹' range (V n))
        (fun n => chartInverse univ (V n) ∘ H n)
        univ (fun z => b * z^2)

/-- Convergence in the final-width chart on the full pointed source kernel
of the prepended history, with a double point at the marked origin. -/
def criticalFlightLimit_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} (data : CriticalFlightData f u)
    (yPhase : UnitPhase),
    let a := data.toCriticalFlightSegment
    ∃ (c : SphereCoordinate) (v ω : UnitPhase),
      (∀ᶠ n in freeFilter u, data.source n ∈ (sphereCoordinate c).source) ∧
      let U := fun n => a.level n (data.totalLength n)
      let P := fun n => A c v (data.source n) (prependedRadius data n)
      let Q := fun n => A data.qCoord yPhase (a.landing n) (a.suffixWidth n)
      let H := fun n => ratIterate f (data.totalLength n) ∘ P n
      CoefficientTendstoLocallyL1 (freeFilter u) (fun _ => univ)
        (fun n => planeSphereBeltramiPull (P n) data.μ) univ (fun _ => (ω : ℂ)) ∧
      ∀ E : Set S, IsClosed E →
        TendstoSphericalHausdorff (freeFilter u)
          (fun n => scaledComplement c v (data.source n) (prependedRadius data n) (U n)) E →
        sphereFinite 0 ∉ E ∧ ∃ F : ℂ → ℂ,
          HolomorphicConvergence (M := .plane) (N := .plane) (freeFilter u)
            (fun n => (P n ⁻¹' U n) ∩ (H n ⁻¹' range (Q n)))
            (fun n => chartInverse univ (Q n) ∘ H n)
            (pointedKernel E) F ∧
          F 0 = 0 ∧ planeLocalDegree F 0 = 2

end YeChenII.HiFlightLimitSpec
