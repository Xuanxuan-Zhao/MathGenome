import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiFlightData
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.CompactConvergence

open Filter Set
open scoped Topology

noncomputable section

namespace YeChenII.HiPrependedSpec

open D12Complex (SphereCoordinate sphereCoordinate)
open DiskSpec (S A UnitPhase disk sphericalDist sphereSphericalDeriv)
open CoverdefsSpec (coveringRadius)
open RatdefsSpec (Rat ratIterate)
open DynSpec (juliaSet)
open CoefficientSpec (planeSphereBeltramiPull CoefficientTendstoLocallyL1)
open LimitSpec (FreeUltrafilter freeFilter ScaleIsBigO chartInverse chartInverseDomain)
open CompactConvergenceSpec (HolomorphicConvergence)
open HiFlightDataSpec (CriticalFlightData)

variable {d : ℕ} {f : Rat d} {u : FreeUltrafilter}

/-- The covering radius in the current system, with the base unchanged. -/
def prependedRadius (a : CriticalFlightData f u) (n : ℕ) : ℝ :=
  coveringRadius (a.toCriticalFlightSegment.level n (a.totalLength n)) (a.source n)

/-- The source of the prepended orbit and the comparison of its radius
with the inverse branch scale. -/
def prependedGeometry_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} (a : CriticalFlightData f u),
    (∀ᶠ n in freeFilter u, a.source n ∈ juliaSet f ∧
      a.source n ∈ a.toCriticalFlightSegment.level n (a.totalLength n) ∧
      ratIterate f (a.prefixLength n) (a.source n) = a.p.val ∧
      0 < prependedRadius a n) ∧
    Tendsto (prependedRadius a) (freeFilter u) (𝓝 0) ∧
    match a.witnessPrefix with
    | none => prependedRadius a = a.toCriticalFlightSegment.sourceRadius
    | some b =>
      (∃ κ : ℝ, 0 < κ ∧ ∀ᶠ n in freeFilter u,
        κ * a.toCriticalFlightSegment.sourceRadius n * sphereSphericalDeriv (b.inverse n) a.p.val
          ≤ prependedRadius a n ∧
        prependedRadius a n ≤
          a.toCriticalFlightSegment.sourceRadius n * sphereSphericalDeriv (b.inverse n) a.p.val) ∧
      ScaleIsBigO (freeFilter u) (fun n => sphericalDist (a.source n) a.xStar) (prependedRadius a)

/-- In the physical source charts, the field has a unit constant limit and
the prefix, expressed in the chart at p, has a univalent limit at zero.
The actual coordinate maps are taken on the inverse chart's image. -/
def prependedLimit_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} (a : CriticalFlightData f u),
    ∃ (c : SphereCoordinate) (v ω : UnitPhase),
      (∀ᶠ n in freeFilter u, a.source n ∈ (sphereCoordinate c).source) ∧
      let P := fun n => A a.pCoord a.pPhase a.p.val (a.toCriticalFlightSegment.sourceRadius n)
      let Sₙ := fun n => A c v (a.source n) (prependedRadius a n)
      let H := fun n => ratIterate f (a.prefixLength n) ∘ Sₙ n
      let D := fun n => H n ⁻¹' chartInverseDomain univ (P n)
      let G := fun n => chartInverse univ (P n) ∘ H n
      CoefficientTendstoLocallyL1 (freeFilter u) (fun _ => univ)
        (fun n => planeSphereBeltramiPull (Sₙ n) a.μ) univ (fun _ => (ω : ℂ)) ∧
      ∃ (ε : ℝ) (g : ℂ → ℂ), 0 < ε ∧ g 0 = 0 ∧
        DiskSpec.UnivalentOn (disk 0 ε) g ∧
        HolomorphicConvergence (M := .plane) (N := .plane) (freeFilter u)
          D G (disk 0 ε) g ∧
        (∀ᶠ n in freeFilter u, DiskSpec.UnivalentOn (disk 0 ε) (G n))

end YeChenII.HiPrependedSpec
