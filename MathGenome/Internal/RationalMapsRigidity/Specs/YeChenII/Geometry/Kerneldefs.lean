import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Coverdefs
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Limitdefs

open Filter Set
open D12Complex (SphereCoordinate)

noncomputable section

namespace YeChenII.KerneldefsSpec

open DiskSpec

abbrev ScaledSphereChartType := SphereCoordinate → UnitPhase → S → ℝ → S → S

/-- The spherical extension of the physical chart at positive scale. -/
def scaledSphereChart : ScaledSphereChartType := fun c u x s p =>
  OnePoint.elim p (rotationAt c u x sphereInfty) (A c u x s)

abbrev ScaledComplementType := SphereCoordinate → UnitPhase → S → ℝ → Set S → Set S

/-- The pullback of the closed complement in the whole rescaled sphere. -/
def scaledComplement : ScaledComplementType := fun c u x s U =>
  scaledSphereChart c u x s ⁻¹' Uᶜ

abbrev ScaledDomainType := SphereCoordinate → UnitPhase → S → ℝ → Set S → Set ℂ

/-- The open set in the finite rescaled coordinate. -/
def scaledDomain : ScaledDomainType := fun c u x s U => A c u x s ⁻¹' U

abbrev PlaneComplementType := Set S → Set ℂ

/-- The finite plane with the finite part of a spherical closed set removed. -/
def planeComplement : PlaneComplementType := fun E => (sphereFinite ⁻¹' E)ᶜ

abbrev PointedKernelType := Set S → Set ℂ

/-- The component through zero, used when the spherical limit misses zero. -/
def pointedKernel : PointedKernelType := fun E => connectedComponentIn (planeComplement E) 0

abbrev KernelQuantityType := Set S → ℂ → ℝ

def pointedKernelBoundaryDistance : KernelQuantityType := fun E =>
  CoverdefsSpec.planeBoundaryDistance (pointedKernel E)

def pointedKernelCoveringRadius : KernelQuantityType := fun E =>
  CoverdefsSpec.planeCoveringRadius (pointedKernel E)

abbrev TendstoSphericalHausdorffType :=
  ∀ {ι : Type*}, Filter ι → (ι → Set S) → Set S → Prop

/-- Hausdorff convergence in spherical distance, expressed by mutual
inclusion in arbitrarily small open neighborhoods. -/
def TendstoSphericalHausdorff : TendstoSphericalHausdorffType := fun l F E =>
  ∀ ε > 0, ∀ᶠ i in l,
    (∀ p ∈ F i, ∃ q ∈ E, sphericalDist p q < ε) ∧
    (∀ q ∈ E, ∃ p ∈ F i, sphericalDist q p < ε)

def scaledDomain_eq_planeComplement_type : Prop :=
  ∀ c u x s U, scaledDomain c u x s U = planeComplement (scaledComplement c u x s U)

def isDomain_pointedKernel_type : Prop :=
  ∀ E : Set S, IsClosed E → sphereFinite 0 ∉ E → IsDomain (pointedKernel E)

def eventuallyContainsCompacts_pointedKernel_type : Prop :=
  ∀ {ι : Type*} {l : Filter ι} {F : ι → Set S} {E : Set S},
    IsClosed E → sphereFinite 0 ∉ E → TendstoSphericalHausdorff l F E →
    LimitSpec.EventuallyContainsCompacts l (fun i => planeComplement (F i)) (pointedKernel E)

end YeChenII.KerneldefsSpec
