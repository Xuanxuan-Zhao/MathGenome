import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Disk
import Mathlib.Analysis.Analytic.Order

/-!
Local degree and critical points for holomorphic maps between open subsets of
the plane and the Riemann sphere. The total representatives are used at points
of the open source domain. For maps nonconstant on each connected component,
the coordinate difference at such a point is a nonzero analytic germ.
-/

noncomputable section

namespace YeChenII.DegreeDefsSpec

open D12Complex (SphereCoordinate sphereCoordinate)
open YeChenII.DiskSpec (S sphereInfty)

abbrev degreeCoordinate_type := S → SphereCoordinate

/-- Use the finite coordinate at finite points and the reciprocal coordinate at infinity. -/
def degreeCoordinate : degreeCoordinate_type := by
  classical
  exact fun p => if p = sphereInfty then .reciprocal else .finite

abbrev localDegreeIn_type :=
  {X Y : Type} → PartialEquiv X ℂ → PartialEquiv Y ℂ → (X → Y) → X → ℕ

/-- The order of the target coordinate difference, expressed in source coordinates.
Use charts valid at the source point and its image. -/
def localDegreeIn : localDegreeIn_type := fun source target f x =>
  analyticOrderNatAt (fun z => target (f (source.symm z)) - target (f x)) (source x)

abbrev planeLocalDegree_type := (ℂ → ℂ) → ℂ → ℕ

def planeLocalDegree : planeLocalDegree_type :=
  localDegreeIn (PartialEquiv.refl ℂ) (PartialEquiv.refl ℂ)

abbrev planeSphereLocalDegree_type := (ℂ → S) → ℂ → ℕ

def planeSphereLocalDegree : planeSphereLocalDegree_type := fun f x =>
  localDegreeIn (PartialEquiv.refl ℂ) (sphereCoordinate (degreeCoordinate (f x))) f x

abbrev spherePlaneLocalDegree_type := (S → ℂ) → S → ℕ

def spherePlaneLocalDegree : spherePlaneLocalDegree_type := fun f x =>
  localDegreeIn (sphereCoordinate (degreeCoordinate x)) (PartialEquiv.refl ℂ) f x

abbrev localDegree_type := (S → S) → S → ℕ

/-- Local degree for a sphere map, with chart choices at the source point and its image. -/
def localDegree : localDegree_type := fun f x =>
  localDegreeIn (sphereCoordinate (degreeCoordinate x))
    (sphereCoordinate (degreeCoordinate (f x))) f x

abbrev planeCriticalSet_type := Set ℂ → (ℂ → ℂ) → Set ℂ

def planeCriticalSet : planeCriticalSet_type :=
  fun U f => {x ∈ U | 1 < planeLocalDegree f x}

abbrev planeSphereCriticalSet_type := Set ℂ → (ℂ → S) → Set ℂ

def planeSphereCriticalSet : planeSphereCriticalSet_type :=
  fun U f => {x ∈ U | 1 < planeSphereLocalDegree f x}

abbrev spherePlaneCriticalSet_type := Set S → (S → ℂ) → Set S

def spherePlaneCriticalSet : spherePlaneCriticalSet_type :=
  fun U f => {x ∈ U | 1 < spherePlaneLocalDegree f x}

abbrev criticalSet_type := Set S → (S → S) → Set S

/-- Critical points of a sphere map in the specified open source domain. -/
def criticalSet : criticalSet_type :=
  fun U f => {x ∈ U | 1 < localDegree f x}

end YeChenII.DegreeDefsSpec
