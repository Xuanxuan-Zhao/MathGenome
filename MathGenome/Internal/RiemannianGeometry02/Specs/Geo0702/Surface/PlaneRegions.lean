import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.PlanarRegionEuler

/-! The planar objects of C05.16, with the positive boundary direction
specified in the section convention and the homological Euler characteristic
used in the proof. -/

noncomputable section

namespace Geo0702.Surface.PlaneRegions.Spec

open P202Specs.PlanarRegionTopology

universe u

def planeType := Type
def planeValue : planeType := EuclideanSpace ℝ (Fin 2)

def parameterCircleType := Type
def parameterCircleValue : parameterCircleType := AddCircle (1 : ℝ)

def regularJordanCurveType := Type
def regularJordanCurveValue : regularJordanCurveType := RegularJordanCurve

def traceType := RegularJordanCurve → Set Plane
def traceValue : traceType := RegularJordanCurve.trace

def locallyOneSidedType := Set Plane → Prop
def locallyOneSidedValue : locallyOneSidedType := LocallyOneSided

def planarRegionType := Type
def planarRegionValue : planarRegionType := PlanarRegion

def carrierType := PlanarRegion → Set Plane
def carrierValue : carrierType := PlanarRegion.carrier

def boundaryType := PlanarRegion → Set Plane
def boundaryValue : boundaryType := PlanarRegion.boundary

def inducedBoundaryOrientationType := (R : PlanarRegion) → (Fin R.boundaryCount → ℝ) → Prop
def inducedBoundaryOrientationValue : inducedBoundaryOrientationType :=
  IsInducedBoundaryOrientation

def topologicalEulerType :=
  ∀ (X : Type u) [TopologicalSpace X], P202Specs.EulerPoincare.HomologyFiniteType ℚ X → ℤ

def topologicalEulerValue : topologicalEulerType :=
  P202Specs.EulerPoincare.topologicalEuler

end Geo0702.Surface.PlaneRegions.Spec
