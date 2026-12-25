import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_SpaceForms
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.CutLocusNull
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! Triangles with finite or ideal vertices in the Klein disk. -/
set_option autoImplicit false

noncomputable section

namespace JointGeometry.KleinTriangleSpecs

open P202.HyperboloidData (Spatial Ambient spatialDot)
open SmoothManifolds.AtlasData (SmoothManifold)
open P202.MetricData (RiemannianMetric)
open SpaceFormSpecs (Hyperboloid lorentz IsInducedHyperboloidMetric)

def openDisk : Set (Spatial 2) := {x | spatialDot x x < 1}

def closedDisk : Set (Spatial 2) := {x | spatialDot x x ≤ 1}

/-- Three noncollinear vertices, in order. Affine independence also implies distinctness. -/
structure Triangle where
  vertex : Fin 3 → Spatial 2
  mem_closedDisk : ∀ i, vertex i ∈ closedDisk
  independent : AffineIndependent ℝ vertex

/-- Central projection to the time-one affine plane, in spatial coordinates. -/
def project (p : Hyperboloid 2) : Spatial 2 :=
  p.val.2⁻¹ • p.val.1

/-- The ambient inverse projection on the open disk, with the time coordinate last.
The expression on the rest of the coordinate plane merely extends the function
whose differential is taken at interior points. -/
def lift (x : Spatial 2) : Ambient 2 :=
  let t := (Real.sqrt (1 - spatialDot x x))⁻¹
  (t • x, t)

def diskRegion (T : Triangle) : Set (Spatial 2) :=
  convexHull ℝ (Set.range T.vertex) ∩ openDisk

def region (T : Triangle) : Set (Hyperboloid 2) :=
  project ⁻¹' diskRegion T

/-- The positive Lorentz pairing on the images of two chord directions under
the differential of inverse projection. -/
def tangentPairing (x u v : Spatial 2) : ℝ :=
  lorentz (fderiv ℝ lift x u) (fderiv ℝ lift x v)

/-- The angle uses both inward rays at a finite vertex, and is zero at an ideal vertex. -/
def angle (T : Triangle) (i : Fin 3) : ℝ :=
  let x := T.vertex i
  let u := T.vertex (i + 1) - x
  let v := T.vertex (i + 2) - x
  if spatialDot x x < 1 then
    Real.arccos (tangentPairing x u v /
      (Real.sqrt (tangentPairing x u u) * Real.sqrt (tangentPairing x v v)))
  else 0

/-- Area is evaluated using the Riemannian Borel measure on the entire upper sheet.
The metric is required to be the induced Lorentz metric. -/
def area {S : SmoothManifold 2 .euclidean (Hyperboloid 2)}
    (g : RiemannianMetric S) (_hg : IsInducedHyperboloidMetric g) (T : Triangle) : ENNReal :=
  P202.CutNullData.volume g (region T)

namespace Expected

def openDiskType := Set (Spatial 2)
def openDiskValue : openDiskType := openDisk
def closedDiskType := Set (Spatial 2)
def closedDiskValue : closedDiskType := closedDisk
def TriangleType := Type
def TriangleValue : TriangleType := Triangle
def projectType := Hyperboloid 2 → Spatial 2
def projectValue : projectType := project
def liftType := Spatial 2 → Ambient 2
def liftValue : liftType := lift
def diskRegionType := Triangle → Set (Spatial 2)
def diskRegionValue : diskRegionType := diskRegion
def regionType := Triangle → Set (Hyperboloid 2)
def regionValue : regionType := region
def tangentPairingType := Spatial 2 → Spatial 2 → Spatial 2 → ℝ
def tangentPairingValue : tangentPairingType := tangentPairing
def angleType := Triangle → Fin 3 → ℝ
def angleValue : angleType := angle
def areaType := {S : SmoothManifold 2 .euclidean (Hyperboloid 2)} →
  (g : RiemannianMetric S) → IsInducedHyperboloidMetric g → Triangle → ENNReal
def areaValue : areaType := @area

end Expected
end JointGeometry.KleinTriangleSpecs
