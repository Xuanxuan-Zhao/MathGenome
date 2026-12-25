import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_LorentzDistance
import Mathlib.Analysis.Convex.Topology

/-! Central projection in the unit hyperboloid model. -/
set_option autoImplicit false

noncomputable section

namespace JointGeometry.KleinSpecs

open SmoothManifolds.AtlasData
open P202.ConnectionData P202.GeodesicData P202.MetricData P202.LeviCivitaData
open P202.ModelPolarData
open P202.HyperboloidData (Ambient Spatial)
open SpaceFormSpecs LorentzDistanceSpecs Set

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def spatialCoordinates (n : ℕ) : Spatial n ≃L[ℝ] E n :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm

abbrev Ball (n : ℕ) := ↥(Metric.ball (0 : E n) 1)

def project {n : ℕ} (p : Hyperboloid n) : E n :=
  p.val.2⁻¹ • spatialCoordinates n p.val.1

def lift {n : ℕ} (k : E n) : Ambient n :=
  (Real.sqrt (1 - ‖k‖ ^ 2))⁻¹ • ((spatialCoordinates n).symm k, 1)

def projectType := {n : ℕ} → Hyperboloid n → E n
def projectValue : projectType := @project

def liftType := {n : ℕ} → E n → Ambient n
def liftValue : liftType := @lift

/-- A smooth equivalence in the hyperboloid's global spatial chart and the
open ball's Euclidean coordinates. The maps in the original models have
the prescribed central projection and inverse as their underlying functions. -/
def diffeomorphismType : Prop :=
  ∀ n, ∃ f : Hyperboloid n ≃ Ball n,
    (∀ p, (f p).val = project p) ∧
    (∀ k, (f.symm k).val = lift k.val) ∧
    (∀ p, (f p).val =
      (Real.sqrt (1 + ‖spatialCoordinates n p.val.1‖ ^ 2))⁻¹ • spatialCoordinates n p.val.1) ∧
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Spatial n =>
      (Real.sqrt (1 + ‖spatialCoordinates n x‖ ^ 2))⁻¹ • spatialCoordinates n x) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (fun k : E n => (lift k).1) (Metric.ball 0 1)

/-- The ideal points of the section are the limit points on the unit sphere.
They are exactly the time-one representatives of its future null rays. -/
def idealEndpointsType : Prop :=
  ∀ {n : ℕ} (W : Submodule ℝ (Ambient n)), IsLorentzPlane W →
    closure (project '' {p : Hyperboloid n | p.val ∈ W}) ∩ Metric.sphere 0 1 =
      {k : E n | ((spatialCoordinates n).symm k, 1) ∈ W ∧
        lorentz ((spatialCoordinates n).symm k, 1) ((spatialCoordinates n).symm k, 1) = 0}

/-- Complete geodesic images project exactly to open Euclidean chords. -/
def geodesicLine_iffType : Prop :=
  ∀ {n : ℕ} {S : SmoothManifold n .euclidean (Hyperboloid n)}
    {g : RiemannianMetric S} {C : Connection (tangentBundle S)},
    HasProjectionChart S → IsInducedHyperboloidMetric g → IsLeviCivita g C →
    ∀ L : Set (Hyperboloid n), IsGeodesicLine g C L ↔
      ∃ u v : E n, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ u ≠ v ∧
        project '' L = openSegment ℝ u v

/-- Every finite interval of a complete geodesic, including a zero-length
interval, projects onto the Euclidean segment joining its projected endpoints. -/
def finiteSegmentType : Prop :=
  ∀ {n : ℕ} {S : SmoothManifold n .euclidean (Hyperboloid n)}
    {g : RiemannianMetric S} {C : Connection (tangentBundle S)},
    HasProjectionChart S → IsInducedHyperboloidMetric g → IsLeviCivita g C →
    ∀ γ : ℝ → Phase S, IsCompleteUnitSpeedGeodesic g C γ →
      ∀ a b : ℝ, a ≤ b →
        (fun t => project (γ t).1) '' Icc a b = segment ℝ (project (γ a).1) (project (γ b).1)

end JointGeometry.KleinSpecs
