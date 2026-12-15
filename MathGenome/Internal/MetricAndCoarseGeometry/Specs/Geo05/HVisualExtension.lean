import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HVisual
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HExtension
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HBoundaryFunctor
import Mathlib.Topology.Homeomorph.Defs

/-! Visual metrics and boundary extension, GEO-05 D01.05. -/

namespace Geo05.VisualExtensionSpec

open BoundaryMapSpec (IsBoundaryMap)
open EndpointSpaceSpec (boundaryTopology ofBoundary topology)
open ExtensionSpec (extendToEndpoints)
open HSlimSpec (Hyperbolic)
open RayClassSpec (RayBoundary)
open Specs.Geo05 (IsInverseUpToBoundedDistance IsQuasiIsometricEmbedding IsQuasiIsometry)

universe u v w

/-- All sufficiently small positive parameters give visual metrics with the
two-sided estimate for any choice of ray representatives. -/
def visualMetrics : Prop := HVisualSpec.exists_visualMetrics.{u}

/-- A quasi-isometric embedding induces a unique ray boundary map. This map is
an embedding and its extension is continuous at each boundary point. -/
def boundaryExtension : Prop :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    [ProperSpace X] [ProperSpace Y] {f : X → Y} (o : X) (p : Y),
    Hyperbolic X → Hyperbolic Y → IsQuasiIsometricEmbedding f →
    letI := boundaryTopology o
    letI := boundaryTopology p
    letI := topology o
    letI := topology p
    ∃ F : RayBoundary o → RayBoundary p,
      IsBoundaryMap f F ∧
      (∀ G : RayBoundary o → RayBoundary p, IsBoundaryMap f G → G = F) ∧
      Topology.IsEmbedding F ∧
      ∀ ξ : RayBoundary o, ContinuousAt (extendToEndpoints f F) (ofBoundary ξ)

def boundedDistance : Prop := BoundaryFunctorSpec.boundaryMap_eq_of_boundedDistance.{u, v}

def composition : Prop := BoundaryFunctorSpec.boundaryMap_comp.{u, v, w}

/-- The two maps of the boundary homeomorphism are induced by the quasi-isometry
and by a quasi-isometric coarse inverse. -/
def quasiIsometryBoundaryHomeomorph : Prop :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    [ProperSpace X] [ProperSpace Y] {f : X → Y} (o : X) (p : Y),
    Hyperbolic X → Hyperbolic Y → IsQuasiIsometry f →
    letI := boundaryTopology o
    letI := boundaryTopology p
    ∃ (g : Y → X) (e : RayBoundary o ≃ₜ RayBoundary p),
      IsQuasiIsometry g ∧ IsInverseUpToBoundedDistance f g ∧
      IsBoundaryMap f (e : RayBoundary o → RayBoundary p) ∧
      IsBoundaryMap g (e.symm : RayBoundary p → RayBoundary o)

end Geo05.VisualExtensionSpec
