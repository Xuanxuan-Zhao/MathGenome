import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Parabolic

open scoped Manifold
namespace IndexGeometry.GEO12.Parabolic.Reference
open Geometry

def MetricOnOpen {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
    (D : E.Connection) (h : E.Metric) : Prop :=
  ∀ U : Set M, IsOpen U → ∀ s u : Sec E, E.SectionOn U s → E.SectionOn U u →
    ∀ x ∈ U, ∀ v : Tangent M x,
      mfderiv M.model 𝓘(ℝ, K) (fun y => h.h y (s y) (u y)) x v =
        h.h x (covD D s x v) (u x) + h.h x (s x) (covD D u x v)

end IndexGeometry.GEO12.Parabolic.Reference

namespace Specs.IndexGeometry.GEO12.Parabolic
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Parabolic

def compatibleExistsType : Prop :=
  ∀ {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K},
    0 < M.dim → 0 < E.rank → Systems.Background E →
    ∃ (h : E.Metric) (D : E.Connection), Reference.MetricOnOpen D h

end Specs.IndexGeometry.GEO12.Parabolic
