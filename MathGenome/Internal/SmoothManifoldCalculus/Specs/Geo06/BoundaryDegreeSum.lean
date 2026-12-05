import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ProperMapDegree
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OutwardFirstOrientation
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Degree.Properties

/-! The boundary degree sum in GEO-06 C06.10. -/

set_option autoImplicit false
noncomputable section

namespace Specs.Geo06.BoundaryDegreeSum

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.BoundaryData _root_.SmoothManifolds.BoundaryOrientationData
  _root_.SmoothManifolds.OrientationData _root_.SmoothManifolds.MapClassData
  _root_.SmoothManifolds.DegreeComponentData

universe u

/-- The restriction to an actual connected component of the boundary is a proper
smooth map from a compact boundaryless manifold. -/
structure ComponentRestriction {n : ℕ} {a b : ModelKind} {W N : Type u}
    [TopologicalSpace W] [TopologicalSpace N]
    {S : SmoothManifold (n + 1) a W} (T : SmoothManifold n b N)
    {B : SmoothManifold n .euclidean (intrinsicBoundary S)} {q : Orientation B}
    {c : ConnectedComponents (intrinsicBoundary S)} (D : Geometry B q c)
    (G : W → N) : Prop where
  connected : ConnectedSpace (componentSet c)
  compact : CompactSpace (componentSet c)
  boundaryless : intrinsicBoundary D.manifold = ∅
  smooth : IsSmoothMap D.manifold T (fun p => G p.val.val)
  proper : IsProper (fun p : componentSet c => G p.val.val)

/-- The boundary and its component structures inherit their smooth structures
and orientations from the bulk. The sum uses the integer degrees of the actual
restrictions and has finitely many terms, including when the boundary is empty. -/
def boundary_degree_sumType : Prop :=
  ∀ {n : ℕ} {a b : ModelKind} {W N : Type u}
    [TopologicalSpace W] [TopologicalSpace N] [CompactSpace W] [ConnectedSpace N]
    (S : SmoothManifold (n + 1) a W) (T : SmoothManifold n b N)
    (hT : intrinsicBoundary T = ∅) (o : Orientation S) (r : Orientation T)
    (G : W → N), IsSmoothMap S T G →
    let A := IntrinsicBoundary.faceRestrictionAtlasValue (intrinsicBoundary S) S.smoothStructure.val
    Finite (ConnectedComponents (intrinsicBoundary S)) ∧
    ∃ (B : SmoothManifold n .euclidean (intrinsicBoundary S)) (q : Orientation B),
      B.topologicalManifold.atlas = A ∧ B.smoothStructure.val = maximalExtension (⊤ : ℕ∞) A ∧
      IsNaturalBoundary S B ∧ IsInducedOrientation o q ∧
      ∃ (D : ∀ c : ConnectedComponents (intrinsicBoundary S), Geometry B q c)
        (h : ∀ c, ComponentRestriction T (D c) G),
        (∑ᶠ c, ProperMapDegree.degreeValue (h c).boundaryless hT (D c).orientation r
          (fun p => G p.val.val) (h c).smooth (h c).proper) = 0

end Specs.Geo06.BoundaryDegreeSum
