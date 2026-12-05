import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OrientedFiberIntegral
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OutwardFirstOrientation

/-! Smoothness of the ray induced on the vertical boundary in D04.05. -/

set_option autoImplicit false

namespace Specs.Geo06.FiberStokesBoundaryRaySmoothness

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.BoundaryData
  _root_.SmoothManifolds.BoundaryRegularLevelData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.DifferentialData _root_.SmoothManifolds.BundleOperationsData
  _root_.SmoothManifolds.ConstantRankData
  _root_.SmoothManifolds.OrientationData _root_.SmoothManifolds.BoundaryOrientationData
open Specs.Geo06.TangentDifferential (differentialValue)
open Specs.Geo06.VerticalBundle Specs.Geo06.OrientedFiberIntegral

universe u

/-- An outward-first ray field on the actual vertical boundary is smooth.
The test in a source chart uses the strict negative last coordinate of the
ambient image of a vertical vector. -/
def boundary_ray_smoothType : Prop :=
  ∀ {m n : ℕ} {b : ModelKind} {E B : Type u}
    [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold (m + 1) .halfSpace E} {T : SmoothManifold n b B}
    {p : E → B} {hp : IsSmoothMap S T p}
    {V : VerticalTangentBundle S T p hp}
    {D : SmoothManifold ((m + 1) - 1) .euclidean (intrinsicBoundary S)}
    {hpD : IsSmoothMap D T (p ∘ Subtype.val)}
    {VD : VerticalTangentBundle D T (p ∘ Subtype.val) hpD}
    (hD : IsNaturalBoundaryStructure S D)
    (o : VerticalOrientation V) (hr : 0 < (m + 1) - n),
    letI := V.space.topology
    letI := VD.space.topology
    ∀ (P : PullbackBundle V.space.bundle D Subtype.val),
    letI := P.space.topology
    ∀ (J : SmoothBundleMorphism VD.space.bundle P.space.bundle),
      (∀ x v, (J.linearMap x v).val = differentialValue D S Subtype.val hD.1 x v.val) →
    ∀ (ρ : (x : intrinsicBoundary S) →
      Module.Ray ℝ (⋀[ℝ]^((m + 1) - 1 - n) ↥(verticalSpace D T (p ∘ Subtype.val) hpD x))),
      (∀ (x : intrinsicBoundary S) (c : ModelChart (m + 1) .halfSpace E),
        c ∈ S.smoothStructure.val → x.val ∈ c.source →
        ∀ (A : TangentSpace S x.val ≃ₗ[ℝ] Euclidean (m + 1)),
        IsChartCoordinates S x.val c A →
        (∃ v : verticalSpace S T p hp x.val, A v.val (Fin.last m) < 0) ∧
        (∀ (v : verticalSpace S T p hp x.val), A v.val (Fin.last m) < 0 →
          ∀ η, IsPositive (ρ x) η ↔ IsPositive (o.val x.val)
            (castExterior (show ((m + 1) - 1 - n) + 1 = (m + 1) - n by omega)
              (normalWedge (J.linearMap x) v η)))) →
      ∃ oD : VerticalOrientation VD, oD.val = ρ

end Specs.Geo06.FiberStokesBoundaryRaySmoothness
