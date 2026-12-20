import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.AttainableGerms
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.RadialIsometry

set_option autoImplicit false

noncomputable section

namespace Specs.Geo0702.Holonomy.GermSheets

open Set
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.MetricData P202.ExponentialData P202.CompletenessData P202.LocalDevelopmentData
open P202.Geometry.GlobalSpaceFormDevelopment
open Specs.Geo0702.Core.Geodesics Specs.Geo0702.Holonomy.PartnerData
open Specs.Geo0702.Holonomy.AttainableGerms

universe u

/-- Over each source normal ball the attainable germ projection has open sheets
given by the radial local isometries, indexed by the attainable center pairs. -/
def AttainableGermSheets : Prop :=
  ∀ {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    [ConnectedSpace M] [ConnectedSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold n .euclidean N}
    (g : RiemannianMetric S) (h : RiemannianMetric T),
    LengthMetricComplete g → LengthMetricComplete h →
    ∀ {p : M} {q : N} (I : TangentIsometry g h p q),
    AttainableCurvatureAgreement I →
    ∀ (x : M) (E : TangentSpace S x ≃ₗ[ℝ] Euclidean n),
    IsOrthonormalCoordinates g x E →
    ∀ (r : ℝ) (d : ModelChart n .euclidean M),
    IsNormalChart g (riemannianGeodesicFamilyValue g) x E r d →
    let Index := {b : Σ y : N, TangentIsometry g h x y // Attainable I x b.1 b.2}
    letI := attainableGermTopologyValue I
    ∃ (f : Index → LocalRepresentative g h)
      (dom : ∀ i, (f i).domain = d.source)
      (sheet : Index → d.source → attainableGermSpaceValue I),
      (∀ i, EqOn (f i).toFun
          (development (riemannianGeodesicFamilyValue h) x i.val.1 i.val.2.val E d) d.source ∧
        HasCenterData (f i).toFun x i.val.1 i.val.2.val ∧
        Topology.IsOpenEmbedding (sheet i) ∧
        ∀ z : d.source, (sheet i z).val = (f i).sectionMap ⟨z.val, (dom i).symm ▸ z.property⟩ ∧
          attainableGermProjectionValue (sheet i z) = z.val) ∧
      ∀ a : attainableGermSpaceValue I, attainableGermProjectionValue a ∈ d.source →
        ∃! i : Index, a ∈ range (sheet i)

end Specs.Geo0702.Holonomy.GermSheets
