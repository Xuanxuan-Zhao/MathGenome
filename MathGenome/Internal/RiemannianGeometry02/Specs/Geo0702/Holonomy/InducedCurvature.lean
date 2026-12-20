import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.Induced
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.BundleCurvature

set_option autoImplicit false

noncomputable section

namespace Specs.Geo0702.Holonomy.InducedCurvature

open _root_.SmoothManifolds (ModelKind differential)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.BundleOperationsData _root_.SmoothManifolds.LieBracketData
open _root_.Specs.Geo0702.Core.Principal _root_.Specs.Geo0702.Core.AssociatedBundle
  _root_.Specs.Geo0702.Core.BundleCurvature
open _root_.Specs.Geo0702.Holonomy.PrincipalDifferential
open _root_.Specs.Geo0702.Holonomy.Induced (LocalExpression representative)
open _root_.P202.ConnectionData

universe u

/-- The curvature tensor of the induced connection, evaluated in the
trivialization determined by any smooth local principal section. -/
def curvatureType : Prop :=
  ∀ {n d r : ℕ} {a : ModelKind} {M P G F : Type u}
    [TopologicalSpace M] [TopologicalSpace P] [TopologicalSpace G] [Group G]
    {S : SmoothManifold n a M} {L : SmoothManifold d .euclidean G} {H : LieGroupStructure L}
    {𝕜 : Type} [RCLike 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {D : SmoothPrincipalBundle S L H P} {R : Representation 𝕜 G F}
    {e : F ≃L[ℝ] Euclidean r} (A : SmoothRealization D.toPrincipalBundle R S e)
    (ω : PrincipalConnection D) (ρ : SmoothAlgebraRepresentation L (Module.End ℝ F)),
    Specs.Geo0702.Holonomy.Induced.Represents R ρ →
    letI := A.topology
    letI := A.addCommGroup
    letI := A.module
    ∀ (C : Connection A.bundle) (K : Tensor A.bundle),
      Represents C K → LocalExpression A ω ρ C →
      ∀ (U : Set M) (hU : IsOpen U) (σ : U → P)
        (hσ : IsSmoothMap (openManifold S U hU) D.totalManifold σ)
        (hπ : ∀ p : U, D.proj (σ p) = p.val)
        (hι : IsSmoothMap (openManifold S U hU) S (Subtype.val : U → M))
        (p : U) (x y : TangentSpace (openManifold S U hU) p) (v : F),
        let i := differential _ S Subtype.val hι p
        let j := differential _ D.totalManifold σ hσ p
        K.val p.val (i x) (i y) (hπ p ▸ representative A (σ p) v) =
          (hπ p ▸ representative A (σ p)
            (representationDifferential ρ
              (principalFormEval D (principalCurvature D ω) (σ p) ![j x, j y]) v))

end Specs.Geo0702.Holonomy.InducedCurvature
