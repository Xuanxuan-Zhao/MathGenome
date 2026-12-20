import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Principal
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.ConnectionForms

set_option autoImplicit false
noncomputable section

namespace Specs.Geo0702.Holonomy.PrincipalHorizontalLift

open Set Bundle
open _root_.SmoothManifolds (ModelKind differential)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.LieBracketData
open _root_.SmoothManifolds.MapData
open _root_.SmoothManifolds.FrameData (VectorSmoothAt)
open P202.ConnectionData
open Specs.Geo0702.Core.Principal

universe u

def ProjectionSurjective : Prop :=
  ∀ {n d : ℕ} {a : ModelKind} {M G P : Type u}
    [TopologicalSpace M] [TopologicalSpace G] [TopologicalSpace P] [Group G]
    {S : SmoothManifold n a M} {L : SmoothManifold d .euclidean G}
    {H : LieGroupStructure L},
    ∀ (D : SmoothPrincipalBundle S L H P) (p : P),
      Function.Surjective (differential D.totalManifold S D.proj D.smooth_proj p)

def FundamentalProjectsToZero : Prop :=
  ∀ {n d : ℕ} {a : ModelKind} {M G P : Type u}
    [TopologicalSpace M] [TopologicalSpace G] [TopologicalSpace P] [Group G]
    {S : SmoothManifold n a M} {L : SmoothManifold d .euclidean G}
    {H : LieGroupStructure L},
    ∀ (D : SmoothPrincipalBundle S L H P) (p : P) (v : PrincipalLieAlgebra L),
      differential D.totalManifold S D.proj D.smooth_proj p (principalFundamental D p v) = 0

def RightDifferentialProjects : Prop :=
  ∀ {n d : ℕ} {a : ModelKind} {M G P : Type u}
    [TopologicalSpace M] [TopologicalSpace G] [TopologicalSpace P] [Group G]
    {S : SmoothManifold n a M} {L : SmoothManifold d .euclidean G}
    {H : LieGroupStructure L},
    ∀ (D : SmoothPrincipalBundle S L H P) (p : P) (h : G)
      (v : TangentSpace D.totalManifold p),
      (D.proj_act p h) ▸
        differential D.totalManifold S D.proj D.smooth_proj (D.action.act p h)
          (principalRightDifferential D h p v) =
      differential D.totalManifold S D.proj D.smooth_proj p v

/-- The actual horizontal projection is a linear equivalence. Its inverse is
right equivariant and sends arbitrary smooth local base fields to smooth lifts. -/
def HorizontalLift : Prop :=
  ∀ {n d : ℕ} {a : ModelKind} {M G P : Type u}
    [TopologicalSpace M] [TopologicalSpace G] [TopologicalSpace P] [Group G]
    {S : SmoothManifold n a M} {L : SmoothManifold d .euclidean G}
    {H : LieGroupStructure L},
    ∀ (D : SmoothPrincipalBundle S L H P) (conn : PrincipalConnection D),
    ∃ E : ∀ p : P, horizontalSpace D conn p ≃ₗ[ℝ] TangentSpace S (D.proj p),
      (∀ p v, E p v = differential D.totalManifold S D.proj D.smooth_proj p v.val) ∧
      (∀ (p : P) (h : G) (x : TangentSpace S (D.proj p)),
        principalRightDifferential D h p ((E p).symm x).val =
          ((E (D.action.act p h)).symm ((D.proj_act p h).symm ▸ x)).val) ∧
      ((∀ (Y : Field D.totalManifold) p,
          VectorSmoothAt D.totalManifold.smoothStructure.val (fun q =>
            principalLieCoordinates L (principalOneForm D conn.form q (Y.val q))) p) →
        ∀ {U : Set M} {hU : IsOpen U} (X : LocalSection (tangentBundle S) U hU),
          ManifoldSmooth (openSubsetAtlas D.totalManifold.smoothStructure.val
            (D.proj ⁻¹' U) (hU.preimage D.continuous_proj))
            (tangentBundle D.totalManifold).totalManifold.smoothStructure.val
            (fun p => (⟨p.val, ((E p.val).symm (X.val ⟨D.proj p.val, p.property⟩)).val⟩ :
              TotalSpace (Euclidean (n + d)) (TangentSpace D.totalManifold))))

end Specs.Geo0702.Holonomy.PrincipalHorizontalLift
