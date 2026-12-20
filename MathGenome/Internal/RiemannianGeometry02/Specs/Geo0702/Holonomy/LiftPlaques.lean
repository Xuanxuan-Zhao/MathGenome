import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.Accessible
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.UniversalCover

set_option autoImplicit false
noncomputable section

namespace Specs.Geo0702.Holonomy.LiftPlaques

open Set Bundle _root_.Geo0702
open Geo0701.Specs.UniversalDeck (Total projection distinguished)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.MapClassData
  _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.BundleMetricData
  _root_.SmoothManifolds.LieBracketData
  _root_.SmoothManifolds.CoveringData
open _root_.SmoothManifolds.VectorFieldData (IsLocalDiffeomorphism)
open P202.ConnectionData
open Geo0702.FrameData Specs.Geo0702.Core.Frames Specs.Geo0702.Core.Principal
open Specs.Geo0702.Core.OrthogonalGroup (Mat O dim)
open Specs.Geo0702.Core.Bundles (IsMetricCompatibleValue)
open Specs.Geo0702.Holonomy.Accessible Specs.Geo0702.Holonomy.OrbitData
  Specs.Geo0702.Holonomy.Horizontal
open Specs.Geo0702.Holonomy.LoopSets (fiberOrthogonalGroupValue restrictedHolonomyValue)
open scoped Matrix

universe u v

/-- The path-class covering criterion with the lifted loop retaining the same
compact parameter interval and its piecewise smooth regularity. -/
def ClosedLiftExists : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M} {p : M}
    {T : SmoothManifold n .euclidean (Total p)},
    IsSmoothCovering T S (projection p) →
    ∀ {a b : ℝ} (γ : BasedLoop S a b p),
      (∃ δ : BasedLoop T a b (distinguished p).val,
        ∀ t, projection p (δ.val t) = γ.val t) ↔ γ.NullHomotopic

/-- An orthonormal frame bundle with its coordinate generators and the actual
immersed orbit manifolds. Each orbit has the properties proved in the
accessible-leaf theorem. -/
structure OrbitPresentation {n r : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
    (g : SmoothFiberMetric B) (C : Connection B)
    (hC : IsMetricCompatibleValue C g.form) where
  groupManifold : SmoothManifold (dim r) .euclidean (ULift.{u} (O r))
  groupStructure : LieGroupStructure groupManifold
  frameBundle : FramePrincipal (fun h : ULift.{u} (O r) => (h.down : Mat r))
    g (fun _ => True) groupManifold groupStructure
  frameConnection : FrameConnection frameBundle C
  generators : CoordinateLiftFamily frameBundle frameConnection
  atlas : letI := frameBundle.topology
    (q : {q : FrameTotal g // True}) → OrbitAtlas.Atlas generators.field q
  horizontalPaths : ∀ q, LiftsHorizontalPaths generators q (atlas q)
  endpoints : ∀ q, HorizontalEndpoints generators q
  projectionSubmersion : ∀ q, Projection generators q (atlas q)
  holonomyFibre : ∀ q, HolonomyFiber generators q hC

/-- The canonical projection keeps the linear frame and changes its base
point by the covering projection. -/
def frameProjection {n r : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {p : M} {T : SmoothManifold n .euclidean (Total p)}
    {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
    {g : SmoothFiberMetric B} {hp : IsSmoothMap T S (projection p)}
    : let P := P202.PullbackData.bundle B T (projection p) hp
      letI := P.space.topology
      ∀ {g' : SmoothFiberMetric P.space.bundle},
        (∀ q, g'.form q = g.form (projection p q)) →
        {q : FrameTotal g' // True} → {q : FrameTotal g // True} := by
  dsimp only
  intro g' hg q
  exact ⟨⟨projection p q.val.1, ⟨q.val.2.val, by
    rw [← hg q.val.1]
    exact q.val.2.property⟩⟩, trivial⟩

/-- The upstairs based fibre maps injectively and locally diffeomorphically
onto the restricted holonomy frames in the intrinsic downstairs fibre. -/
def CompareAccessibleOrbits : Prop :=
  ∀ {n r : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (p : M)
    {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
    (g : SmoothFiberMetric B) (C : Connection B)
    (hC : IsMetricCompatibleValue C g.form),
    ∃ (T : SmoothManifold n .euclidean (Total p)) (hπ : IsSmoothCovering T S (projection p))
      (hsc : SimplyConnectedSpace (Total p)),
      T.smoothStructure.val =
        maximalExtension (⊤ : ℕ∞) (liftedAtlas S.smoothStructure.val (projection p)) ∧
      letI := hsc
      let P := P202.PullbackData.bundle B T (projection p) hπ.2.1
      letI := P.space.topology
      ∃ (g' : SmoothFiberMetric P.space.bundle) (C' : Connection P.space.bundle)
        (hg : ∀ q, g'.form q = g.form (projection p q))
        (hC' : IsMetricCompatibleValue C' g'.form),
        P202.PullbackData.IsPullback B C (projection p) hπ.2.1 P C' ∧
        ∃ A : OrbitPresentation g C hC, ∃ A' : OrbitPresentation g' C' hC',
          letI := A.frameBundle.topology
          letI := A'.frameBundle.topology
          let πF := frameProjection (hp := hπ.2.1) hg
          ∀ (u' : {q : FrameTotal g' // True})
            (hu' : u'.val.1 = (distinguished p).val),
            let u := πF u'
            let D := A.atlas u
            let D' := A'.atlas u'
            letI := D.topology
            letI := D'.topology
            ∃ hMaps : MapsTo πF (orbit A'.generators.field u') (orbit A.generators.field u),
              let Q := orbit A.generators.field u
              let Q' := orbit A'.generators.field u'
              let f : Q' → Q := fun q => ⟨πF q.val, hMaps q.property⟩
              IsLocalDiffeomorphism D'.manifold D.manifold f ∧
              let V : Set Q := {q | q.val.val.1 = p}
              let V' : Set Q' := {q | q.val.val.1 = (distinguished p).val}
              ∃ (hV : MapsTo f V' V)
                (R : SmoothManifold
                  (Module.finrank ℝ (distribution A.generators.field u) - n) .euclidean V)
                (R' : SmoothManifold
                  (Module.finrank ℝ (distribution A'.generators.field u') - n) .euclidean V'),
                IsSmoothEmbedding R D.manifold Subtype.val ∧
                IsSmoothEmbedding R' D'.manifold Subtype.val ∧
                let fV : V' → V := fun q => ⟨f q.val, hV q.property⟩
                IsLocalDiffeomorphism R' R fV ∧ Function.Injective fV ∧
                IsOpen (range fV) ∧
                (fun q : V' => (fV q).val.val) '' univ =
                  {q | ∃ k : ULift.{u} (O r), A.frameBundle.bundle.action.act u k = q ∧
                    ∃ J : fiberOrthogonalGroupValue (g.form p),
                      J ∈ restrictedHolonomyValue C g hC p ∧
                      ∀ z : Euclidean r,
                        (J : E p ≃ₗ[ℝ] E p)
                          (cast (congrArg E (show u.val.1 = p from
                            (congrArg (projection p) hu').trans (distinguished p).property))
                            (u.val.2.val z)) =
                          cast (congrArg E (show u.val.1 = p from
                            (congrArg (projection p) hu').trans (distinguished p).property))
                            (u.val.2.val ((k.down : Mat r) *ᵥ z))}

end Specs.Geo0702.Holonomy.LiftPlaques
