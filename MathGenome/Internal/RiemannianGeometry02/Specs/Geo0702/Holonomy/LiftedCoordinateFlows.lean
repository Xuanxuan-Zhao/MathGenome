import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.FramePullback

set_option autoImplicit false
noncomputable section

namespace Specs.Geo0702.Holonomy.LiftedCoordinateFlows

open Set Bundle
open Geo0701.Specs.UniversalDeck (Total projection)
open _root_.SmoothManifolds (differential)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.CoveringData SmoothManifolds.BundleData
  SmoothManifolds.BundleMetricData SmoothManifolds.LieBracketData
open P202.ConnectionData
open Geo0702.FrameData Specs.Geo0702.Core.Frames Specs.Geo0702.Core.Principal
open Specs.Geo0702.Core.OrthogonalGroup (O dim)
open Specs.Geo0702.Holonomy.Horizontal Specs.Geo0702.Holonomy.Accessible
open Specs.Geo0702.Holonomy.FramePullback (orthogonalMatrix)
open Specs.Geo0702.Holonomy.LiftPlaques (frameProjection)
open Specs.Geo0702.Holonomy.OrbitData (flowDomain flowValue)

universe u v

/-- The two generating families use matching coordinate charts on whole sheets.
The maximal flows are compared on their actual domains, in both directions. -/
def ExistsLiftedCoordinateFlows : Prop :=
  ∀ {n r : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {p : M}
  {T : SmoothManifold n .euclidean (Total p)}
  {ι : Type v} {E : M → Type u}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
  {g : SmoothFiberMetric B} {L : SmoothManifold (dim r) .euclidean (ULift.{u} (O r))}
  {H : LieGroupStructure L},
  ∀ (hπ : IsSmoothCovering T S (projection p)),
    let P := P202.PullbackData.bundle B T (projection p) hπ.2.1
    letI := P.space.topology
    ∀ {g' : SmoothFiberMetric P.space.bundle}
      (hg : ∀ q, g'.form q = g.form (projection p q))
      (F : FramePrincipal (@orthogonalMatrix r) g (fun _ => True) L H)
      (F' : FramePrincipal (@orthogonalMatrix r) g' (fun _ => True) L H)
      {C : Connection B} {C' : Connection P.space.bundle}
      (ω : FrameConnection F C) (ω' : FrameConnection F' C'),
      letI := F.topology
      letI := F'.topology
      let f := frameProjection (hp := hπ.2.1) hg
      ∀ (hf : IsSmoothCovering F'.bundle.totalManifold F.bundle.totalManifold f),
        (∀ q v, v ∈ horizontalSpace F'.bundle ω'.connection q →
          differential F'.bundle.totalManifold F.bundle.totalManifold f hf.2.1 q v ∈
            horizontalSpace F.bundle ω.connection (f q)) →
        ∃ (X : CoordinateLiftFamily F ω) (Y : CoordinateLiftFamily F' ω')
          (a : ℕ → ℕ) (sheet : ℕ → OpenPartialHomeomorph (Total p) M),
          (∀ j, (sheet j).target = (X.charts (a j)).source) ∧
          (∀ j, EqOn (sheet j) (projection p) (sheet j).source) ∧
          (∀ j, Y.charts j = (sheet j).trans (X.charts (a j))) ∧
          (∀ i q, projection p q ∈ (X.charts i).source →
            ∃ j, a j = i ∧ q ∈ (sheet j).source) ∧
          (∀ j k, a j = a k →
            (sheet j).source = (sheet k).source ∨ Disjoint (sheet j).source (sheet k).source) ∧
          let idx : ℕ × Fin n → ℕ × Fin n := fun j => (a j.1, j.2)
          (∀ i t q, (t, q) ∈ flowDomain (Y.field i) →
            (t, f q) ∈ flowDomain (X.field (idx i)) ∧
              f (flowValue (Y.field i) t q) = flowValue (X.field (idx i)) t (f q)) ∧
          (∀ i t q, (t, f q) ∈ flowDomain (X.field i) →
            ∃ j, idx j = i ∧ (t, q) ∈ flowDomain (Y.field j) ∧
              f (flowValue (Y.field j) t q) = flowValue (X.field i) t (f q))

end Specs.Geo0702.Holonomy.LiftedCoordinateFlows
