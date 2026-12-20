import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Immersion.FundamentalData
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.ModelGeometry

set_option autoImplicit false

namespace Specs.Geo0702.Immersion.SpaceNecessity

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.BundleData
open P202.ConnectionData P202.MetricData P202.LeviCivitaData P202.GaussWeingartenData
open Specs.Geo0702.Core.Models (SpaceForm)
open Specs.Geo0702.Immersion.ImmersionData
open Specs.Geo0702.Immersion.FundamentalData (equationsValue)

universe u v w

/-- The metric, connection and second fundamental form on the actual normal bundle. -/
def inducedNormalData
    {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    {F : M → N} {i : SmoothImmersion S T F}
    {g : RiemannianMetric S} {h : RiemannianMetric T} (G : Geometry i g h) :
    letI := (normalSpace i G.ambientMetric G.splitting).topology
    NormalData (normalSpace i G.ambientMetric G.splitting).bundle := by
  letI := (normalSpace i G.ambientMetric G.splitting).topology
  exact ⟨G.normalMetric, G.normalConnection, G.normalMetricCompatible, G.secondFundamental,
    G.secondFundamental_symmetric, G.secondFundamental_smooth⟩

/-- Necessity for the data induced by every isometric immersion in the space form. -/
def InducedEquations : Prop :=
  ∀ {n k : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {g : RiemannianMetric S}
    {C : Connection (tangentBundle S)} (hC : IsLeviCivita g C)
    {c : ℝ} (Q : SpaceForm.{u} (n + k) c), 2 ≤ n + k →
    letI := Q.topology
    ∀ {F : M → Q.carrier} {i : SmoothImmersion S Q.manifold F} (G : Geometry i g Q.metric),
      letI := (normalSpace i G.ambientMetric G.splitting).topology
      equationsValue g C hC (inducedNormalData G) c

/-- Necessity for arbitrary prescribed normal data identified by a realization. -/
def RealizedEquations : Prop :=
  ∀ {n k : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {g : RiemannianMetric S}
    {C : Connection (tangentBundle S)} (hC : IsLeviCivita g C)
    {c : ℝ} (Q : SpaceForm.{u} (n + k) c), 2 ≤ n + k →
    letI := Q.topology
    ∀ {ι : Type v} {E : M → Type w} [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
      [TopologicalSpace (Bundle.TotalSpace (Euclidean k) E)]
      {B : SmoothVectorBundle S k ι E} {D : NormalData B}
      (_ : Realization g Q.metric D), equationsValue g C hC D c

end Specs.Geo0702.Immersion.SpaceNecessity
