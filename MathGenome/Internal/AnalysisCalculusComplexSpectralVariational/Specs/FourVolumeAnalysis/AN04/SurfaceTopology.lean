import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.Surfaces
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.SubgroupCoverConstruction
import Mathlib.Topology.Covering.Deck

open D12Complex.Surfaces FourVolumeAnalysis.AN04 Set
open scoped Topology
universe u v w
namespace Specs.FourVolumeAnalysis.AN04

def coordinateDisks_type : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (S : RiemannSurface X) (x : X)
    (N : Set X), N ∈ 𝓝 x → ∃ e ∈ S.atlas, x ∈ e.val.source ∧
      ∃ r : ℝ, 0 < r ∧ Metric.ball (e.val x) r ⊆ e.val.target ∧
        let U := e.val.symm '' Metric.ball (e.val x) r
        x ∈ U ∧ U ⊆ N ∧ IsOpen U ∧ IsSimplyConnected U

def surfaceConnectivity_type : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (_ : RiemannSurface X),
    LocallyPathConnectedSpace X ∧ PathConnectedSpace X ∧
      P202Specs.Topology.SemilocallySimplyConnected X

def comparisonBiholomorphic_type : Prop :=
  ∀ {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {S : RiemannSurface X} {T : RiemannSurface Y} {R : RiemannSurface Z}
    {p : X → Z} {q : Y → Z}, HolomorphicCovering S R p → HolomorphicCovering T R q →
      ∀ e : X ≃ₜ Y, q ∘ e = p → Biholomorphism S T e.toEquiv

def deckGroup_eq_type : Prop :=
  ∀ {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {S : RiemannSurface X} {T : RiemannSurface Y} {p : X → Y},
    HolomorphicCovering S T p →
      deckGroup S p = (deck p).map (MulAction.toPermHom (X ≃ₜ X) X)

end Specs.FourVolumeAnalysis.AN04
