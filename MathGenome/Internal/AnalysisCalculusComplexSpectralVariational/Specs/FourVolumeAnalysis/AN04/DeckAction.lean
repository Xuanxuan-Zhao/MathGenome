import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.SurfaceTopology
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.DeckGroup

open D12Complex.Surfaces FourVolumeAnalysis.AN04 P202Specs.Topology
universe u v
namespace Specs.FourVolumeAnalysis.AN04

/-- The loop acts on the chosen lift by its lifted endpoint.
The multiplication on Pi1 traverses the left factor first. -/
def deckAction_type : Prop :=
  ∀ {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {S : RiemannSurface X} {T : RiemannSurface Y} {p : X → Y} {x : X} {y : Y}
    (hp : PointedUniversalCovering S T p x y),
    (∃ Φ : Pi1 Y y ≃* deckGroup S p,
      ∀ g, (Φ g).val x = (fiberAction p y ⟨x, hp.2⟩ g).val) ∧
    (∀ a : X, ∀ F : deckGroup S p, F.val a = a → F = 1) ∧
    (∀ a b : X, p a = p b → ∃ F : deckGroup S p, F.val a = b)

end Specs.FourVolumeAnalysis.AN04
