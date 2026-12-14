import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.DeckGroup
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Foundations.Atlases

namespace Geo0701.Specs.UniversalDeck

open P202Specs.Topology
open SmoothManifolds.AtlasData
universe u
noncomputable section

/-- The path-class model of the universal cover, with its sheet topology. -/
abbrev Total {M : Type u} [TopologicalSpace M] (b : M) :=
  SubgroupCover b (⊥ : Subgroup (Pi1 M b))

/-- The endpoint projection in the path-class model. -/
abbrev projection {M : Type u} [TopologicalSpace M] (b : M) : Total b → M :=
  SubgroupCover.endpoint ⊥

/-- The fiber over the basepoint is pointed by the constant path. -/
def distinguished {M : Type u} [TopologicalSpace M] (b : M) :
    Fiber (projection b) b :=
  ⟨SubgroupCover.basepoint ⊥, rfl⟩

def UniversalCover : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (_ : SmoothManifold n .euclidean M) (b : M),
    Covering (projection b) ∧ SimplyConnectedSpace (Total b)

def DeckEquivalence : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (_ : SmoothManifold n .euclidean M) (b : M),
    ∃ Φ : Pi1 M b ≃* DeckGroup (projection b),
      (∀ a, deckFiber (projection b) b (Φ a) (distinguished b) =
        fiberAction (projection b) b (distinguished b) a) ∧
      (∀ c : SourcePath b b, (Φ (loopClass c)).val (distinguished b).val =
        SubgroupCover.mk ⊥ c)

def DeckFree : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (_ : SmoothManifold n .euclidean M) (b : M)
    (F : DeckGroup (projection b)) (x : Total b),
    F.val x = x → F = 1

def DiscreteFiber : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (_ : SmoothManifold n .euclidean M) (b y : M),
    DiscreteTopology (Fiber (projection b) y)

end
end Geo0701.Specs.UniversalDeck
