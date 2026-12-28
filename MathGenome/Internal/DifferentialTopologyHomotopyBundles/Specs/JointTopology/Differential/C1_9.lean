import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DDiagonal
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DMapTopology

namespace JointTopology.Differential
open SmoothManifolds SmoothManifolds.ModelData
universe u

def relativePairType : Prop :=
  ∀ {m n k : ℕ} {a b c : ModelKind} {X Y Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (A : Manifold m a X) (B : Manifold n b Y) (T : Manifold k c Z),
    IsBoundaryless A → IsBoundaryless B → IsBoundaryless T →
    CompactSpace X → CompactSpace Y →
    ∀ (f : X → Z) (g : Y → Z) (hf : IsSmooth A T f), IsSmooth B T g →
    ∀ C : Set X, IsClosed C → (∀ x ∈ C, ∀ y, Diagonal.SumAt A B T f g x y) →
    ∀ W ∈ @nhds _ (smoothTopology A T) (show SmoothMaps A T from ⟨f,hf⟩),
    ∃ h : SmoothMaps A T, h ∈ W ∧ (∀ x y, Diagonal.SumAt A B T h.val g x y) ∧
      ∃ V : Set X, IsOpen V ∧ C ⊆ V ∧ Set.EqOn h.val f V ∧
        ∃ H, IsSmoothHomotopy A T f h.val H ∧ ∀ t : unitInterval, ∀ x ∈ V, H (t,x) = f x

end JointTopology.Differential
