import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ManifoldModels
import Mathlib.Topology.LocallyClosed

namespace Specs.Geo06.InjectiveShrinking

open Set Topology
open _root_.SmoothManifolds _root_.SmoothManifolds.ModelData

universe u v

/-- C06.11. The embedding of the restriction gives a homeomorphism onto its
image with the subspace topology. The source is an arbitrary topological space. -/
def injective_shrinkingType : Prop :=
  ∀ {U : Type u} {N : Type v} [TopologicalSpace U] [TopologicalSpace N]
    {n : ℕ} {kind : ModelKind} (_A : TopologicalManifold n kind N)
    (F : U → N) (S : Set U),
    Continuous F → IsEmbedding (fun s : S => F s) →
    IsLocallyClosed (F '' S) →
    (∀ s ∈ S, ∃ W : Set U, IsOpen W ∧ s ∈ W ∧ InjOn F W) →
    ∃ V : Set U, IsOpen V ∧ S ⊆ V ∧ InjOn F V

end Specs.Geo06.InjectiveShrinking
