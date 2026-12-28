import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DSmoothHandle

namespace JointTopology.SmoothHandle
open SmoothManifolds ModelData HandleBlock
universe u

def collarDataType : Prop :=
  ∀ {n k q : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold n a M} {f : M → ℝ} {p : M}
    (L : LocalModel S f p k q) (ε d : ℝ), Input L ε d →
    ∀ C : Cut L ε, C.s < d - ε → ∀ D : Stages L ε C, Nonempty (CollarData L ε d D)

end JointTopology.SmoothHandle
