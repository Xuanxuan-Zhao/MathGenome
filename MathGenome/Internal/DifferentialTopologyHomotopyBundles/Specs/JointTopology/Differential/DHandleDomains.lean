import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DSmoothHandle

namespace JointTopology.SmoothHandle
open SmoothManifolds ModelData MorseData HandleBlock
universe u

def domainsSpec : Prop :=
  ∀ {n k q : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold n a M} {f : M → ℝ} {p : M}
    (L : LocalModel S f p k q) (ε d : ℝ), Input L ε d →
    ∀ C : Cut L ε, C.s < d - ε → Nonempty (Stages L ε C)

end JointTopology.SmoothHandle
