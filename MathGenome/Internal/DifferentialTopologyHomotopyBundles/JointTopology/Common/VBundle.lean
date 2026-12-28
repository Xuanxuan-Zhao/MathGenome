import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.VBundle

noncomputable section
open scoped TensorProduct
namespace JointTopology

/- Public aliases for the shared bundle definitions. -/
namespace Bundles
abbrev VBundle := @JointTopology.VBundle
abbrev Total := @JointTopology.VBundle.Total
abbrev proj := @JointTopology.VBundle.proj
abbrev rank := @JointTopology.VBundle.rank
abbrev standard := @JointTopology.VBundle.standard
abbrev MapOver := @JointTopology.VBundle.MapOver
abbrev Iso := @JointTopology.VBundle.Iso
abbrev trivial := @JointTopology.VBundle.trivial
abbrev pullback := @JointTopology.VBundle.pullback
abbrev sum := @JointTopology.VBundle.sum
abbrev hom := @JointTopology.VBundle.hom
abbrev scalar := @JointTopology.VBundle.scalar
abbrev dual := @JointTopology.VBundle.dual
abbrev tensor := @JointTopology.VBundle.tensor
abbrev tensorEquiv := @JointTopology.VBundle.tensorEquiv
abbrev Metric := @JointTopology.VBundle.Metric
abbrev underlyingReal := @JointTopology.VBundle.underlyingReal
end Bundles

namespace VBundle

theorem tensorEquiv_tmul {𝕜 : Type} [RCLike 𝕜] {X : Type*} [TopologicalSpace X]
    (V W : VBundle 𝕜 X) (x : X) (v : V.E x) (w : W.E x) (φ : V.dual.E x) :
    let t : V.dual.E x →L[𝕜] W.E x := V.tensorEquiv W x (v ⊗ₜ[𝕜] w)
    let l : V.E x →L[𝕜] 𝕜 := φ
    t φ = l v • w := by
  rfl

end VBundle
end JointTopology
