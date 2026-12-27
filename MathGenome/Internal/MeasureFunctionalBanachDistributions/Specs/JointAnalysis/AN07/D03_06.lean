import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TensorMaps

open scoped TensorProduct
namespace JointAnalysis.AN07.D03_06Spec
open TensorTopologySpec D03_01Spec ExpandedFA.P1

universe u v w x y
def functoriality : Prop := TensorMapsSpec.continuous_map.{u,v,w,x,y}

def restriction : Prop :=
  ∀ {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F]
    [Module 𝕜 E] [Module 𝕜 F] [TopologicalSpace E] [TopologicalSpace F]
    [IsTopologicalAddGroup E] [IsTopologicalAddGroup F]
    (M : Submodule 𝕜 E) (N : Submodule 𝕜 F)
    (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F), Continuous p → Continuous q →
    ∀ u : M ⊗[𝕜] N,
      injectiveValue p q (TensorProduct.map M.subtype N.subtype u) =
        injectiveValue (p.comp M.subtype) (q.comp N.subtype) u

def embedding : Prop :=
  ∀ {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F]
    [Module 𝕜 E] [Module 𝕜 F] [Module ℝ E] [Module ℝ F]
    [IsScalarTower ℝ 𝕜 E] [IsScalarTower ℝ 𝕜 F]
    [TopologicalSpace E] [TopologicalSpace F] [T2Space E] [T2Space F],
    LCS 𝕜 E → LCS 𝕜 F → ∀ (M : Submodule 𝕜 E) (N : Submodule 𝕜 F),
    Topology.IsEmbedding (X := Space false 𝕜 M N) (Y := Space false 𝕜 E F)
      (fun u => (TensorProduct.map M.subtype N.subtype u : Space false 𝕜 E F))

end JointAnalysis.AN07.D03_06Spec
