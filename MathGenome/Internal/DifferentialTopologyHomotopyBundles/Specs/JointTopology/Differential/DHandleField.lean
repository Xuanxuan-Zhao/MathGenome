import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DSmoothHandle

namespace JointTopology.SmoothHandle
open SmoothManifolds ModelData HandleData HandleBlock TangentBundleData VectorFieldData
  MaximalFlowData Set
universe u

structure FlowData {n k q : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold n a M} {f : M → ℝ} {p : M}
    (L : LocalModel S f p k q) (ε : ℝ) (C : Cut L ε) where
  U : Set M
  isOpen : IsOpen U
  contains : C.K ⊆ U
  interior : Disjoint U (boundary S)
  manifold : Manifold n .euclidean U
  induced : ∀ x, matchesAt (charts manifold) (charts S) Subtype.val x
  bundle : TangentBundleStructure manifold
  X : SmoothField bundle
  F : CurveFamily U
  maximal : IsMaximalFamily X F
  data : Shell.Data manifold F (Subtype.val ⁻¹' C.K) (Subtype.val ⁻¹' frontier C.Y)
    (fun x => f x.val) (f p + ε)

def flowDataType : Prop :=
  ∀ {n k q : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold n a M} {f : M → ℝ} {p : M}
    (L : LocalModel S f p k q) (ε d : ℝ), Input L ε d →
    ∀ C : Cut L ε, C.s < d - ε → Nonempty (FlowData L ε C)

end JointTopology.SmoothHandle
