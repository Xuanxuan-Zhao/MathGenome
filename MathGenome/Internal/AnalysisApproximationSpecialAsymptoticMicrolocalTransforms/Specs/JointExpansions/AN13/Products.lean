import Mathlib.Topology.ContinuousMap.StoneWeierstrass

namespace Specs.JointExpansions.AN13

/-- Product-function part of Corollary 3.6, with the span identified as a
separating star algebra. The continuous map topology here is uniform. -/
def productSpanDense : Prop :=
  ∀ {ι : Type*} [Fintype ι] (K : ι → Type*) [∀ i, TopologicalSpace (K i)]
    [∀ i, CompactSpace (K i)] [∀ i, T2Space (K i)] (𝕂 : Type*) [RCLike 𝕂],
    ∃ A : StarSubalgebra 𝕂 C((∀ i, K i), 𝕂),
      A.toSubalgebra.toSubmodule = Submodule.span 𝕂
        {g | ∃ f : ∀ i, C(K i, 𝕂), ∀ x : ∀ i, K i, g x = ∏ i, f i (x i)} ∧
      A.toSubalgebra.SeparatesPoints ∧ Dense (A : Set C((∀ i, K i), 𝕂))

end Specs.JointExpansions.AN13
