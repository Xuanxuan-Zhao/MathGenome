import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Best
import Mathlib.Analysis.InnerProductSpace.Orthonormal

open scoped InnerProductSpace

namespace Specs.JointExpansions.AN13
universe u v w

def finiteProjection : Prop :=
  ∀ (𝕜 : Type u) (H : Type v) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {ι : Type w} (e : ι → H),
    Orthonormal 𝕜 e → ∀ (s : Finset ι) (f : H),
      let V := Submodule.span 𝕜 (e '' (s : Set ι))
      let p := ∑ i ∈ s, ⟪e i, f⟫_𝕜 • e i
      IsBest f (V : Set H) p ∧ (∀ q, IsBest f (V : Set H) q → q = p) ∧
        ‖f - p‖ ^ 2 = ‖f‖ ^ 2 - ∑ i ∈ s, ‖⟪e i, f⟫_𝕜‖ ^ 2

end Specs.JointExpansions.AN13
