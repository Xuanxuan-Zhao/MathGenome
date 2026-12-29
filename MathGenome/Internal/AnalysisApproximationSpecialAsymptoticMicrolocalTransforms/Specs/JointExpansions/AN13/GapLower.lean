import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Greedy

namespace Specs.JointExpansions.AN13

universe u

def coordinateWidth_lower : Prop :=
  ∀ (𝕂 : Type u) [RCLike 𝕂] (k : ℕ),
    let m : ℕ := 2 ^ k
    1 / (8 * Real.sqrt m) ≤ kolmogorovWidth 𝕂
      (Set.range (fun i : Fin (2 * m) => Pi.single i (1 : 𝕂))) m

end Specs.JointExpansions.AN13
