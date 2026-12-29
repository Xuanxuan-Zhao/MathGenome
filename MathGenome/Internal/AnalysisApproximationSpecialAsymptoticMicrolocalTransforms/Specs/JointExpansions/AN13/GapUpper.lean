import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Greedy
import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
import Mathlib.Analysis.Normed.Group.Constructions

namespace Specs.JointExpansions.AN13

universe u

def exists_sign_unitary : Prop :=
  ∀ (𝕂 : Type u) [RCLike 𝕂] (m k : ℕ), m = 2 ^ k →
    ∃ U : Matrix (Fin m) (Fin m) 𝕂, U ∈ unitary _ ∧
      ∀ i j, U i j = ((Real.sqrt m : ℝ) : 𝕂)⁻¹ ∨
        U i j = -((Real.sqrt m : ℝ) : 𝕂)⁻¹

def coordinate_width_upper : Prop :=
  ∀ (𝕂 : Type u) [RCLike 𝕂] (m k : ℕ), m = 2 ^ k →
    kolmogorovWidth 𝕂 (Set.range (fun i : Fin (2 * m) => Pi.single i (1 : 𝕂))) m ≤
      1 / Real.sqrt m

end Specs.JointExpansions.AN13
