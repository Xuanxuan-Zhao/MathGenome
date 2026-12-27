import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.NuclearMap
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! Bounded composition of nuclear maps, following AN07-D01-10. -/

namespace JointAnalysis.AN07

universe u v w a b

variable {𝕜 : Type u} [RCLike 𝕜]
    {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    {U : Type a} [NormedAddCommGroup U] [NormedSpace 𝕜 U] [CompleteSpace U]
    {V : Type b} [NormedAddCommGroup V] [NormedSpace 𝕜 V] [CompleteSpace V]
    {T : X →L[𝕜] Y}

/-- Composing each term gives a representation with the two operator norm bounds. -/
theorem IsNuclearRepresentation.comp {φ : ℕ → X →L[𝕜] 𝕜} {y : ℕ → Y}
    (h : IsNuclearRepresentation T φ y) (A : U →L[𝕜] X) (B : Y →L[𝕜] V) :
    IsNuclearRepresentation (B.comp (T.comp A)) (fun j => (φ j).comp A) (fun j => B (y j)) ∧
    nuclearCost (fun j => (φ j).comp A) (fun j => B (y j)) ≤ ‖B‖ * nuclearCost φ y * ‖A‖ := by
  have bound (j : ℕ) :
      ‖(φ j).comp A‖ * ‖B (y j)‖ ≤ ‖B‖ * (‖φ j‖ * ‖y j‖) * ‖A‖ := by
    calc
      _ ≤ (‖φ j‖ * ‖A‖) * (‖B‖ * ‖y j‖) :=
        mul_le_mul ((φ j).opNorm_comp_le A) (B.le_opNorm (y j)) (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = _ := by ac_rfl
  have major := (h.1.hasSum.mul_left ‖B‖).mul_right ‖A‖
  have hs := Summable.of_nonneg_of_le
    (fun j => mul_nonneg (norm_nonneg _) (norm_nonneg _)) bound major.summable
  refine ⟨⟨hs, ?_⟩, hasSum_le bound hs.hasSum major⟩
  intro x
  simpa only [Function.comp_def, map_smul, ContinuousLinearMap.comp_apply] using
    (h.2 (A x)).map B B.continuous

/-- Nuclearity is stable under bounded precomposition and postcomposition. -/
theorem IsNuclearMap.comp (h : IsNuclearMap T) (A : U →L[𝕜] X) (B : Y →L[𝕜] V) :
    IsNuclearMap (B.comp (T.comp A)) := by
  obtain ⟨φ, y, hrep⟩ := h
  exact ⟨_, _, (hrep.comp A B).1⟩

end JointAnalysis.AN07
