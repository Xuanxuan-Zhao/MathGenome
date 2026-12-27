import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TVS

open ExpandedFA.P1

namespace JointAnalysis.AN07.C04_02Spec

def OpenSeparation : Prop :=
  ∀ (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
    [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E], TVS 𝕜 E →
    ∀ A B : Set E, A.Nonempty → B.Nonempty → Convex ℝ A → Convex ℝ B →
    IsOpen A → Disjoint A B →
    ∃ (u : E →L[ℝ] ℝ) (f : E →L[𝕜] 𝕜), u ≠ 0 ∧ (∀ x, u x = RCLike.re (f x)) ∧
      BddAbove (u '' A) ∧ BddBelow (u '' B) ∧
      sSup (u '' A) ≤ sInf (u '' B) ∧ ∀ a ∈ A, u a < sInf (u '' B)

def CompactClosedSeparation : Prop :=
  ∀ (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
    [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [T2Space E], LCS 𝕜 E →
    ∀ K C : Set E, K.Nonempty → C.Nonempty → Convex ℝ K → Convex ℝ C →
    IsCompact K → IsClosed C → Disjoint K C →
    ∃ (u : E →L[ℝ] ℝ) (f : E →L[𝕜] 𝕜), u ≠ 0 ∧ (∀ x, u x = RCLike.re (f x)) ∧
      BddBelow (u '' C) ∧ ∃ m : ℝ, IsGreatest (u '' K) m ∧ m < sInf (u '' C)

end JointAnalysis.AN07.C04_02Spec
