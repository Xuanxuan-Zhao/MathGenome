import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C06_08
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C06_05
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C03_BASIS
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.WeakModels
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Compactness.ApproximationPropertyOperatorForm
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.AP.ReflexiveSpaceWithoutAP

namespace JointAnalysis.AN08

universe u v w

theorem approximable_of_ap_of_compact :
  ∀ {𝕜 : Type u} [RCLike 𝕜] {X : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X],
    HasApproximationProperty 𝕜 X →
    ∀ (Y : Type w) [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y],
      ∀ T : Y →L[𝕜] X, IsCompactOperator T → T ∈ approximable 𝕜 Y X := by
  intro 𝕜 _ X _ _ _ h Y _ _ _ T hT
  apply (mem_approximable_iff T).mpr
  intro ε hε
  obtain ⟨S, hS, hdist⟩ :=
    ExpandedFA.Compactness.ap_implies_compact_operator_approximation h T hT ε hε
  exact ⟨S, hS, (norm_sub_rev T S).trans_lt hdist⟩

theorem ap_iff_compact_approximable :
  ∀ {𝕜 : Type u} [RCLike 𝕜] {X : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X],
    HasApproximationProperty 𝕜 X ↔
    ∀ (Y : Type v) [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y],
      ∀ T : Y →L[𝕜] X, IsCompactOperator T → T ∈ approximable 𝕜 Y X := by
  intro 𝕜 _ X _ _ _
  refine ⟨approximable_of_ap_of_compact, fun h => ?_⟩
  apply ExpandedFA.Compactness.compact_operator_approximation_implies_ap
    (𝕜 := 𝕜) (X := X)
  intro Y _ _ _ T hT ε hε
  obtain ⟨S, hS, hdist⟩ := (mem_approximable_iff T).mp (h Y T hT) ε hε
  exact ⟨S, hS, (norm_sub_rev S T).trans_lt hdist⟩

theorem exists_real_reflexive_without_ap :
  ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X),
    CompleteSpace X ∧ TopologicalSpace.SeparableSpace X ∧
    ExpandedFA.P1.C04CanonicalMap.Spec.IsReflexiveValue ℝ X ∧
    ¬ HasApproximationProperty ℝ X ∧
    (∀ e : ℕ → X, ¬ Bases.IsSchauderBasis (𝕜 := ℝ) e) ∧
    (∀ (d : ℕ) (e : Fin d → X), ¬ ExpandedFA.P1.C15Basis.IsRawFiniteBasis (𝕜 := ℝ) e) := by
  exact ExpandedFA.AP.ReflexiveSpaceWithoutAP.real_counterexample

theorem exists_complex_without_ap :
  ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X),
    CompleteSpace X ∧ ¬ HasApproximationProperty ℂ X := by
  exact ExpandedFA.AP.ReflexiveSpaceWithoutAP.complex_counterexample

end JointAnalysis.AN08
