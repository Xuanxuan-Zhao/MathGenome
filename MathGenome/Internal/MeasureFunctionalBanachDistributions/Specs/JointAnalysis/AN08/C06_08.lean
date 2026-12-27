import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C06_05
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C03_BASIS
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.WeakModels
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-! AN08-C06-08, paper.tex 8883–8890. -/
namespace JointAnalysis.AN08.Specs

universe u v w

def approximable_of_ap_of_compact : Prop :=
  ∀ {𝕜 : Type u} [RCLike 𝕜] {X : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X],
    HasApproximationProperty 𝕜 X →
    ∀ (Y : Type w) [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y],
      ∀ T : Y →L[𝕜] X, IsCompactOperator T → T ∈ approximable 𝕜 Y X

def ap_iff_compact_approximable : Prop :=
  ∀ {𝕜 : Type u} [RCLike 𝕜] {X : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X],
    HasApproximationProperty 𝕜 X ↔
    ∀ (Y : Type v) [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y],
      ∀ T : Y →L[𝕜] X, IsCompactOperator T → T ∈ approximable 𝕜 Y X

def exists_real_reflexive_without_ap : Prop :=
  ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X),
    CompleteSpace X ∧ TopologicalSpace.SeparableSpace X ∧
    ExpandedFA.P1.C04CanonicalMap.Spec.IsReflexiveValue ℝ X ∧
    ¬ HasApproximationProperty ℝ X ∧
    (∀ e : ℕ → X, ¬ Bases.Spec.IsSchauderBasisValue (𝕜 := ℝ) e) ∧
    (∀ (d : ℕ) (e : Fin d → X), ¬ ExpandedFA.P1.C15Basis.IsRawFiniteBasis (𝕜 := ℝ) e)

def exists_complex_without_ap : Prop :=
  ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X),
    CompleteSpace X ∧ ¬ HasApproximationProperty ℂ X

end JointAnalysis.AN08.Specs
