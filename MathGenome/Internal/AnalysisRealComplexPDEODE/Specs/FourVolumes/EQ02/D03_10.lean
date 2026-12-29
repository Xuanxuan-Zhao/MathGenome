import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Inclusions
import Mathlib.Analysis.SpecialFunctions.Exp

open Set MeasureTheory FourVolumes.EQ02
open scoped NNReal
namespace Specs.FourVolumes.EQ02.D03_10
universe u

def wholePaths : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → Set E} {c : ℝ}, CompactValuesOn univ F → ConvexValuesOn univ F →
    InclusionUSCOn univ F → 0 ≤ c → (∀ x, ∀ v ∈ F x, ‖v‖ ≤ c * (1 + ‖x‖)) →
    (∀ (I : Set ℝ) (x : ℝ → E), 0 ∈ I → I ⊆ Ici 0 → InclusionPath univ F I x →
      ∃ y, InclusionPath univ F (Ici 0) y ∧ EqOn y x I) ∧
    ∀ T : ℝ, 0 ≤ T →
      (∀ x : ℝ → E, InclusionPath univ F (Icc 0 T) x →
        ∀ t ∈ Icc 0 T, 1 + ‖x t‖ ≤ (1 + ‖x 0‖) * Real.exp (c * t)) ∧
      (∀ A : Set E, IsCompact A → ∃ L : ℝ≥0, ∀ x : ℝ → E,
        InclusionPath univ F (Icc 0 T) x → x 0 ∈ A →
        ∀ᵐ t ∂volume.restrict (Icc 0 T), ‖deriv x t‖ ≤ (L : ℝ)) ∧
      (∀ A : Set E, IsCompact A → IsCompact (⋃ ξ ∈ A, InclusionPathsFrom univ F T ξ)) ∧
      InclusionPathsUSCOn univ F T

end Specs.FourVolumes.EQ02.D03_10
