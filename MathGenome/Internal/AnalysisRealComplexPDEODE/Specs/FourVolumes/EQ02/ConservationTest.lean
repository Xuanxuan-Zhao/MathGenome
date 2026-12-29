import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Curves
import Mathlib.Analysis.Calculus.ContDiff.Defs

open Set
namespace FourVolumes.EQ02.ConservationTypes
universe u v

def conservation_iff : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {D : Set E} {f : E → E} {H : E → F},
    IsOpen D → ContinuousOn f D →
    TwoSidedLocalUniqueness (univ ×ˢ D) (fun _ => f) → ContDiffOn ℝ 1 H D →
    ((∀ y ∈ D, fderiv ℝ H y (f y) = 0) ↔
      ∀ I x, ClassicalSolution (univ ×ˢ D) (fun _ => f) I x →
        ∀ s ∈ I, ∀ t ∈ I, H (x s) = H (x t))

end FourVolumes.EQ02.ConservationTypes
