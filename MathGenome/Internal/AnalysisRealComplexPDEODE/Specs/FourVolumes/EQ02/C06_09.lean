import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Curves
import Mathlib.Analysis.Calculus.ContDiff.Defs

open Set
namespace FourVolumes.EQ02.C06_09Types
universe u v

def firstIntegrals : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {D : Set E} {f : E → E} {H : E → F},
    IsOpen D → ContinuousOn f D →
    TwoSidedLocalUniqueness (univ ×ˢ D) (fun _ => f) → ContDiffOn ℝ 1 H D →
    ((∀ I x, ClassicalSolution (univ ×ˢ D) (fun _ => f) I x →
      ∀ s ∈ I, ∀ t ∈ I, H (x s) = H (x t)) ↔
      ∀ y ∈ D, fderiv ℝ H y (f y) = 0) ∧
    ∀ c : F, (∀ y ∈ D, H y = c → fderiv ℝ H y (f y) = 0) →
      (∀ y ∈ D, H y = c → Function.Surjective (fderiv ℝ H y)) →
      ∀ I x, ClassicalSolution (univ ×ˢ D) (fun _ => f) I x →
        ∀ s ∈ I, H (x s) = c → ∀ t ∈ I, H (x t) = c

def squareExample : Prop :=
  let H := fun x : ℝ => x ^ 2
  let f := fun _ : ℝ => (1 : ℝ)
  ContDiff ℝ 1 H ∧ Continuous f ∧
  TwoSidedLocalUniqueness univ (fun _ => f) ∧
  (∀ x, H x = 0 → fderiv ℝ H x (f x) = 0) ∧
  ¬Function.Surjective (fderiv ℝ H 0) ∧
  MaximalClassicalSolution univ (fun _ => f) univ id ∧
  H (id 0) = 0 ∧ ∀ t : ℝ, t ≠ 0 → H (id t) ≠ 0

end FourVolumes.EQ02.C06_09Types
