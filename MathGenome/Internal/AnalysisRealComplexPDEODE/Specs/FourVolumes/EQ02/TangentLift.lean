import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Curves
import Mathlib.Analysis.Calculus.ContDiff.Defs

open Set
namespace FourVolumes.EQ02.TangentLiftTypes
universe u v

def tangentLift : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {U : Set E} {H : E → F} {f : E → E} {c : F},
    IsOpen U → ContDiffOn ℝ 1 H U → ContinuousOn f U →
    (∀ x ∈ U, H x = c → Function.Surjective (fderiv ℝ H x)) →
    (∀ x ∈ U, H x = c → fderiv ℝ H x (f x) = 0) →
    ∀ (s : ℝ) (ξ : E), ξ ∈ U → H ξ = c →
    ∃ h : ℝ, 0 < h ∧ ∃ x, ClassicalIVP (univ ×ˢ U) (fun _ => f)
      (Icc (s-h) (s+h)) x s ξ ∧ ∀ t ∈ Icc (s-h) (s+h), H (x t) = c

end FourVolumes.EQ02.TangentLiftTypes
