import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Cone
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Barrier
import Mathlib.Analysis.Calculus.ContDiff.Basic

open Set FourVolumes.EQ02
namespace Specs.FourVolumes.EQ02

def linearPositivityType : Prop := coneType.{0}

def strictComparisonType : Prop :=
  ∀ {n : ℕ} {D : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → Fin n → ℝ},
    IsOpen D → Convex ℝ D → ContDiffOn ℝ 1 f D →
    (∀ z ∈ D, ∀ i j, i ≠ j → 0 ≤ fderiv ℝ f z (Pi.single j 1) i) →
    (∀ z ∈ D, ∀ j i, Relation.ReflTransGen
      (fun a b => b ≠ a ∧ 0 < fderiv ℝ f z (Pi.single a 1) b) j i) →
    ∀ {I J : Set ℝ} {x y : ℝ → Fin n → ℝ},
    ClassicalSolution (univ ×ˢ D) (fun _ => f) I x →
    ClassicalSolution (univ ×ˢ D) (fun _ => f) J y →
    ∀ s ∈ I ∩ J, x s ≤ y s → x s ≠ y s →
    ∀ t ∈ I ∩ J, s < t → ∀ i, x t i < y t i

end Specs.FourVolumes.EQ02
