import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Survival
import Mathlib.Analysis.Calculus.ContDiff.Basic

open D13Unified
open scoped ContDiff
namespace FourVolumes.EQ02.SmoothDataSpec
universe u v

def finiteOrder : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (k : ℕ), 1 ≤ k → ∀ (F : ParameterODE E P),
    ContDiffOn ℝ k (fun z => F.eval z.1.1 z.1.2 z.2) F.domain →
    let Φ := fun q : ℝ × ((ℝ × E) × P) => solutionValue F q.1 q.2.1.1 q.2.1.2 q.2.2
    LocalStateLipschitz F.domain F.eval ∧
    IsOpen (solutionDomain F) ∧
    ContDiffOn ℝ k Φ (solutionDomain F) ∧
    (∀ q ∈ solutionDomain F,
      HasDerivAt (fun t => Φ (t, q.2)) (F.eval q.1 (Φ q) q.2.2) q.1) ∧
    ContDiffOn ℝ k (fun q => deriv (fun t => Φ (t, q.2)) q.1) (solutionDomain F)

def smooth : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (F : ParameterODE E P),
    ContDiffOn ℝ ∞ (fun z => F.eval z.1.1 z.1.2 z.2) F.domain →
    let Φ := fun q : ℝ × ((ℝ × E) × P) => solutionValue F q.1 q.2.1.1 q.2.1.2 q.2.2
    LocalStateLipschitz F.domain F.eval ∧
    IsOpen (solutionDomain F) ∧
    ContDiffOn ℝ ∞ Φ (solutionDomain F) ∧
    (∀ q ∈ solutionDomain F,
      HasDerivAt (fun t => Φ (t, q.2)) (F.eval q.1 (Φ q) q.2.2) q.1) ∧
    ContDiffOn ℝ ∞ (fun q => deriv (fun t => Φ (t, q.2)) q.1) (solutionDomain F)

end FourVolumes.EQ02.SmoothDataSpec
