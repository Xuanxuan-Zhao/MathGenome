import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Curves
import Mathlib.Analysis.Calculus.ContDiff.Deriv

open Set
namespace FourVolumes.EQ02.C01_05Spec
universe u v

def derivativeBound : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Type v} [TopologicalSpace P]
    (U : Set ((ℝ × E) × P)) (f : ℝ → E → P → E),
    IsOpen U → ContinuousOn (fun z => f z.1.1 z.1.2 z.2) U →
    ∀ D : (ℝ × E) × P → E →L[ℝ] E, ContinuousOn D U →
    (∀ z ∈ U, HasFDerivAt (fun x => f z.1.1 x z.2) (D z) z.1.2) →
    LocalStateLipschitz U f

def compactBound : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Type v} [TopologicalSpace P]
    (U : Set ((ℝ × E) × P)) (f : ℝ → E → P → E),
    IsOpen U → ContinuousOn (fun z => f z.1.1 z.1.2 z.2) U →
    LocalStateLipschitz U f → ∀ K ⊆ U, IsCompact K →
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t x y p, ((t,x),p) ∈ K → ((t,y),p) ∈ K →
      ‖f t x p - f t y p‖ ≤ L * ‖x - y‖

def solutionRegularity : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (U : Set ((ℝ × E) × P)) (f : ℝ → E → P → E) (k : ℕ),
    IsOpen U → ContDiffOn ℝ k (fun z => f z.1.1 z.1.2 z.2) U →
    ∀ p I x, ClassicalSolution (DomainSlice U p) (FieldSlice f p) I x →
      ContDiffOn ℝ (k + 1 : ℕ) x I

end FourVolumes.EQ02.C01_05Spec
