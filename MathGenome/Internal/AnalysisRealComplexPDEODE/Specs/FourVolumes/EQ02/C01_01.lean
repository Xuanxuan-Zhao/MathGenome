import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Curves
import Mathlib.Analysis.Calculus.ContDiff.Deriv

open Set
namespace FourVolumes.EQ02.CriterionTypes
universe u

def ivp_iff_integral_along : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f : ℝ → E → E} {I : Set ℝ} {x : ℝ → E} {s : ℝ} {ξ : E},
    SolutionInterval I → s ∈ I → GraphIn U I x → ContinuousOn x I →
    ContinuousOn (fun t => f t (x t)) I →
    (ClassicalIVP U f I x s ξ ↔ ∀ t ∈ I, x t = ξ + ∫ r in s..t, f r (x r))

def ivp_iff_integral : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f : ℝ → E → E} {I : Set ℝ} {x : ℝ → E} {s : ℝ} {ξ : E},
    SolutionInterval I → s ∈ I → GraphIn U I x → ContinuousOn x I →
    ContinuousOn (Function.uncurry f) U →
    (ClassicalIVP U f I x s ξ ↔ ∀ t ∈ I, x t = ξ + ∫ r in s..t, f r (x r))

def classicalIVP_iff_integralIVP : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f : ℝ → E → E} {I : Set ℝ} {x : ℝ → E} {s : ℝ} {ξ : E},
    ContinuousOn (fun t => f t (x t)) I →
    (ClassicalIVP U f I x s ξ ↔ IntegralIVP U f I x s ξ)

def ClassicalSolution.contDiffOn : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f : ℝ → E → E} {I : Set ℝ} {x : ℝ → E},
    ClassicalSolution U f I x → ContDiffOn ℝ 1 x I

def ClassicalSolution.rebase : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f : ℝ → E → E} {I : Set ℝ} {x : ℝ → E} {s : ℝ},
    ClassicalSolution U f I x → s ∈ I → IntegralSolutionAt U f I x s

def ClassicalSolution.restrict : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f : ℝ → E → E} {I : Set ℝ} {x : ℝ → E} {J : Set ℝ},
    ClassicalSolution U f I x → SolutionInterval J → J ⊆ I → ClassicalSolution U f J x

def ClassicalSolution.glue : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f : ℝ → E → E} {I : Set ℝ} {x : ℝ → E}
    {J : Set ℝ} {y : ℝ → E},
    ClassicalSolution U f I x → ClassicalSolution U f J y →
    (I ∩ J).Nonempty → EqOn x y (I ∩ J) →
    ∃ z, ClassicalSolution U f (I ∪ J) z ∧ EqOn z x I ∧ EqOn z y J

end FourVolumes.EQ02.CriterionTypes
