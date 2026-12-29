import MathGenome.Internal.ODEDynamics.Specs.D13Unified.Ch12.LinearizedStability

/-! R057-D13-211. Necessity and the imaginary-axis obstruction for the D13 partial flow. -/
open D13Unified D13Unified.Ch12
open Specs.D13Unified.Ch01.AutonomousParameters Specs.D13Unified.Ch12.StabilityDefinitions

namespace Specs.NotesR057.D13.U211
universe u v

def hurwitz_of_exponential_stabilityType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : Type v} [Fintype n] [DecidableEq n]
    (b : Module.Basis n ℝ E) (F : AutonomousODE E)
    (hF : ContDiffOn ℝ 1 (autonomousEvalValue F) F.domain)
    (h0 : (0 : E) ∈ F.domain) (heq : autonomousEvalValue F 0 = 0),
    locallyExponentiallyStableValue F hF h0 heq →
      IsHurwitz (LinearMap.toMatrix b b (fderiv ℝ (autonomousEvalValue F) 0).toLinearMap)

def exponential_stability_iff_hurwitzType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : Type v} [Fintype n] [DecidableEq n]
    (b : Module.Basis n ℝ E) (F : AutonomousODE E)
    (hF : ContDiffOn ℝ 1 (autonomousEvalValue F) F.domain)
    (h0 : (0 : E) ∈ F.domain) (heq : autonomousEvalValue F 0 = 0),
    locallyExponentiallyStableValue F hF h0 heq ↔
      IsHurwitz (LinearMap.toMatrix b b (fderiv ℝ (autonomousEvalValue F) 0).toLinearMap)

def not_exponentially_stable_of_imaginary_eigenvalueType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : Type v} [Fintype n] [DecidableEq n]
    (b : Module.Basis n ℝ E) (F : AutonomousODE E)
    (hF : ContDiffOn ℝ 1 (autonomousEvalValue F) F.domain)
    (h0 : (0 : E) ∈ F.domain) (heq : autonomousEvalValue F 0 = 0),
    ∀ μ : ℂ, Module.End.HasEigenvalue
      (Matrix.toLinAlgEquiv' ((LinearMap.toMatrix b b (fderiv ℝ (autonomousEvalValue F) 0).toLinearMap).map
        Complex.ofReal)) μ → μ.re = 0 → ¬ locallyExponentiallyStableValue F hF h0 heq

end Specs.NotesR057.D13.U211
