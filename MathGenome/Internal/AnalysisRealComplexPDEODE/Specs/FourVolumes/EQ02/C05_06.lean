import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Stability
import MathGenome.Internal.ODEDynamics.Specs.D13Unified.Ch12.LinearizedInstability
import MathGenome.Internal.ODEDynamics.Specs.D13Unified.Ch12.ZeroExample
import MathGenome.Internal.ODEDynamics.D13Unified.Ch01.AutonomousParameters

open Set D13Unified D13Unified.Ch06.StateDerivative
open Specs.D13Unified.Ch12.LinearizedInstability Specs.D13Unified.Ch12.ZeroExample
namespace FourVolumes.EQ02.C05_06Types
universe u v

def expanding : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : Type v} [Fintype n] [DecidableEq n]
    (b : Module.Basis n ℝ E) (F : AutonomousODE E),
    ContDiffOn ℝ 1 F.eval F.domain → (0 : E) ∈ F.domain → F.eval 0 = 0 →
    (∃ μ : ℂ, 0 < μ.re ∧ Module.End.HasEigenvalue
      (Matrix.toLinAlgEquiv' ((LinearMap.toMatrix b b
        (fderiv ℝ F.eval 0).toLinearMap).map Complex.ofReal)) μ) →
    EscapeWitness F ∧ ∀ s ≥ (0 : ℝ), ¬ StableAt F.toODE.domain F.toODE.eval s

def borderline : Prop :=
  FieldProperties ∧ NegativeFormula ∧ ZeroFormula ∧
  (∀ x : ℝ, x ≠ 0 → ∀ M : ℝ, ∃ t : ℝ, 0 ≤ t ∧
    t ∈ (flowInterval (cubicODE 1) x).carrier ∧ M < ‖flow (cubicODE 1) t x‖) ∧
  ∀ s ≥ (0 : ℝ),
    (let F := (cubicODE (-1)).toODE
     AsymptoticallyStableAt F.domain F.eval s ∧ ¬ LocallyExponentiallyStableAt F.domain F.eval s) ∧
    (let F := (cubicODE 0).toODE
     StableAt F.domain F.eval s ∧ ¬ LocallyAttractiveAt F.domain F.eval s) ∧
    (let F := (cubicODE 1).toODE
     ¬ StableAt F.domain F.eval s)

end FourVolumes.EQ02.C05_06Types
