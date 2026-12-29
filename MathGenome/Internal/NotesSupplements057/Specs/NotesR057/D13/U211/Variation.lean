import MathGenome.Internal.ODEDynamics.Specs.D13Unified.Ch12.StabilityDefinitions
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! R057-D13-211. Linear estimate with the witnesses of the partial-flow estimate. -/
open D13Unified D13Unified.Ch06.StateDerivative
open Specs.D13Unified.Ch01.AutonomousParameters Specs.D13Unified.Ch12.StabilityDefinitions
namespace Specs.NotesR057.D13.U211
universe u

def variationType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : AutonomousODE E) (hF : ContDiffOn ℝ 1 (autonomousEvalValue F) F.domain),
    (0 : E) ∈ F.domain → autonomousEvalValue F 0 = 0 →
    ∀ C α δ : ℝ, 0 < C → 0 < α → 0 < δ →
    (∀ x ∈ F.domain, ‖x‖ < δ → forwardCompleteValue F hF x ∧
      ∀ t : ℝ, 0 ≤ t → ‖flow F t x‖ ≤ C * Real.exp (-α * t) * ‖x‖) →
    ∀ t : ℝ, 0 ≤ t →
      let A := fderiv ℝ (autonomousEvalValue F) 0
      HasFDerivAt (flow F t) (NormedSpace.exp (t • A)) 0 ∧
      ∀ v : E, ‖NormedSpace.exp (t • A) v‖ ≤ C * Real.exp (-α * t) * ‖v‖

end Specs.NotesR057.D13.U211
