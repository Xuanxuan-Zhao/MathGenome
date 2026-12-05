import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FlowBracketDerivative
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.BoundaryTangentFlow
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch06.BracketFromFlow

/-! The inverse-time pullback and its derivative on the actual maximal-flow domain. -/
namespace Geo06.FlowBracketDerivative

open SmoothManifolds (ModelKind SmoothManifold)
open SmoothManifolds.BoundaryData SmoothManifolds.VectorFieldData
  SmoothManifolds.TangentBundleData
open Specs.Geo06.MaximalSmoothFlow (CurveFamily IsMaximalFamily)
open Specs.Geo06.BoundaryTangentFlow (IsTangentToBoundary)
open Specs.Geo06.FlowBracketDerivative

universe u

noncomputable def pullback : pullbackType.{u} := pullbackValue

private theorem tangent_of_empty_boundary {n : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] {S : SmoothManifold n a M} {B : TangentBundleStructure S}
    (hS : intrinsicBoundary S = ∅) (X : SmoothField B) : IsTangentToBoundary X := by
  intro p hp
  rw [hS] at hp
  exact hp.elim

/-- The chosen fiber map is the differential of inverse time on the true
domain. In particular, the pullback at zero is the original field. -/
theorem pullback_boundary : pullback_boundaryType.{u} := by
  intro n a M _ S B X hX F hF
  have hzero : ∀ p, 0 ∈ (F.interval p).carrier := fun p => (hF p).1
  have hinit : ∀ p, F.curve p 0 = p := fun p => (hF p).2.1
  have hsm := (Geo06.BoundaryTangentFlow.domain_open_smooth S B X hX F hF).2
  have hlaw := Geo06.BoundaryTangentFlow.lifespan_flow_law S B X hX F hF
  have hc : PullbackCorrect S F :=
    SmoothManifolds.BracketFromFlow.pullbackCorrect_of_flow S (asMathGenomeFamily F)
      hzero hinit hsm hlaw
  exact ⟨hc, fun Y p => SmoothManifolds.BracketFromFlow.pullback_zero_of_correct
    S (asMathGenomeFamily F) hzero hinit hc Y.val p⟩

theorem pullback_boundaryless : pullback_boundarylessType.{u} := by
  intro n a M _ S B hS X F hF
  exact pullback_boundary S B X (tangent_of_empty_boundary hS X) F hF

/-- Apply the variational-equation proof to the shared maximal family.
The transport to MathGenome's family preserves its curves, intervals,
intrinsic ODE, and universal extension property definitionally. -/
theorem boundary_derivative_at_time : boundary_derivative_at_timeType.{u} := by
  intro n a M _ S B b hb X Y hX F hF p t ht
  obtain ⟨hD, hsm⟩ := Geo06.BoundaryTangentFlow.domain_open_smooth S B X hX F hF
  have hlaw := Geo06.BoundaryTangentFlow.lifespan_flow_law S B X hX F hF
  have hc := (pullback_boundary S B X hX F hF).1
  have hmax : SmoothManifolds.BoundaryFlowData.IsMaximalFamily X (asMathGenomeFamily F) := hF
  exact SmoothManifolds.BracketFromFlow.derivative_at_time_of_flow B b hb X Y
    (asMathGenomeFamily F) hmax hD hsm hlaw hc p t ht

theorem derivative_at_time : derivative_at_timeType.{u} := by
  intro n a M _ S B hS b hb X Y F hF p t ht
  exact boundary_derivative_at_time S B b hb X Y (tangent_of_empty_boundary hS X) F hF p t ht

theorem boundary_derivative_zero : boundary_derivative_zeroType.{u} := by
  intro n a M _ S B b hb X Y hX F hF p
  have h := boundary_derivative_at_time S B b hb X Y hX F hF p 0 (hF p).1
  have hpb : pullbackValue F (b X Y).val 0 = (b X Y).val :=
    funext ((pullback_boundary S B X hX F hF).2 (b X Y))
  rwa [hpb] at h

theorem derivative_zero : derivative_zeroType.{u} := by
  intro n a M _ S B hS b hb X Y F hF p
  exact boundary_derivative_zero S B b hb X Y (tangent_of_empty_boundary hS X) F hF p

end Geo06.FlowBracketDerivative
