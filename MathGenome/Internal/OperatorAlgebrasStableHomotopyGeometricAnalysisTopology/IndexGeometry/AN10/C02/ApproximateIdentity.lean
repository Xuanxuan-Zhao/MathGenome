import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C02.ApproximateIdentity

namespace IndexGeometry.AN10.C02
open ExpandedFA.CStar
universe u

theorem ideals_and_approximate_identities_conditional :
    Spec.IdealsAndApproximateIdentities.{u} := by
  classical
  intro A _ I
  refine ⟨IdealApproximateIdentities.star_invariant A I, ?_⟩
  obtain ⟨e, he, _, hlim⟩ := IdealApproximateIdentities.approximate_identity A I
  refine ⟨IdealApproximateIdentities.Spec.ApproximationIndex I,
    inferInstance, inferInstance, inferInstance, e, he, ?_⟩
  intro x hx
  exact hlim ⟨x, hx⟩

end IndexGeometry.AN10.C02

universe v8_closure_e2e9a1c059bec073_u0
theorem _root_.«IndexGeometry».«AN10».«C02».«ideals_and_approximate_identities» : _root_.«IndexGeometry».«AN10».«C02».«Spec».«IdealsAndApproximateIdentities».{v8_closure_e2e9a1c059bec073_u0} :=
  @_root_.«IndexGeometry».«AN10».«C02».«ideals_and_approximate_identities_conditional».{v8_closure_e2e9a1c059bec073_u0}
