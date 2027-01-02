import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C02.Unitization

noncomputable section
namespace IndexGeometry.AN10.C02.Unitization
open ExpandedFA.CStar.Unitization
universe u

theorem actionNorm_conditional : Spec.actionNorm.{u} := by
  intro A _ _ h
  obtain ⟨hc, hs⟩ := cstar_structure A
  refine ⟨hc, fun x => ⟨hs x, ?_⟩⟩
  rw [action_norm A h x]
  apply congrArg norm
  ext a
  exact left_action_formula A x a

theorem idealEmbedding_conditional : Spec.idealEmbedding.{u} :=
  closed_ideal_embedding

theorem scalarQuotient_conditional : Spec.scalarQuotient.{u} := by
  intro A _
  let q : Unitization ℂ A →⋆ₐ[ℂ] ℂ :=
    { Unitization.fstHom ℂ A with map_star' := fun _ => rfl }
  refine ⟨q, fun _ => rfl, fun z => ⟨Unitization.inl z, rfl⟩, ?_⟩
  intro x
  constructor
  · intro h
    exact ⟨x.snd, Unitization.ext h.symm rfl⟩
  · rintro ⟨a, rfl⟩
    rfl

theorem unitalCoordinates_conditional : Spec.unitalCoordinates.{u} := by
  intro A _
  obtain ⟨e, he, hn⟩ := unital_alternative A
  refine ⟨e, he, ?_, fun x => (hn x).symm⟩
  intro a z
  apply e.injective
  change e (e.symm (a, z)) = e (Unitization.mk (z, a - z • (1 : A)))
  rw [e.apply_symm_apply, he]
  change (a, z) = (a - z • (1 : A) + z • (1 : A), z)
  rw [sub_add_cancel]

theorem zeroCoordinates_conditional : Spec.zeroCoordinates.{u} :=
  zero_alternative

end IndexGeometry.AN10.C02.Unitization

universe v8_closure_8f2af8f8a96c211f_u0
theorem _root_.«IndexGeometry».«AN10».«C02».«Unitization».«actionNorm» : _root_.«IndexGeometry».«AN10».«C02».«Unitization».«Spec».«actionNorm».{v8_closure_8f2af8f8a96c211f_u0} :=
  @_root_.«IndexGeometry».«AN10».«C02».«Unitization».«actionNorm_conditional».{v8_closure_8f2af8f8a96c211f_u0}
theorem _root_.«IndexGeometry».«AN10».«C02».«Unitization».«idealEmbedding» : _root_.«IndexGeometry».«AN10».«C02».«Unitization».«Spec».«idealEmbedding».{v8_closure_8f2af8f8a96c211f_u0} :=
  @_root_.«IndexGeometry».«AN10».«C02».«Unitization».«idealEmbedding_conditional».{v8_closure_8f2af8f8a96c211f_u0}
theorem _root_.«IndexGeometry».«AN10».«C02».«Unitization».«scalarQuotient» : _root_.«IndexGeometry».«AN10».«C02».«Unitization».«Spec».«scalarQuotient».{v8_closure_8f2af8f8a96c211f_u0} :=
  @_root_.«IndexGeometry».«AN10».«C02».«Unitization».«scalarQuotient_conditional».{v8_closure_8f2af8f8a96c211f_u0}
theorem _root_.«IndexGeometry».«AN10».«C02».«Unitization».«unitalCoordinates» : _root_.«IndexGeometry».«AN10».«C02».«Unitization».«Spec».«unitalCoordinates».{v8_closure_8f2af8f8a96c211f_u0} :=
  @_root_.«IndexGeometry».«AN10».«C02».«Unitization».«unitalCoordinates_conditional».{v8_closure_8f2af8f8a96c211f_u0}
theorem _root_.«IndexGeometry».«AN10».«C02».«Unitization».«zeroCoordinates» : _root_.«IndexGeometry».«AN10».«C02».«Unitization».«Spec».«zeroCoordinates».{v8_closure_8f2af8f8a96c211f_u0} :=
  @_root_.«IndexGeometry».«AN10».«C02».«Unitization».«zeroCoordinates_conditional».{v8_closure_8f2af8f8a96c211f_u0}
