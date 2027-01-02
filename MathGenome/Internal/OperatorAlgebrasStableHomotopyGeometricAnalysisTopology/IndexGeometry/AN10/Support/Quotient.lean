import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Quotient

namespace IndexGeometry.AN10.Quotient
universe u v
open ExpandedFA.CStar.Quotient (quotientCStarAlgebra quotient_cstar)

noncomputable def projection_conditional : Spec.projectionType.{u} := Spec.projection

theorem properties_conditional : Spec.Properties.{u} := by
  intro A _ I
  let := quotientCStarAlgebra I
  refine ⟨I.toSubmodule.mkQ_surjective, fun _ => rfl, ?_, (quotient_cstar A I).1,
    map_mul (Spec.projection A I), map_star (Spec.projection A I), ?_⟩
  · intro a
    exact Submodule.Quotient.mk_eq_zero I.toSubmodule
  · intro x
    simpa only [pow_two] using CStarRing.norm_star_mul_self (x := x)

theorem universal_conditional : Spec.Universal.{u,v} := by
  intro A _ I B _ f
  let := quotientCStarAlgebra I
  intro hf
  have h : I.toSubmodule ≤ LinearMap.ker (f : A →ₗ[ℂ] B) := fun a ha => hf a ha
  let g : (A ⧸ I.toSubmodule) →⋆ₙₐ[ℂ] B :=
    { toFun := I.toSubmodule.liftQ (f : A →ₗ[ℂ] B) h
      map_zero' := map_zero _
      map_add' := map_add _
      map_smul' := map_smul _
      map_mul' := by
        intro x y
        obtain ⟨a, rfl⟩ := I.toSubmodule.mkQ_surjective x
        obtain ⟨b, rfl⟩ := I.toSubmodule.mkQ_surjective y
        exact map_mul f a b
      map_star' := by
        intro x
        obtain ⟨a, rfl⟩ := I.toSubmodule.mkQ_surjective x
        exact map_star f a }
  refine ⟨g, fun _ => rfl, ?_⟩
  intro k hk
  apply DFunLike.ext
  intro x
  obtain ⟨a, rfl⟩ := I.toSubmodule.mkQ_surjective x
  exact hk a

end IndexGeometry.AN10.Quotient

noncomputable def _root_.«IndexGeometry».«AN10».«Quotient».«projection» : _root_.«IndexGeometry».«AN10».«Quotient».«Spec».«projectionType» :=
  @_root_.«IndexGeometry».«AN10».«Quotient».«projection_conditional»
theorem _root_.«IndexGeometry».«AN10».«Quotient».«properties» : _root_.«IndexGeometry».«AN10».«Quotient».«Spec».«Properties» :=
  @_root_.«IndexGeometry».«AN10».«Quotient».«properties_conditional»
theorem _root_.«IndexGeometry».«AN10».«Quotient».«universal» : _root_.«IndexGeometry».«AN10».«Quotient».«Spec».«Universal» :=
  @_root_.«IndexGeometry».«AN10».«Quotient».«universal_conditional»
