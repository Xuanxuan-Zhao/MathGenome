import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.MarkedUniqueness
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.MarkedIntegration
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.LieII

open scoped ContDiff Manifold

namespace GeoEleven.MarkedUniqueness

open Specs.GeoEleven.MarkedUniqueness

/-- Integrating the induced tangent Lie equivalence and its inverse gives the unique lift. -/
theorem existsUnique_liftMarkingEquiv : existsUnique_liftMarkingEquivType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ F H _ _ _ _ _ _ _ _ _ _ _
    A B _ _ _ _ _ _ mG mH a
  let := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  let := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  let := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := F) (G := H)
  let := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := F) (G := H)
  let D := (mG.trans a).trans mH.symm
  obtain ⟨f, hf, _, uniqueF⟩ :=
    LieII.existsUnique_integratingHom (E := E) (F := F) D.toLieHom
  obtain ⟨g, hg, _, _⟩ :=
    LieII.existsUnique_integratingHom (E := F) (F := E) D.symm.toLieHom
  change (∀ v, groupHomDifferential (E := E) (F := F) f.val v = D v) at hf
  change (∀ w, groupHomDifferential (E := F) (F := E) g.val w = D.symm w) at hg
  obtain ⟨e, he, _⟩ := exists_smoothGroupIso_of_inverse_differentials
    (E := E) (F := F) f.val g.val f.property g.property
    (ContinuousLinearMap.ext fun v => by
      change groupHomDifferential (E := F) (F := E) g.val
        (groupHomDifferential (E := E) (F := F) f.val v) = v
      rw [hf v, hg, D.symm_apply_apply])
    (ContinuousLinearMap.ext fun w => by
      change groupHomDifferential (E := E) (F := F) f.val
        (groupHomDifferential (E := F) (F := E) g.val w) = w
      rw [hg w, hf, D.apply_symm_apply])
  have hmark (v : GroupLieAlgebra 𝓘(ℝ, E) G) : mH (D v) = a (mG v) :=
    mH.apply_symm_apply (a (mG v))
  refine ⟨e, ?_, ?_⟩
  · intro v
    change mH (groupHomDifferential (E := E) (F := F) e.val.toMonoidHom v) = _
    rw [he, hf]
    exact hmark v
  · intro u hu
    have huf : (⟨u.val.toMonoidHom, u.property.1⟩ : SmoothGroupHom (E := E) (F := F) G H) = f :=
      uniqueF ⟨u.val.toMonoidHom, u.property.1⟩ fun v =>
        mH.injective ((hu v).trans (hmark v).symm)
    apply Subtype.ext
    apply MulEquiv.toMonoidHom_injective
    exact (congrArg Subtype.val huf).trans he.symm

/-- Taking the marking algebra equivalence to be the identity gives the marked uniqueness. -/
theorem existsUnique_markedGroupIso : existsUnique_markedGroupIsoType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ F H _ _ _ _ _ _ _ _ _ _ _ A _ _ _ mG mH
  change ∃! _ : MarkedGroupIso mG mH, True
  obtain ⟨e, he, uniqueE⟩ :=
    existsUnique_liftMarkingEquiv mG mH (LieEquiv.refl (R := ℝ) (L₁ := A))
  refine ⟨⟨e, he⟩, trivial, fun u _ => ?_⟩
  apply Subtype.ext
  exact uniqueE u.val u.property

end GeoEleven.MarkedUniqueness
