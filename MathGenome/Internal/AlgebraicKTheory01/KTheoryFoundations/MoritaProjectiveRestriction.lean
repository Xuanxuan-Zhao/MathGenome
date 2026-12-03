import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.FiniteProjective
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.MoritaProjectiveRestriction
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.Subobject
import Mathlib.CategoryTheory.ObjectProperty.Equivalence
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.Order.Bounds.OrderIso

/-! Restriction of Morita equivalences to finite projectives. -/

noncomputable section

namespace KTheoryFoundations.Morita

open CategoryTheory CategoryTheory.Limits

universe uR uS vR vS

private theorem compactElement_map {α β : Type*} [PartialOrder α] [PartialOrder β]
    (e : α ≃o β) {a : α} (ha : IsCompactElement a) : IsCompactElement (e a) := by
  intro s b hs hd hb hab
  obtain ⟨_, ⟨y, hy, rfl⟩, hay⟩ := ha (e.symm '' s) (e.symm b) (hs.image e.symm)
    (hd.mono_comp e.symm.monotone) (e.symm.isLUB_image'.mpr hb)
    (by simpa using e.symm.monotone hab)
  exact ⟨y, hy, e.le_symm_apply.mp hay⟩

private theorem finite_iff {R : Type uR} {S : Type uS} [Ring R] [Ring S]
    (e : ModuleCat.{vR} R ≌ ModuleCat.{vS} S) (X : ModuleCat.{vR} R) :
    Module.Finite S (e.functor.obj X) ↔ Module.Finite R X := by
  -- The equivalence transports the submodule lattices via categorical subobjects.
  let E : Submodule R X ≃o Submodule S (e.functor.obj X) :=
    (ModuleCat.subobjectModule X).symm.trans
      ((Subobject.lowerEquivalence (MonoOver.congr X e)).toOrderIso.trans
        (ModuleCat.subobjectModule (e.functor.obj X)))
  rw [Module.finite_def, Module.finite_def, Submodule.fg_iff_compact, Submodule.fg_iff_compact]
  exact ⟨fun h => by simpa using compactElement_map E.symm h,
         fun h => by simpa using compactElement_map E h⟩

private theorem moduleProjective_iff {R : Type uR} [Ring R]
    (X : ModuleCat.{max uR vR} R) : Module.Projective R X ↔ Projective X :=
  ⟨fun _ => ModuleCat.projective_of_categoryTheory_projective X,
   fun _ => ModuleCat.projective_of_module_projective X⟩

variable {R : Type uR} {S : Type uS} [Ring R] [Ring S]

private theorem finiteProjective_iff
    (e : RightModuleCat.{uR, max uR vR} R ≌ RightModuleCat.{uS, max uS vS} S)
    (X : RightModuleCat.{uR, max uR vR} R) :
    IsFiniteProjective S (e.functor.obj X) ↔ IsFiniteProjective R X := by
  change (Module.Finite Sᵐᵒᵖ (e.functor.obj X) ∧ Module.Projective Sᵐᵒᵖ (e.functor.obj X)) ↔
    (Module.Finite Rᵐᵒᵖ X ∧ Module.Projective Rᵐᵒᵖ X)
  rw [finite_iff e X, moduleProjective_iff, moduleProjective_iff, e.map_projective_iff]

private instance isClosedUnderIsomorphisms :
    (IsFiniteProjective.{uR,vR} R).IsClosedUnderIsomorphisms where
  of_iso e h := by
    let : Module.Finite Rᵐᵒᵖ _ := h.1
    let : Module.Projective Rᵐᵒᵖ _ := h.2
    exact ⟨Module.Finite.equiv e.toLinearEquiv, Module.Projective.of_equiv' e.toLinearEquiv⟩

/-- The original equivalence on objects and morphisms, restricted to finite projectives. -/
def finiteProjectiveEquivalence
    (e : RightModuleCat.{uR, max uR vR} R ≌ RightModuleCat.{uS, max uS vS} S) :
    FiniteProjective.{uR, max uR vR} R ≌ FiniteProjective.{uS, max uS vS} S :=
  e.congrFullSubcategory (funext fun X => propext (finiteProjective_iff e X))

instance finiteProjectiveEquivalence_additive
    (e : RightModuleCat.{uR, max uR vR} R ≌ RightModuleCat.{uS, max uS vS} S) :
    (finiteProjectiveEquivalence e).functor.Additive :=
  Functor.additive_of_preserves_binary_products _

theorem restrictsToFiniteProjectives : Specs.MoritaRestrictsToFiniteProjectives.{uR,uS,vR,vS} := by
  intro R S _ _ e
  exact ⟨finiteProjectiveEquivalence e, inferInstance, inferInstance, rfl, rfl⟩

end KTheoryFoundations.Morita
