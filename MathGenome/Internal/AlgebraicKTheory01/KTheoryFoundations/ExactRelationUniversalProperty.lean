import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.ExactRelationGroup

open CategoryTheory CategoryTheory.Limits

universe w w' w'' v v' v'' u u' u'' a

namespace KTheoryFoundations

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
variable {D : Type u'} [Category.{v'} D] [Preadditive D] [HasFiniteBiproducts D]
variable {T : Type u''} [Category.{v''} T] [Preadditive T] [HasFiniteBiproducts T]

namespace ExactStructure

theorem isExactFunctor_id (A : ExactStructure E) : A.IsExactFunctor A (𝟭 E) :=
  ⟨inferInstance, fun _ hS => hS⟩

theorem IsExactFunctor.comp {A : ExactStructure E} {B : ExactStructure D}
    {C : ExactStructure T} {F : E ⥤ D} {G : D ⥤ T}
    (hF : A.IsExactFunctor B F) (hG : B.IsExactFunctor C G) :
    A.IsExactFunctor C (F ⋙ G) := by
  let _ := hF.additive
  let _ := hG.additive
  exact ⟨inferInstance, fun _ hS => hG.map_conflation (hF.map_conflation hS)⟩

end ExactStructure

namespace ExactKZero

variable [EssentiallySmall.{w} E]

open ExactKZeroPresentation in
/-- An isomorphism-invariant function additive on conflations extends uniquely
to an additive homomorphism from the exact relation group. -/
theorem existsUnique_lift (A : ExactStructure E) {G : Type a} [AddCommGroup G] (f : E → G)
    (hIso : ∀ ⦃X Y : E⦄, (X ≅ Y) → f X = f Y)
    (hAdd : ∀ ⦃S : ShortComplex E⦄, A.IsConflation S → f S.X₂ = f S.X₁ + f S.X₃) :
    ∃! φ : ExactKZero.{w} A →+ G, ∀ X : E, φ (ofObj.{w} A X) = f X := by
  let fClass (c : ObjectClasses.{w} E) : G :=
    f ((fromSkeleton E).obj ((equivShrink (Skeleton E)).symm c))
  let fFree := FreeAbelianGroup.lift fClass
  have hFree (X : E) : fFree (generator.{w} X) = f X := by
    simpa only [fFree, generator, FreeAbelianGroup.lift_apply_of, fClass, objectClass,
      Equiv.symm_apply_apply] using hIso (fromSkeletonToSkeletonIso X)
  have hKer : relations.{w} A ≤ fFree.ker := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨S, hS, rfl⟩
    apply AddMonoidHom.mem_ker.mpr
    simp only [relator, map_sub, sub_sub, map_add, hFree, hAdd hS, sub_self]
  let φ := QuotientAddGroup.lift (relations.{w} A) fFree hKer
  have hφ (X : E) : φ (ofObj.{w} A X) = f X := hFree X
  exact ⟨φ, hφ, fun ψ hψ => hom_ext A (fun X => (hψ X).trans (hφ X).symm)⟩

@[simp]
theorem map_id (A : ExactStructure E) (h : A.IsExactFunctor A (𝟭 E)) :
    map.{w, w} A A (𝟭 E) h = AddMonoidHom.id (ExactKZero.{w} A) := by
  apply hom_ext A
  intro X
  exact map_ofObj A A (𝟭 E) h X

variable [EssentiallySmall.{w'} D]

theorem map_eq_of_iso (A : ExactStructure E) (B : ExactStructure D)
    {F G : E ⥤ D} (α : F ≅ G) (hF : A.IsExactFunctor B F) (hG : A.IsExactFunctor B G) :
    map.{w, w'} A B F hF = map.{w, w'} A B G hG := by
  apply hom_ext A
  intro X
  simpa only [map_ofObj] using ofObj_iso.{w'} B (α.app X)

variable [EssentiallySmall.{w''} T] in
theorem map_comp (A : ExactStructure E) (B : ExactStructure D) (C : ExactStructure T)
    (F : E ⥤ D) (G : D ⥤ T) (hF : A.IsExactFunctor B F) (hG : B.IsExactFunctor C G)
    (hFG : A.IsExactFunctor C (F ⋙ G)) :
    map.{w, w''} A C (F ⋙ G) hFG =
      (map.{w', w''} B C G hG).comp (map.{w, w'} A B F hF) := by
  apply hom_ext A
  intro X
  simp only [map_ofObj, AddMonoidHom.comp_apply, Functor.comp_obj]

/-- Exact quasi-inverse functors induce inverse homomorphisms on the relation groups. -/
theorem exists_addEquiv_of_exactEquivalence (A : ExactStructure E) (B : ExactStructure D)
    (e : E ≌ D) (hF : A.IsExactFunctor B e.functor) (hG : B.IsExactFunctor A e.inverse) :
    ∃ φ : ExactKZero.{w} A ≃+ ExactKZero.{w'} B,
      φ.toAddMonoidHom = map.{w, w'} A B e.functor hF ∧
      φ.symm.toAddMonoidHom = map.{w', w} B A e.inverse hG := by
  let f := map.{w, w'} A B e.functor hF
  let g := map.{w', w} B A e.inverse hG
  have left : g.comp f = AddMonoidHom.id (ExactKZero.{w} A) := by
    apply hom_ext A
    intro X
    simpa only [f, g, AddMonoidHom.comp_apply, map_ofObj, AddMonoidHom.id_apply,
      Functor.comp_obj, Functor.id_obj] using
      ofObj_iso.{w} A (e.unitIso.app X).symm
  have right : f.comp g = AddMonoidHom.id (ExactKZero.{w'} B) := by
    apply hom_ext B
    intro X
    simpa only [f, g, AddMonoidHom.comp_apply, map_ofObj, AddMonoidHom.id_apply,
      Functor.comp_obj, Functor.id_obj] using
      ofObj_iso.{w'} B (e.counitIso.app X)
  let φ : ExactKZero.{w} A ≃+ ExactKZero.{w'} B :=
    { toFun := f
      invFun := g
      left_inv := DFunLike.congr_fun left
      right_inv := DFunLike.congr_fun right
      map_add' := f.map_add }
  exact ⟨φ, rfl, AddMonoidHom.ext fun _ => rfl⟩

end ExactKZero
end KTheoryFoundations
