import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.ExactStructure
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ExactRelationGroup

open CategoryTheory CategoryTheory.Limits

universe w w' v v' u u' a

namespace KTheoryFoundations

open ExactKZeroPresentation

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
  [EssentiallySmall.{w} E]

/-- The Grothendieck group of the chosen exact structure. -/
abbrev ExactKZero (A : ExactStructure E) : Type w :=
  FreeAbelianGroup (ObjectClasses.{w} E) ⧸ relations.{w} A

namespace ExactKZero

variable (A : ExactStructure E)

/-- The class of an object in the exact relation group. -/
noncomputable def ofObj (X : E) : ExactKZero.{w} A :=
  QuotientAddGroup.mk' (relations.{w} A) (generator X)

theorem ofObj_iso {X Y : E} (e : X ≅ Y) : ofObj.{w} A X = ofObj.{w} A Y := by
  simp only [ofObj, generator, (objectClass_eq_iff.{w}).2 ⟨e⟩]

theorem ofObj_conflation {S : ShortComplex E} (hS : A.IsConflation S) :
    ofObj.{w} A S.X₂ = ofObj.{w} A S.X₁ + ofObj.{w} A S.X₃ := by
  apply sub_eq_zero.mp
  have hzero : QuotientAddGroup.mk' (relations.{w} A) (relator.{w} S) = 0 :=
    (QuotientAddGroup.eq_zero_iff (N := relations.{w} A) (relator.{w} S)).2
      (relator_mem.{w} A hS)
  simpa only [relator, sub_sub, map_sub, map_add, ofObj] using hzero

/-- Additive homomorphisms from the relation group are determined by the object classes. -/
theorem hom_ext {G : Type a} [AddCommGroup G] {f g : ExactKZero.{w} A →+ G}
    (h : ∀ X : E, f (ofObj.{w} A X) = g (ofObj.{w} A X)) : f = g := by
  apply QuotientAddGroup.addMonoidHom_ext (relations.{w} A)
  apply FreeAbelianGroup.lift_ext
  intro c
  obtain ⟨X, rfl⟩ := objectClass_surjective.{w} c
  exact h X

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [HasFiniteBiproducts D]
  [EssentiallySmall.{w'} D]

/-- The homomorphism induced by an exact functor. -/
noncomputable def map (B : ExactStructure D) (F : E ⥤ D) (hF : A.IsExactFunctor B F) :
    ExactKZero.{w} A →+ ExactKZero.{w'} B :=
  QuotientAddGroup.map (relations.{w} A) (relations.{w'} B) (freeMap.{w, w'} F) (by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨S, hS, rfl⟩
    change freeMap.{w, w'} F (relator.{w} S) ∈ relations.{w'} B
    simpa only [relator, map_sub, freeMap_generator, ShortComplex.map_X₁,
      ShortComplex.map_X₂, ShortComplex.map_X₃] using
      relator_mem.{w'} B (hF.map_conflation hS))

@[simp]
theorem map_ofObj (B : ExactStructure D) (F : E ⥤ D) (hF : A.IsExactFunctor B F) (X : E) :
    map.{w, w'} A B F hF (ofObj.{w} A X) = ofObj.{w'} B (F.obj X) := by
  exact congrArg (QuotientAddGroup.mk' (relations.{w'} B)) (freeMap_generator.{w, w'} F X)

end ExactKZero
end KTheoryFoundations
