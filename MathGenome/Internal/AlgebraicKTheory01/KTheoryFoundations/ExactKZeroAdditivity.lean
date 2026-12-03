import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.ExactRelationUniversalProperty

open CategoryTheory CategoryTheory.Limits

universe w w' v v' u u'

namespace KTheoryFoundations.ExactKZero

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  [EssentiallySmall.{w} C]
  {E : Type u'} [Category.{v'} E] [Preadditive E] [HasFiniteBiproducts E]
  [EssentiallySmall.{w'} E]

/-- A pointwise conflation of exact functors gives a sum of homomorphisms on `ExactKZero`. -/
theorem map_eq_add_of_conflation (A : ExactStructure C) (B : ExactStructure E)
    {F' F F'' : C ⥤ E} (hF' : A.IsExactFunctor B F') (hF : A.IsExactFunctor B F)
    (hF'' : A.IsExactFunctor B F'') (i : F' ⟶ F) (p : F ⟶ F'')
    (h : ∀ X : C, ∃ w : i.app X ≫ p.app X = 0,
      B.IsConflation (ShortComplex.mk (i.app X) (p.app X) w)) :
    map.{w, w'} A B F hF = map.{w, w'} A B F' hF' + map.{w, w'} A B F'' hF'' := by
  apply hom_ext A
  intro X
  obtain ⟨w, hX⟩ := h X
  simpa only [AddMonoidHom.add_apply, map_ofObj] using ofObj_conflation.{w'} B hX

end KTheoryFoundations.ExactKZero
