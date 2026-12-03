import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ExactRelationGroup

open CategoryTheory CategoryTheory.Limits

universe w w' v v' u u'

namespace KTheoryFoundations.Specs.A12

open A06Def (mapValue)
open C01 (isExactFunctorValue)

/-- A pointwise conflation of exact functors induces an additive relation on the
Grothendieck group homomorphisms. -/
def MapEqAddOfConflation : Prop :=
  ∀ {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
    [EssentiallySmall.{w} C]
    {E : Type u'} [Category.{v'} E] [Preadditive E] [HasFiniteBiproducts E]
    [EssentiallySmall.{w'} E] (A : ExactStructureData C) (B : ExactStructureData E)
    {F' F F'' : C ⥤ E} (hF' : isExactFunctorValue A B F') (hF : isExactFunctorValue A B F)
    (hF'' : isExactFunctorValue A B F'') (i : F' ⟶ F) (p : F ⟶ F''),
    (∀ X : C, ∃ w : i.app X ≫ p.app X = 0, B.IsConflation (ShortComplex.mk (i.app X) (p.app X) w)) →
    mapValue.{w, w'} A B F hF = mapValue.{w, w'} A B F' hF' + mapValue.{w, w'} A B F'' hF''

end KTheoryFoundations.Specs.A12
