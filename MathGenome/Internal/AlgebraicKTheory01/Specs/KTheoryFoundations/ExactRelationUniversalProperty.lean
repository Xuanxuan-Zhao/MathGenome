import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ExactRelationGroup

open CategoryTheory CategoryTheory.Limits

universe w w' w'' v v' v'' u u' u'' a

namespace KTheoryFoundations.Specs.A06Universal

open A06Def
open C01 (isExactFunctorValue)

def IsExactFunctorId : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructureData E), isExactFunctorValue A A (𝟭 E)

def IsExactFunctorComp : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {D : Type u'} [Category.{v'} D] [Preadditive D] [HasFiniteBiproducts D]
    {T : Type u''} [Category.{v''} T] [Preadditive T] [HasFiniteBiproducts T]
    {A : ExactStructureData E} {B : ExactStructureData D} {C : ExactStructureData T}
    {F : E ⥤ D} {G : D ⥤ T},
    isExactFunctorValue A B F → isExactFunctorValue B C G →
      isExactFunctorValue A C (F ⋙ G)

/-- A function on objects descends uniquely when it respects isomorphisms and conflations. -/
def ExistsUniqueLift : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    [EssentiallySmall.{w} E] (A : ExactStructureData E)
    {G : Type a} [AddCommGroup G] (f : E → G),
    (∀ ⦃X Y : E⦄, (X ≅ Y) → f X = f Y) →
    (∀ ⦃S : ShortComplex E⦄, A.IsConflation S → f S.X₂ = f S.X₁ + f S.X₃) →
    ∃! φ : exactKZeroValue.{w} A →+ G, ∀ X : E, φ (ofObjValue.{w} A X) = f X

def MapId : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    [EssentiallySmall.{w} E] (A : ExactStructureData E)
    (h : isExactFunctorValue A A (𝟭 E)),
    mapValue.{w, w} A A (𝟭 E) h = AddMonoidHom.id (exactKZeroValue.{w} A)

def MapEqOfIso : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {D : Type u'} [Category.{v'} D] [Preadditive D] [HasFiniteBiproducts D]
    [EssentiallySmall.{w} E] [EssentiallySmall.{w'} D]
    (A : ExactStructureData E) (B : ExactStructureData D)
    {F G : E ⥤ D} (_ : F ≅ G)
    (hF : isExactFunctorValue A B F) (hG : isExactFunctorValue A B G),
    mapValue.{w, w'} A B F hF = mapValue.{w, w'} A B G hG

/-- An exact equivalence induces the group isomorphism with the two indicated maps. -/
def ExactEquivalenceInvariance : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {D : Type u'} [Category.{v'} D] [Preadditive D] [HasFiniteBiproducts D]
    [EssentiallySmall.{w} E] [EssentiallySmall.{w'} D]
    (A : ExactStructureData E) (B : ExactStructureData D)
    (e : E ≌ D) (hF : isExactFunctorValue A B e.functor)
    (hG : isExactFunctorValue B A e.inverse),
    ∃ φ : exactKZeroValue.{w} A ≃+ exactKZeroValue.{w'} B,
      φ.toAddMonoidHom = mapValue.{w, w'} A B e.functor hF ∧
      φ.symm.toAddMonoidHom = mapValue.{w', w} B A e.inverse hG

def MapComp : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {D : Type u'} [Category.{v'} D] [Preadditive D] [HasFiniteBiproducts D]
    {T : Type u''} [Category.{v''} T] [Preadditive T] [HasFiniteBiproducts T]
    [EssentiallySmall.{w} E] [EssentiallySmall.{w'} D] [EssentiallySmall.{w''} T]
    (A : ExactStructureData E) (B : ExactStructureData D) (C : ExactStructureData T)
    (F : E ⥤ D) (G : D ⥤ T)
    (hF : isExactFunctorValue A B F) (hG : isExactFunctorValue B C G)
    (hFG : isExactFunctorValue A C (F ⋙ G)),
    mapValue.{w, w''} A C (F ⋙ G) hFG =
      (mapValue.{w', w''} B C G hG).comp (mapValue.{w, w'} A B F hF)

end KTheoryFoundations.Specs.A06Universal
