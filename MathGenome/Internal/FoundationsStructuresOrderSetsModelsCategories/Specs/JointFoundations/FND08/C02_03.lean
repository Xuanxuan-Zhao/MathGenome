import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Cones
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers

open CategoryTheory CategoryTheory.Limits

namespace Specs.JointFoundations.FND08

universe w v u

def limitFromFork : Prop :=
  ∀ {C : Type u} [Category.{v} C] {J : Type w} [SmallCategory J] (D : J ⥤ C)
    (P : Fan D.obj) (Q : Fan fun a : Σ p : J × J, p.1 ⟶ p.2 => D.obj a.1.2)
    (_ : IsLimit P) (hQ : IsLimit Q),
    let s := hQ.lift (Fan.mk P.pt fun a => P.π.app ⟨a.1.1⟩ ≫ D.map a.2)
    let t := hQ.lift (Fan.mk P.pt fun a => P.π.app ⟨a.1.2⟩)
    ∀ e : Fork s t, IsLimit e →
      ∃ c : Cone D, Nonempty (IsLimit c) ∧
        ∃ h : c.pt = e.pt, ∀ j, c.π.app j = eqToHom h ≫ e.ι ≫ P.π.app ⟨j⟩

def colimitFromCofork : Prop :=
  ∀ {C : Type u} [Category.{v} C] {J : Type w} [SmallCategory J] (D : J ⥤ C)
    (P : Cofan D.obj) (Q : Cofan fun a : Σ p : J × J, p.1 ⟶ p.2 => D.obj a.1.1)
    (_ : IsColimit P) (hQ : IsColimit Q),
    let s := hQ.desc (Cofan.mk P.pt fun a => D.map a.2 ≫ P.ι.app ⟨a.1.2⟩)
    let t := hQ.desc (Cofan.mk P.pt fun a => P.ι.app ⟨a.1.1⟩)
    ∀ e : Cofork s t, IsColimit e →
      ∃ c : Cocone D, Nonempty (IsColimit c) ∧
        ∃ h : e.pt = c.pt, ∀ j, c.ι.app j = P.ι.app ⟨j⟩ ≫ e.π ≫ eqToHom h

def smallLimits : Prop :=
  ∀ (C : Type u) [Category.{v} C] [HasProducts.{w} C] [HasEqualizers C],
    HasLimitsOfSize.{w,w} C

def smallColimits : Prop :=
  ∀ (C : Type u) [Category.{v} C] [HasCoproducts.{w} C] [HasCoequalizers C],
    HasColimitsOfSize.{w,w} C

def finiteLimitsBinary : Prop :=
  ∀ (C : Type u) [Category.{v} C] [HasTerminal C] [HasBinaryProducts C] [HasEqualizers C]
    (J : Type w) [SmallCategory J] [Finite (Σ p : J × J, p.1 ⟶ p.2)], HasLimitsOfShape J C

def finiteColimitsBinary : Prop :=
  ∀ (C : Type u) [Category.{v} C] [HasInitial C] [HasBinaryCoproducts C] [HasCoequalizers C]
    (J : Type w) [SmallCategory J] [Finite (Σ p : J × J, p.1 ⟶ p.2)], HasColimitsOfShape J C

def finiteLimitsPullbacks : Prop :=
  ∀ (C : Type u) [Category.{v} C] [HasTerminal C] [HasPullbacks C]
    (J : Type w) [SmallCategory J] [Finite (Σ p : J × J, p.1 ⟶ p.2)], HasLimitsOfShape J C

def finiteColimitsPushouts : Prop :=
  ∀ (C : Type u) [Category.{v} C] [HasInitial C] [HasPushouts C]
    (J : Type w) [SmallCategory J] [Finite (Σ p : J × J, p.1 ⟶ p.2)], HasColimitsOfShape J C

def diagonalEqualizer : Prop :=
  ∀ {C : Type u} [Category.{v} C] {X Y : C} (f g : X ⟶ Y) [HasBinaryProduct Y Y]
    [HasPullback (prod.lift f g) (prod.lift (𝟙 Y) (𝟙 Y))],
    let i := pullback.fst (prod.lift f g) (prod.lift (𝟙 Y) (𝟙 Y))
    ∃ h : i ≫ f = i ≫ g, Nonempty (IsLimit (Fork.ofι i h))

def codiagonalCoequalizer : Prop :=
  ∀ {C : Type u} [Category.{v} C] {X Y : C} (f g : X ⟶ Y) [HasBinaryCoproduct X X]
    [HasPushout (coprod.desc f g) (coprod.desc (𝟙 X) (𝟙 X))],
    let i := pushout.inl (coprod.desc f g) (coprod.desc (𝟙 X) (𝟙 X))
    ∃ h : f ≫ i = g ≫ i, Nonempty (IsColimit (Cofork.ofπ i h))

end Specs.JointFoundations.FND08
