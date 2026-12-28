import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.D02_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C02_03

open CategoryTheory Limits
noncomputable section
namespace Specs.JointFoundations.FND08.Graph
universe w u

abbrev Part (J : Type w) [SmallCategory J] (κ : Cardinal.{w}) :=
  { p : Set J × Set (Arrow J) // HasCardinalLT p.1 κ ∧ HasCardinalLT p.2 κ ∧
    ∀ a ∈ p.2, a.left ∈ p.1 ∧ a.right ∈ p.1 }

variable {J : Type w} [SmallCategory J] {κ : Cardinal.{w}}
variable {C : Type u} [Category.{w} C] [HasColimitsOfSize.{w,w} C]
  (D : J ⥤ C) (S : Part J κ)

abbrev V := ↥S.val.1
abbrev E := ↥S.val.2
def src (a : E S) : V S := ⟨a.val.left, (S.property.2.2 _ a.property).1⟩
def tgt (a : E S) : V S := ⟨a.val.right, (S.property.2.2 _ a.property).2⟩
def vertices (v : V S) := D.obj v.val
def sources (a : E S) := D.obj a.val.left
def first : ∐ sources D S ⟶ ∐ vertices D S :=
  Sigma.desc fun a => Sigma.ι (vertices D S) (src S a)
def second : ∐ sources D S ⟶ ∐ vertices D S :=
  Sigma.desc fun a => D.map a.val.hom ≫ Sigma.ι (vertices D S) (tgt S a)
def piece := coequalizer (first D S) (second D S)
def leg (v : V S) : D.obj v.val ⟶ piece D S :=
  Sigma.ι (vertices D S) v ≫ coequalizer.π _ _

def inc {S T : Part J κ} (h : S ≤ T) (v : V S) : V T := ⟨v.val, h.1 v.property⟩

structure System where
  map : ∀ {S T : Part J κ}, S ≤ T → (piece D S ⟶ piece D T)
  fac : ∀ {S T : Part J κ} (h : S ≤ T) (v : V S), leg D S v ≫ map h = leg D T (inc h v)
  ident : ∀ S : Part J κ, map (le_refl S) = 𝟙 _
  trans : ∀ {S T U : Part J κ} (h : S ≤ T) (k : T ≤ U), map (h.trans k) = map h ≫ map k

def System.diagram {D : J ⥤ C} (F : System (κ := κ) D) : Part J κ ⥤ C where
  obj := piece D
  map f := F.map (leOfHom f)
  map_id := F.ident
  map_comp f g := F.trans (leOfHom f) (leOfHom g)

def graphFormula : Prop :=
  ∀ {C : Type u} [Category.{w} C] [HasColimitsOfSize.{w,w} C]
    {J : Type w} [SmallCategory J] {κ : Cardinal.{w}} (D : J ⥤ C) (S : Part J κ),
    (∀ a : E S, D.map a.val.hom ≫ leg D S (tgt S a) = leg D S (src S a)) ∧
    ∀ (X : C) (l : ∀ v : V S, D.obj v.val ⟶ X),
      (∀ a : E S, D.map a.val.hom ≫ l (tgt S a) = l (src S a)) →
      ∃! f : piece D S ⟶ X, ∀ v, leg D S v ≫ f = l v

def graphPresentation : Prop :=
  ∀ {C : Type u} [Category.{w} C] [HasColimitsOfSize.{w,w} C]
    {J : Type w} [SmallCategory J] (κ : Cardinal.{w}) [Fact κ.IsRegular] (D : J ⥤ C),
    IsCardinalFiltered (Part J κ) κ ∧
    ∃ F : System (κ := κ) D, ∀ c : Cocone D, IsColimit c →
      ∃ ι : F.diagram ⟶ (Functor.const _).obj c.pt,
        (∀ S v, leg D S v ≫ ι.app S = c.ι.app v.val) ∧
        Nonempty (IsColimit (Cocone.mk c.pt ι))

def pieces (P : ObjectProperty C) (κ : Cardinal.{w}) : ObjectProperty C :=
  fun X => ∃ (J : Type w) (_ : SmallCategory J) (D : J ⥤ C) (_ : ∀ j, P (D.obj j))
    (S : Part J κ), X = piece D S

def graphSmall : Prop :=
  ∀ {C : Type u} [Category.{w} C] [HasColimitsOfSize.{w,w} C]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] (P : ObjectProperty C)
    [ObjectProperty.EssentiallySmall.{w} P], P ≤ isCardinalPresentable C κ →
    pieces P κ ≤ isCardinalPresentable C κ ∧
    ∃ Q : ObjectProperty C, ObjectProperty.Small.{w} Q ∧ Q ≤ pieces P κ ∧ pieces P κ ≤ Q.isoClosure
end Specs.JointFoundations.FND08.Graph
