import Mathlib.CategoryTheory.EssentiallySmall
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.CategoryTheory.Opposites
import Mathlib.CategoryTheory.EssentialImage

/-! FND-08, conventions and chapters 1–2. All operations use Mathlib's
category instances. The source's gf is f ≫ g. The universe w bounds
small sets independently of the object and morphism universes. -/

open CategoryTheory Opposite
namespace Specs.JointFoundations.FND08

universe w v u v' u'

def CategoryDataType :=
  ∀ (C : Type u),
    Type (max u (v + 1))

abbrev CategoryData (C : Type u) : Type (max u (v + 1)) :=
  Category.{v} C

def IdentityType :=
  ∀ {C : Type u} [Category.{v} C] (X : C),
    X ⟶ X

abbrev Identity {C : Type u} [Category.{v} C] (X : C) : X ⟶ X :=
  𝟙 X

def ComposeType :=
  ∀ {C : Type u} [Category.{v} C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
    X ⟶ Z

abbrev Compose {C : Type u} [Category.{v} C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : X ⟶ Z :=
  f ≫ g

def OppositeCategoryType :=
  ∀ (C : Type u),
    Type u

abbrev OppositeCategory (C : Type u) : Type u :=
  Cᵒᵖ

def OppositeArrowType :=
  ∀ {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y),
    op Y ⟶ op X

abbrev OppositeArrow {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y) : op Y ⟶ op X :=
  f.op

def IsomorphismType :=
  ∀ {C : Type u} [Category.{v} C] (X Y : C),
    Type v

abbrev Isomorphism {C : Type u} [Category.{v} C] (X Y : C) : Type v :=
  X ≅ Y

def IsMonoType :=
  ∀ {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y),
    Prop

abbrev IsMono {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y) : Prop :=
  Mono f

def IsEpiType :=
  ∀ {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y),
    Prop

abbrev IsEpi {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y) : Prop :=
  Epi f

def FunctorsType :=
  ∀ (C : Type u) [Category.{v} C] (D : Type u') [Category.{v'} D],
    Type (max u v u' v')

abbrev Functors (C : Type u) [Category.{v} C] (D : Type u') [Category.{v'} D] : Type (max u v u' v') :=
  C ⥤ D

def TransformationsType :=
  ∀ {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (F G : C ⥤ D),
    Type (max u v')

abbrev Transformations {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (F G : C ⥤ D) : Type (max u v') :=
  F ⟶ G

def IsFullType :=
  ∀ {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (F : C ⥤ D),
    Prop

abbrev IsFull {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (F : C ⥤ D) : Prop :=
  F.Full

def IsFaithfulType :=
  ∀ {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (F : C ⥤ D),
    Prop

abbrev IsFaithful {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (F : C ⥤ D) : Prop :=
  F.Faithful

def IsEssSurjType :=
  ∀ {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (F : C ⥤ D),
    Prop

abbrev IsEssSurj {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (F : C ⥤ D) : Prop :=
  F.EssSurj

/-- The two natural isomorphisms are independent, with no triangle axiom. -/
def QuasiInverseType :=
  ∀ {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (F : C ⥤ D),
    Type (max u v u' v')

abbrev QuasiInverse {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (F : C ⥤ D) : Type (max u v u' v') :=
  Σ G : D ⥤ C, (𝟭 C ≅ F ⋙ G) × (G ⋙ F ≅ 𝟭 D)

def HasQuasiInverseType :=
  ∀ {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (F : C ⥤ D),
    Prop

abbrev HasQuasiInverse {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (F : C ⥤ D) : Prop :=
  Nonempty (QuasiInverse F)

/-- Count all arrows with both endpoints, including when C is empty. -/
def SmallAtType :=
  let _ := Type w
  ∀ (C : Type u) [Category.{v} C],
    Prop

abbrev SmallAt (C : Type u) [Category.{v} C] : Prop :=
  Small.{w} C ∧ Small.{w} (Σ X Y : C, X ⟶ Y)

def LocallySmallAtType :=
  let _ := Type w
  ∀ (C : Type u) [Category.{v} C],
    Prop

abbrev LocallySmallAt (C : Type u) [Category.{v} C] : Prop :=
  LocallySmall.{w} C

def PresheavesType :=
  ∀ (C : Type u) [Category.{v} C],
    Type (max u v (w + 1))

abbrev Presheaves (C : Type u) [Category.{v} C] : Type (max u v (w + 1)) :=
  Cᵒᵖ ⥤ Type w

def EnlargeSetsType :=
  Type w ⥤ Type (max w u)

abbrev EnlargeSets : Type w ⥤ Type (max w u) :=
  uliftFunctor.{u, w}

/-- The index type can be the entire object collection of a large category. -/
def ChooseFamilyType :=
  ∀ {I : Type u} {P : I → Type v} (h : ∀ i, Nonempty (P i)),
    (i : I) → P i

noncomputable abbrev ChooseFamily {I : Type u} {P : I → Type v} (h : ∀ i, Nonempty (P i)) : (i : I) → P i :=
  fun i => Classical.choice (h i)

end Specs.JointFoundations.FND08
