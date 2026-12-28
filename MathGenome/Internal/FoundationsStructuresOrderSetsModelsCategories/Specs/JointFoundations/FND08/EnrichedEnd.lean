import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.D01_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Cones
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

open CategoryTheory MonoidalCategory Limits
noncomputable section
namespace Specs.JointFoundations.FND08.EnrichedEnd
universe v u w

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V]
  [MonoidalClosed V] {A : Type w} [P : VCategory V A] [Q : VCategory V V]
  (h : Q.Hom = InternalHom)
  (F G H : VFunctor V A V)

/-- The hypothesis on the target holds definitionally for D01-01's closedEnrichment.
No preservation laws are needed beyond the existence of the action maps. -/
def act (b c : A) : P.Hom b c ⊗ F.obj b ⟶ F.obj c :=
  (RightTensorHomEquiv _ _ _).symm
    (F.map b c ≫ eqToHom (congrFun (congrFun h (F.obj b)) (F.obj c)))

def swap (T X Y : V) : T ⊗ (X ⊗ Y) ⟶ X ⊗ (T ⊗ Y) :=
  (α_ _ _ _).inv ≫ (β_ T X).hom ▷ Y ≫ (α_ _ _ _).hom

def Natural (T : V) (θ : ∀ b, T ⊗ F.obj b ⟶ G.obj b) : Prop :=
  ∀ b c, T ◁ act h F b c ≫ θ c =
    swap T (P.Hom b c) (F.obj b) ≫ _ ◁ θ b ≫ act h G b c

variable [HasProducts.{w} V] [HasEqualizers V]

abbrev families := ∏ᶜ fun b => InternalHom (F.obj b) (G.obj b)
abbrev squares := ∏ᶜ fun p : A × A =>
  InternalHom (P.Hom p.1 p.2 ⊗ F.obj p.1) (G.obj p.2)

def atObj (b : A) : families F G ⊗ F.obj b ⟶ G.obj b :=
  Pi.π (fun a => InternalHom (F.obj a) (G.obj a)) b ▷ _ ≫ rightEval _ _

def first : families F G ⟶ squares F G :=
  Pi.lift fun p => RightTensorHomEquiv _ _ _
    (_ ◁ act h F p.1 p.2 ≫ atObj F G p.2)

def second : families F G ⟶ squares F G :=
  Pi.lift fun p => RightTensorHomEquiv _ _ _
    (swap _ _ _ ≫ _ ◁ atObj F G p.1 ≫ act h G p.1 p.2)

abbrev NatObj := equalizer (first h F G) (second h F G)

def component (b : A) : NatObj h F G ⊗ F.obj b ⟶ G.obj b :=
  equalizer.ι (first h F G) (second h F G) ▷ _ ≫ atObj F G b

def represents : Prop :=
  ∀ (V : Type u) [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V]
    [MonoidalClosed V] (A : Type w) [P : VCategory V A] [Q : VCategory V V]
    (h : Q.Hom = InternalHom) [HasProducts.{w} V] [HasEqualizers V]
    (F G : VFunctor V A V) (T : V),
    (∀ f : T ⟶ NatObj h F G,
      Natural h F G T (fun b => f ▷ _ ≫ component h F G b)) ∧
    ∀ θ, Natural h F G T θ →
      ∃! f : T ⟶ NatObj h F G, ∀ b, f ▷ _ ≫ component h F G b = θ b

def functorCategory : Prop :=
  ∀ (V : Type u) [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V]
    [MonoidalClosed V] (A : Type w) [P : VCategory V A] [Q : VCategory V V]
    (h : Q.Hom = InternalHom) [HasProducts.{w} V] [HasEqualizers V],
    ∃ (E : VCategory V (VFunctor V A V))
      (i : ∀ F : VFunctor V A V, 𝟙_ V ⟶ NatObj h F F)
      (m : ∀ F G H : VFunctor V A V, NatObj h G H ⊗ NatObj h F G ⟶ NatObj h F H),
      E.Hom = (fun F G => NatObj h F G) ∧ HEq E.id i ∧ HEq E.comp m ∧
      (∀ F b, i F ▷ _ ≫ component h F F b = (λ_ _).hom) ∧
      ∀ F G H b, m F G H ▷ _ ≫ component h F H b =
        (α_ _ _ _).hom ≫ _ ◁ component h F G b ≫ component h G H b

end Specs.JointFoundations.FND08.EnrichedEnd
