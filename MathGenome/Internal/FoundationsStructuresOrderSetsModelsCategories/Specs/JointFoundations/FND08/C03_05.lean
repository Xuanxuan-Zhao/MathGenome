import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Kan
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C03_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C03_02

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor CategoryTheory.Category Opposite
open scoped CategoryTheory.Prod
namespace Specs.JointFoundations.FND08.KanFormula
open Ends
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe i j k l m n
variable {A : Type i} [Category.{j} A] {B : Type k} [Category.{l} B]
  {C : Type m} [Category.{n} C] (K : A ⥤ B) (F : A ⥤ C) (b : B)

abbrev copies (a d : A) (_ : K.obj a ⟶ b) := F.obj d
abbrev factors (a d : A) (_ : b ⟶ K.obj a) := F.obj d

section
variable [∀ a d, HasCoproduct (copies K F b a d)]

def copower : Aᵒᵖ × A ⥤ C where
  obj x := ∐ copies K F b x.1.unop x.2
  map {x y} f := Sigma.desc fun u =>
    F.map f.2 ≫ Sigma.ι (copies K F b y.1.unop y.2) (K.map f.1.unop ≫ u)
  map_id x := by apply Sigma.hom_ext; intro u; simp; congr 1; simp
  map_comp f g := by apply Sigma.hom_ext; intro u; simp; congr 3; simp

def injections (L : B ⥤ C) (η : F ⟶ K ⋙ L) (a : A) :
    diag (copower K F b) a ⟶ L.obj b :=
  Sigma.desc fun u => η.app a ≫ L.map u
end

section
variable [∀ a d, HasProduct (factors K F b a d)]

def power : Aᵒᵖ × A ⥤ C where
  obj x := ∏ᶜ factors K F b x.1.unop x.2
  map {x y} f := Pi.lift fun u =>
    Pi.π (factors K F b x.1.unop x.2) (u ≫ K.map f.1.unop) ≫ F.map f.2
  map_id x := by apply Pi.hom_ext; intro u; simp; congr 1; simp
  map_comp f g := by apply Pi.hom_ext; intro u; simp; congr 2; simp

def projections (R : B ⥤ C) (θ : K ⋙ R ⟶ F) (a : A) :
    R.obj b ⟶ diag (power K F b) a :=
  Pi.lift fun u => R.map u ≫ θ.app a
end

def leftUP (L : B ⥤ C) (η : F ⟶ K ⋙ L) :=
  ∀ G : B ⥤ C, Function.Bijective (fun β : L ⟶ G => η ≫ whiskerLeft K β)

def rightUP (R : B ⥤ C) (θ : K ⋙ R ⟶ F) :=
  ∀ G : B ⥤ C, Function.Bijective (fun β : G ⟶ R => whiskerLeft K β ≫ θ)

def pointwiseLeft : Prop :=
  ∀ {A : Type i} [Category.{j} A] {B : Type k} [Category.{l} B]
    {C : Type m} [Category.{n} C] (K : A ⥤ B) (F : A ⥤ C)
    [∀ b, HasColimit (CostructuredArrow.proj K b ⋙ F)],
    ∃ (L : B ⥤ C) (η : F ⟶ K ⋙ L), leftUP K F L η ∧
      (∀ b, Nonempty (IsColimit ((LeftExtension.mk L η).coconeAt b))) ∧
      (∀ b [∀ a d, HasCoproduct (copies K F b a d)],
        isCoend (copower K F b) (injections K F b L η)) ∧
      (∀ [K.Full] [K.Faithful], IsIso η)

def pointwiseRight : Prop :=
  ∀ {A : Type i} [Category.{j} A] {B : Type k} [Category.{l} B]
    {C : Type m} [Category.{n} C] (K : A ⥤ B) (F : A ⥤ C)
    [∀ b, HasLimit (StructuredArrow.proj b K ⋙ F)],
    ∃ (R : B ⥤ C) (θ : K ⋙ R ⟶ F), rightUP K F R θ ∧
      (∀ b, Nonempty (IsLimit ((RightExtension.mk R θ).coneAt b))) ∧
      (∀ b [∀ a d, HasProduct (factors K F b a d)],
        isEnd (power K F b) (projections K F b R θ)) ∧
      (∀ [K.Full] [K.Faithful], IsIso θ)

def comparisons : Prop :=
  ∀ {A : Type i} [Category.{j} A] {B : Type k} [Category.{l} B]
    {C : Type m} [Category.{n} C] (K : A ⥤ B) (F : A ⥤ C) (L M : B ⥤ C),
    (∀ (η : F ⟶ K ⋙ L) (μ : F ⟶ K ⋙ M), leftUP K F L η → leftUP K F M μ →
      ∃! e : L ≅ M, η ≫ whiskerLeft K e.hom = μ) ∧
    (∀ (θ : K ⋙ L ⟶ F) (τ : K ⋙ M ⟶ F), rightUP K F L θ → rightUP K F M τ →
      ∃! e : L ≅ M, whiskerLeft K e.hom ≫ τ = θ)

def restrictionAdjoints : Prop :=
  ∀ {A : Type i} [Category.{j} A] {B : Type k} [Category.{l} B]
    {C : Type m} [Category.{n} C] (K : A ⥤ B),
    ((∀ F : A ⥤ C, ∃ (L : B ⥤ C) (η : F ⟶ K ⋙ L), leftUP K F L η) →
      ∃ T, Nonempty (T ⊣ (whiskeringLeft A B C).obj K)) ∧
    ((∀ F : A ⥤ C, ∃ (R : B ⥤ C) (θ : K ⋙ R ⟶ F), rightUP K F R θ) →
      ∃ T, Nonempty ((whiskeringLeft A B C).obj K ⊣ T))

end

universe i j k l m n
def cowedgeComma : Prop :=
  ∀ {A : Type i} [Category.{j} A] {B : Type k} [Category.{l} B]
    {C : Type m} [Category.{n} C] (K : A ⥤ B) (F : A ⥤ C) (b : B)
    [∀ a d, HasCoproduct (copies K F b a d)] (X : C)
    (p : ∀ a, diag (copower K F b) a ⟶ X),
    cowedge (copower K F b) p ↔
      ∀ (x y : CostructuredArrow K b) (f : x ⟶ y),
        F.map f.left ≫ Sigma.ι (copies K F b y.left y.left) y.hom ≫ p y.left =
          Sigma.ι (copies K F b x.left x.left) x.hom ≫ p x.left

def wedgeComma : Prop :=
  ∀ {A : Type i} [Category.{j} A] {B : Type k} [Category.{l} B]
    {C : Type m} [Category.{n} C] (K : A ⥤ B) (F : A ⥤ C) (b : B)
    [∀ a d, HasProduct (factors K F b a d)] (X : C)
    (p : ∀ a, X ⟶ diag (power K F b) a),
    wedge (power K F b) p ↔
      ∀ (x y : StructuredArrow b K) (f : x ⟶ y),
        (p x.right ≫ Pi.π (factors K F b x.right x.right) x.hom) ≫ F.map f.right =
          p y.right ≫ Pi.π (factors K F b y.right y.right) y.hom

/-- The maps on the common functor act on the individual summands and
factors by postcomposition and precomposition in B. -/
def transport : Prop :=
  ∀ {A : Type i} [Category.{j} A] {B : Type k} [Category.{l} B]
    {C : Type m} [Category.{n} C] (K : A ⥤ B) (F : A ⥤ C)
    (T : B ⥤ C) (b c : B) (v : b ⟶ c),
    (∀ (η : F ⟶ K ⋙ T) [∀ a d, HasCoproduct (copies K F b a d)]
      [∀ a d, HasCoproduct (copies K F c a d)] (a : A) (u : K.obj a ⟶ b),
      (Sigma.ι (copies K F b a a) u ≫ injections K F b T η a) ≫ T.map v =
       Sigma.ι (copies K F c a a) (u ≫ v) ≫ injections K F c T η a) ∧
    (∀ (θ : K ⋙ T ⟶ F) [∀ a d, HasProduct (factors K F b a d)]
      [∀ a d, HasProduct (factors K F c a d)] (a : A) (u : c ⟶ K.obj a),
      T.map v ≫ projections K F c T θ a ≫ Pi.π (factors K F c a a) u =
       projections K F b T θ a ≫ Pi.π (factors K F b a a) (v ≫ u))

def fullyFaithful : Prop :=
  ∀ {A : Type i} [Category.{j} A] {B : Type k} [Category.{l} B]
    {C : Type m} [Category.{n} C] (K : A ⥤ B) [K.Full] [K.Faithful]
    (F : A ⥤ C) (T : B ⥤ C),
    (∀ η : F ⟶ K ⋙ T, (LeftExtension.mk T η).IsPointwiseLeftKanExtension → IsIso η) ∧
    (∀ θ : K ⋙ T ⟶ F, (RightExtension.mk T θ).IsPointwiseRightKanExtension → IsIso θ)

end Specs.JointFoundations.FND08.KanFormula
