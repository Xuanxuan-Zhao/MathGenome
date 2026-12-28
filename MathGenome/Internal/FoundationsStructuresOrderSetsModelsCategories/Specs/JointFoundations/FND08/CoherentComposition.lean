import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.CoherentMapping
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.WideComposition

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite SSet
open scoped Simplicial
noncomputable section
namespace Specs.JointFoundations.FND08.CoherentComposition
open WideComposition
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

abbrev Comparison := ∀ {A : Type u} [S : SimplicialCategory.{u} A] (a b : A),
  S.Hom a b ⟶ Wide.M a b

variable (t : Comparison.{u}) (W : Theory.{u})
variable {A : Type u} [S : SimplicialCategory.{u} A]

def onHom [Quasicategory (CoherentNerve A)] (a b : A) :=
  (W.classes (PQ.vertex a) (PQ.vertex b)) ∘ mapπ₀ (t a b)

/-- Hom bijections preserve the operations on representatives, so these
operations descend uniquely to components. -/
def compatible [Quasicategory (CoherentNerve A)] (a b c : A) : Prop :=
  let P := PQ.vertex a
  let Q := PQ.vertex b
  let R := PQ.vertex c
  (∃ L : S.Hom b c ⊗ S.Hom a b ⟶ Tri P Q R,
    L ≫ short P Q R = (β_ _ _).hom ≫ (t a b ⊗ₘ t b c) ∧
    L ≫ long P Q R = S.comp a b c ≫ t a c) ∧
  (∃ H : (S.Hom b c ⊗ S.Hom a b) ⊗ Δ[1] ⟶ Wide.M a c,
    ι₀ ≫ H = (β_ _ _).hom ≫ (t a b ⊗ₘ t b c) ≫ W.compose P Q R ∧
    ι₁ ≫ H = S.comp a b c ≫ t a c) ∧
  (t a a).app _ (PQ.unit a (op ⦋0⦌)) = W.point P P (.id P) ∧
  Function.Bijective (onHom t W a b) ∧
  onHom t W a a (π₀.mk (PQ.unit a (op ⦋0⦌))) = 𝟙 _ ∧
  ∀ (x : (S.Hom a b) _⦋0⦌) (y : (S.Hom b c) _⦋0⦌),
    onHom t W a c (π₀.mk ((S.comp a b c).app _ (y,x))) =
      onHom t W a b (π₀.mk x) ≫ onHom t W b c (π₀.mk y)

def result : Prop :=
  ∃ t : Comparison.{u}, ∃ W : Theory.{u}, Natural W ∧
    (∀ {A : Type u} [S : SimplicialCategory.{u} A] (a b : A) (n : SimplexCategory)
      (x : (S.Hom a b).obj (op n)), Wide.Matches (n := n) ((t a b).app _ x)
      (Wide.pinch.app n ≫ PQ.proj.app n ≫ yonedaEquiv.symm x)) ∧
    (∀ {A : Type u} [S : SimplicialCategory.{u} A], LocallyKan A →
      Function.Bijective (fun a : A => vertex (PQ.vertex a)) ∧
      ∃ h : Quasicategory (CoherentNerve A), ∀ a b c : A,
        Mapping.tests (t a b) ∧ compatible t W a b c) ∧
    ∀ {A B : Type u} [S : SimplicialCategory.{u} A] [U : SimplicialCategory.{u} B]
      (F : SimplicialFunctor A B) (a b : A),
      (∀ n (x : (S.Hom a b).obj n),
        ((t (F.obj a) (F.obj b)).app _ ((F.map a b).app _ x)).val =
          ((t a b).app _ x).val ≫ CoherentNerveMap F) ∧
      ∀ [Quasicategory (CoherentNerve A)] [Quasicategory (CoherentNerve B)]
        (x : π₀ (S.Hom a b)),
        HEq (onHom t W _ _ (mapπ₀ (F.map a b) x))
          (W.edges.push (CoherentNerveMap F) (onHom t W a b x))

namespace Large
universe v

abbrev Upl.{w} (X : SSet.{u}) := SSet.uliftFunctor.{w,u}.obj X

def upComponents.{w} (X : SSet.{u}) : π₀ X → π₀ (Upl.{u,w} X) :=
  π₀.lift (fun x => π₀.mk (X := Upl.{u,w} X) ⟨x⟩) fun _ _ e =>
    π₀.sound ⟨⟨e.edge⟩,congrArg ULift.up e.src_eq,congrArg ULift.up e.tgt_eq⟩

def upComp {A : Type v} [S : SimplicialCategory.{u} A] (a b c : A) :
    Upl.{u,v} (S.Hom b c) ⊗ Upl.{u,v} (S.Hom a b) ⟶ Upl.{u,v} (S.Hom a c) where
  app _ := ↾fun z => ⟨(S.comp a b c).app _ (z.1.down,z.2.down)⟩
  naturality i j f := by
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨y⟩,⟨x⟩⟩
    exact congrArg ULift.up (congrArg (fun g : (S.Hom b c ⊗ S.Hom a b).obj i ⟶ (S.Hom a c).obj j => g (y,x)) ((S.comp a b c).naturality f))

abbrev Comparison := ∀ {A : Type v} [S : SimplicialCategory.{u} A] (a b : A),
  Upl.{u,v} (S.Hom a b) ⟶ Wide.M a b

variable (t : Comparison.{u,v}) (W : Theory.{max u v})
variable {A : Type v} [S : SimplicialCategory.{u} A]

def onHom [Quasicategory (CoherentNerve A)] (a b : A) :=
  (W.classes (PQ.vertex a) (PQ.vertex b)) ∘ mapπ₀ (t a b) ∘ upComponents.{u,v} (S.Hom a b)

/-- Hom bijections preserve the operations on representatives, so these
operations descend uniquely to components. -/
def compatible [Quasicategory (CoherentNerve A)] (a b c : A) : Prop :=
  let P := PQ.vertex a
  let Q := PQ.vertex b
  let R := PQ.vertex c
  (∃ L : Upl.{u,v} (S.Hom b c) ⊗ Upl.{u,v} (S.Hom a b) ⟶ Tri P Q R,
    L ≫ short P Q R = (β_ _ _).hom ≫ (t a b ⊗ₘ t b c) ∧
    L ≫ long P Q R = upComp a b c ≫ t a c) ∧
  (∃ H : (Upl.{u,v} (S.Hom b c) ⊗ Upl.{u,v} (S.Hom a b)) ⊗ Δ[1] ⟶ Wide.M a c,
    ι₀ ≫ H = (β_ _ _).hom ≫ (t a b ⊗ₘ t b c) ≫ W.compose P Q R ∧
    ι₁ ≫ H = upComp a b c ≫ t a c) ∧
  (t a a).app _ ⟨PQ.unit a (op ⦋0⦌)⟩ = W.point P P (.id P) ∧
  Function.Bijective (onHom t W a b) ∧
  onHom t W a a (π₀.mk (PQ.unit a (op ⦋0⦌))) = 𝟙 _ ∧
  ∀ (x : (S.Hom a b) _⦋0⦌) (y : (S.Hom b c) _⦋0⦌),
    onHom t W a c (π₀.mk ((S.comp a b c).app _ (y,x))) =
      onHom t W a b (π₀.mk x) ≫ onHom t W b c (π₀.mk y)

def result : Prop :=
  ∃ t : Comparison.{u,v}, ∃ W : Theory.{max u v}, Natural W ∧
    (∀ {A : Type v} [S : SimplicialCategory.{u} A] (a b : A) (n : SimplexCategory)
      (x : (S.Hom a b).obj (op n)), Wide.Matches (n := n) ((t a b).app _ ⟨x⟩)
      (Wide.pinch.app n ≫ PQ.proj.app n ≫ yonedaEquiv.symm x)) ∧
    (∀ {A : Type v} [S : SimplicialCategory.{u} A], LocallyKan A →
      Function.Bijective (fun a : A => vertex (PQ.vertex a)) ∧
      ∃ h : Quasicategory (CoherentNerve A), ∀ a b c : A,
        (let f := Mapping.compare (Wide.pinch ≫ PQ.proj) (S.Hom a b)
         Mapping.tests f ∧ ∃ e : Upl.{u,v} ((Models.R Wide.W).obj (S.Hom a b)) ≅ Wide.M a b,
           t a b = (SSet.uliftFunctor.{v,u}).map f ≫ e.hom) ∧ compatible t W a b c) ∧
    ∀ {A B : Type v} [S : SimplicialCategory.{u} A] [U : SimplicialCategory.{u} B]
      (F : SimplicialFunctor A B) (a b : A),
      (∀ n (x : (S.Hom a b).obj n),
        ((t (F.obj a) (F.obj b)).app _ ⟨(F.map a b).app _ x⟩).val =
          ((t a b).app _ ⟨x⟩).val ≫ CoherentNerveMap F) ∧
      ∀ [Quasicategory (CoherentNerve A)] [Quasicategory (CoherentNerve B)]
        (x : π₀ (S.Hom a b)),
        HEq (onHom t W _ _ (mapπ₀ (F.map a b) x))
          (W.edges.push (CoherentNerveMap F) (onHom t W a b x))

end Large
end Specs.JointFoundations.FND08.CoherentComposition
