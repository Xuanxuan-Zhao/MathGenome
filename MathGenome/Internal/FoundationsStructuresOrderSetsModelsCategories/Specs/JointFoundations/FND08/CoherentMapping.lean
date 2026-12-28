import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.ModelHomotopies
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.KanComparison

open CategoryTheory Limits SSet MonoidalCategory Opposite
open scoped Simplicial
noncomputable section
namespace Specs.JointFoundations.FND08.Mapping
open Models
universe u v

def arrowHom (K : SSet.{u}) (a b : Bool) : SSet.{u} :=
  match a, b with
  | false, true => K
  | true, false => (Functor.const _).obj PEmpty
  | _, _ => 𝟙_ SSet

def twoObjects : Prop :=
  ∀ (K : SSet.{u}) [KanComplex K], ∃ S : SimplicialCategory.{u} Bool,
    ∃ h : S.Hom = arrowHom K, @LocallyKan Bool S ∧
    (letI := S
     ∃ (e : PQ.R false true ≅ (R PQ.Q).obj K)
       (d : Wide.M false true ≅ (R Wide.W).obj K),
       (∀ n z, PQ.Matches (a := false) (b := true) (n := n) z
         (by exact (e.hom.app (op n) z).down ≫
           eqToHom (show K = S.Hom false true from by rw [h]; rfl))) ∧
       (∀ n z, Wide.Matches (a := false) (b := true) (n := n) z
         (by exact (d.hom.app (op n) z).down ≫
           eqToHom (show K = S.Hom false true from by rw [h]; rfl))))

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
def adj (C : Diagram.{u}) : L C ⊣ R C := Presheaf.uliftYonedaAdjunction.{0}
  (SSet.stdSimplex.{u}.leftKanExtension C) (SSet.stdSimplex.{u}.leftKanExtensionUnit C)

def compare {C : Diagram.{u}} (q : C ⟶ stdSimplex) (K : SSet.{u}) :
    K ⟶ (R C).obj K :=
  (adj C).homEquiv _ _ ((projection q).app K)

def tests {K Y : SSet.{u}} (f : K ⟶ Y) : Prop :=
  KanComplex Y ∧ Function.Bijective (mapπ₀ f) ∧
  (∀ n (v : K _⦋0⦌), Function.Bijective (basedMap v f rfl (n+1))) ∧
  WeakHomotopyEquivalence f

def pinch (K : SSet.{u}) : (R PQ.Q).obj K ⟶ (R Wide.W).obj K where
  app n := TypeCat.ofHom fun z => ⟨Wide.pinch.app n.unop ≫ z.down⟩
  naturality n m f := by
    apply ConcreteCategory.hom_ext
    intro z
    exact congrArg ULift.up (show Wide.pinch.app m.unop ≫ PQ.Q.map f.unop ≫ z.down =
      Wide.W.map f.unop ≫ Wide.pinch.app n.unop ≫ z.down by
        rw [← Category.assoc, ← Wide.pinch.naturality, Category.assoc])

def models : Prop :=
  ∀ (K : SSet.{u}) [KanComplex K],
    tests (compare PQ.proj K) ∧ tests (compare (Wide.pinch ≫ PQ.proj) K) ∧
    tests (pinch K) ∧ compare PQ.proj K ≫ pinch K = compare (Wide.pinch ≫ PQ.proj) K

/-- With arbitrary object universe use the small presheaves R as representatives.
The identifications and functoriality specify all simplex operators and postcomposition. -/
def representatives : Prop :=
  PQ.Identification.{u,v} ∧ Wide.Identification.{u,v} ∧
  PQ.Functorial.{u,v} ∧ Wide.Functorial.{u,v} ∧ Wide.Comparison.{u,v} ∧
  ∀ (A : Type v) [S : SimplicialCategory.{u} A], LocallyKan A → ∀ a b : A,
    tests (compare PQ.proj (S.Hom a b)) ∧ tests (pinch (S.Hom a b)) ∧
    tests (compare PQ.proj (S.Hom a b) ≫ pinch _)

def coherent : Prop :=
  ∃ t : ∀ {A : Type u} [S : SimplicialCategory.{u} A] (a b : A),
      S.Hom a b ⟶ PQ.R a b,
    (∀ {A : Type u} [S : SimplicialCategory.{u} A] (a b : A) (n : SimplexCategory)
      (x : (S.Hom a b).obj (op n)),
      PQ.Matches (n := n) ((t a b).app _ x) (PQ.proj.app n ≫ yonedaEquiv.symm x) ∧
      Wide.Matches (n := n) (((t a b) ≫ RightPinch _ _).app _ x)
        (Wide.pinch.app n ≫ PQ.proj.app n ≫ yonedaEquiv.symm x)) ∧
    (∀ {A : Type u} [S : SimplicialCategory.{u} A], LocallyKan A → ∀ a b : A,
      tests (t a b) ∧ tests (RightPinch (PQ.vertex a) (PQ.vertex b)) ∧
      tests (t a b ≫ RightPinch _ _)) ∧
    (∀ {A B : Type u} [S : SimplicialCategory.{u} A] [U : SimplicialCategory.{u} B]
      (F : SimplicialFunctor A B) (a b : A) (n : SimplexCategory)
      (x : (S.Hom a b).obj (op n)),
      ((t (F.obj a) (F.obj b)).app _ ((F.map a b).app _ x)).val =
        ((t a b).app _ x).val ≫ CoherentNerveMap F ∧
      ((t (F.obj a) (F.obj b) ≫ RightPinch _ _).app _ ((F.map a b).app _ x)).val =
        ((t a b ≫ RightPinch _ _).app _ x).val ≫ CoherentNerveMap F)

/-- On a discrete hom the two comparison maps identify the target models
with the ordinary morphism set. These squares specify the maps over it. -/
def naturalModels : Prop :=
  (∀ {K Y : SSet.{u}} (f : K ⟶ Y),
    f ≫ compare PQ.proj Y = compare PQ.proj K ≫ (R PQ.Q).map f ∧
    (R PQ.Q).map f ≫ pinch Y = pinch K ≫ (R Wide.W).map f) ∧
  ∀ (I : Type u),
    let B : SSet.{u} := (Functor.const _).obj I
    IsIso (compare PQ.proj B) ∧ IsIso (pinch B) ∧ IsIso (compare (Wide.pinch ≫ PQ.proj) B)

def fibers : Prop :=
  ∀ {X Y : SSet.{u}} [KanComplex X] [KanComplex Y] (f : X ⟶ Y),
    WeakHomotopyEquivalence f → ∀ (I : Type u)
    (g : Y ⟶ (Functor.const _).obj I) (i : I)
    {P Q : SSet.{u}} (l : P ⟶ Δ[0]) (r : P ⟶ X) (a : Q ⟶ Δ[0]) (b : Q ⟶ Y),
    IsPullback l r (SSet.const (X := Δ[0]) (Y := (Functor.const _).obj I) i) (f ≫ g) →
    IsPullback a b (SSet.const (X := Δ[0]) (Y := (Functor.const _).obj I) i) g →
    ∀ p : P ⟶ Q, p ≫ b = r ≫ f → WeakHomotopyEquivalence p

end Specs.JointFoundations.FND08.Mapping
