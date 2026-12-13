import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSite
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotKan
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.EssentiallySmall

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotGerms
open MotSite
open Mot hiding arrow
variable {k : Type u} [Field k] {X : Site k}

structure Neighborhood (x : (obj X).left) where
  base : Site k
  p : base ⟶ X
  et : Etale (arrow p)
  mark : Spec ((obj X).left.residueField x) ⟶ (obj base).left
  fac : mark ≫ arrow p = (obj X).left.fromSpecResidueField x

variable {x : (obj X).left}
@[ext] structure Refinement (A B : Neighborhood x) where
  hom : A.base ⟶ B.base
  over : hom ≫ B.p = A.p
  marked : A.mark ≫ arrow hom = B.mark

lemma compArrow {Y Z : Site k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    arrow (f ≫ g) = arrow f ≫ arrow g := by
  unfold arrow
  rw [Functor.map_comp, Over.comp_left]

instance : Category (Neighborhood x) where
  Hom := Refinement
  id A := ⟨𝟙 _, Category.id_comp _, by change _ ≫ 𝟙 _ = _; rw [Category.comp_id]⟩
  comp f g := ⟨f.hom ≫ g.hom, by rw [Category.assoc,g.over,f.over],
    by rw [compArrow, ← Category.assoc,f.marked,g.marked]⟩
  id_comp f := Refinement.ext (Category.id_comp _)
  comp_id f := Refinement.ext (Category.comp_id _)
  assoc f g h := Refinement.ext (Category.assoc _ _ _)

def forgetN (x : (obj X).left) : Neighborhood x ⥤ Site k where
  obj A := A.base
  map f := f.hom

def stages (x : (obj X).left) [EssentiallySmall.{u} (Neighborhood x)] : (SmallModel.{u} (Neighborhood x))ᵒᵖ ⥤ (Site k)ᵒᵖ :=
  (equivSmallModel (Neighborhood x)).inverse.op ⋙ (forgetN x).op

def germ (x : (obj X).left) [EssentiallySmall.{u} (Neighborhood x)]
    (C : Type (u+1)) [Category.{u} C] [HasColimits.{u} C] :
    ((Site k)ᵒᵖ ⥤ C) ⥤ C :=
  (Functor.whiskeringLeft _ _ _).obj (stages x) ⋙ colim

abbrev Pre (k : Type u) [Field k] := (Site k)ᵒᵖ ⥤ SSet.{u}

variable {P Q : Pre k}

def Locally (R : ∀ {Y : Site k}, (Y ⟶ X) → Prop) : Prop :=
  ∀ x : (obj X).left, ∃ A : Neighborhood x, R A.p

/-- Local injectivity and local surjectivity, i.e. the associated-sheaf
isomorphism test. Positive degrees are tested in the slice at each section. -/
def LocalIso (f : P ⟶ Q) : Prop :=
  ∀ X : Site k,
    (∀ a b, SSet.mapπ₀ (f.app (op X)) a = SSet.mapπ₀ (f.app (op X)) b →
      Locally (X := X) fun r => SSet.mapπ₀ (P.map r.op) a = SSet.mapπ₀ (P.map r.op) b) ∧
    (∀ b, Locally (X := X) fun {Y} r =>
      ∃ a, SSet.mapπ₀ (f.app (op Y)) a = SSet.mapπ₀ (Q.map r.op) b) ∧
    ∀ (n : ℕ) (s : Vertex (P.obj (op X))),
      (∀ a b, onGroup (f.app (op X)) (n+1) s a = onGroup (f.app (op X)) (n+1) s b →
        Locally (X := X) fun r => onGroup (P.map r.op) (n+1) s a = onGroup (P.map r.op) (n+1) s b) ∧
      ∀ b : homotopyGroup (n+1) ((f.app (op X)).app _ s),
        Locally (X := X) fun {Y} r => ∃ a,
          HEq (onGroup (f.app (op Y)) (n+1) ((P.map r.op).app _ s) a)
            (onGroup (Q.map r.op) (n+1) _ b)

namespace Expected
def filtered : Prop := ∀ {k : Type u} [Field k] {X : Site k} (x : (obj X).left),
  EssentiallySmall.{u} (Neighborhood x) ∧ IsCofiltered (Neighborhood x)

def detection : Prop := ∀ (k : Type u) [Field k]
    [∀ (X : Site k) (x : (obj X).left), EssentiallySmall.{u} (Neighborhood x)]
    {P Q : Pre k} (f : P ⟶ Q), (∀ A, (P.obj A).KanComplex) → (∀ A, (Q.obj A).KanComplex) →
    (LocalIso f ↔ ∀ (X : Site k) (x : (obj X).left), WeakEquivalence ((germ x SSet).map f))

/-- Derived computations in simplicial presheaves. Colimits and tensors
compute the simplicial replacement realization. Terminal objects and
pullbacks along fibrations compute finite homotopy limits. -/
def exactness : Prop := ∀ {k : Type u} [Field k] {X : Site k} (x : (obj X).left)
    [EssentiallySmall.{u} (Neighborhood x)],
    let G := germ x SSet
    PreservesColimitsOfSize.{u,u} G ∧ PreservesFiniteLimits G ∧
    (∀ K : SSet.{u}, PreservesColimitsOfShape (SmallModel.{u} (Neighborhood x))ᵒᵖ
      (MonoidalCategory.tensorRight K)) ∧
    ∀ {P Q : Pre k} (f : P ⟶ Q),
      ((∀ A, Fibration (f.app A)) → Fibration (G.map f)) ∧
      ((∀ A, WeakEquivalence (f.app A)) → WeakEquivalence (G.map f))

/-- Discrete pushout model of the square map (the W to V leg is monic). -/
def generators : Prop := ∀ {k : Type u} [Field k] {T : Site k} (x : (obj T).left)
    [EssentiallySmall.{u} (Neighborhood x)],
    let H := yoneda ⋙ germ x (Type u)
    (∀ E : Site k, IsEmpty (obj E).left → IsEmpty (H.obj E)) ∧
    ∀ {X U V W : Site k} (j : U ⟶ X) (p : V ⟶ X) (a : W ⟶ U) (b : W ⟶ V),
      Elementary (arrow j) (arrow p) → IsPullback (arrow a) (arrow b) (arrow j) (arrow p) →
      Mono (H.map b) ∧ IsPushout (H.map a) (H.map b) (H.map j) (H.map p)
end Expected
end GeoVolumeTwo.MotGerms
