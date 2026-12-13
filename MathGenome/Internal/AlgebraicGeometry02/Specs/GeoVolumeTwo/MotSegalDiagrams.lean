import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotRelations
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYoneda
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotKan
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
import Mathlib.AlgebraicTopology.SimplicialSet.NerveCodiscrete
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite SSet
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotCategoriesComparison
open Mot SSet.HomotopyCategory MonoidalClosed
variable {C A : SSet.{u}}

def edgeInvertible (e : C _⦋1⦌) : Prop := IsIso (homMk (Edge.mk' e))

private lemma invEdge {x y : Vertex C} (e : Edge x y) :
    edgeInvertible e.edge ↔ IsIso (homMk e) := by
  cases e with
  | mk e h k => subst x y; rfl

/-- The subcomplex on simplices with all edges invertible. -/
def maximalGroupoid (C : SSet.{u}) : C.Subcomplex where
  obj n := {x | ∀ a : ⦋1⦌ ⟶ n.unop, edgeInvertible (C.map a.op x)}
  map := by
    intro n m f x hx a
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    exact hx (a ≫ f.unop)

def onGroupoid {B : SSet.{u}} (f : A ⟶ B) :
    (maximalGroupoid A).toSSet ⟶ (maximalGroupoid B).toSSet where
  app n := ↾fun x => ⟨f.app n x.val, by
    intro a
    rw [← NatTrans.naturality_apply]
    let e := Edge.mk' (A.map a.op x.val)
    have : IsIso (homMk e) := x.property a
    apply (invEdge (e.map f)).mpr
    rw [← mapHomotopyCategory_map_homMk]
    exact (mapHomotopyCategory f).map_isIso (homMk e)⟩
  naturality := by
    intro n m a
    ext x
    apply Subtype.ext
    exact NatTrans.naturality_apply f a x.val

abbrev level (m : ℕ) (C : SSet.{u}) := (maximalGroupoid (Mapping Δ[m] C)).toSSet
open MonoidalClosed

/-- A vertex of the core has no restriction beyond being a vertex. -/
def vertexCore (C : SSet.{u}) : Vertex (maximalGroupoid C).toSSet ≃ Vertex C where
  toFun x := x.val
  invFun x := ⟨x,by
    intro a
    have : a = SimplexCategory.σ 0 := Subsingleton.elim _ _
    subst a
    apply (invEdge (Edge.id x)).mpr
    rw [homMk_id]
    infer_instance⟩
  left_inv _ := rfl
  right_inv _ := rfl

def levelVertices (m : ℕ) (C : SSet.{u}) : Vertex (level m C) ≃ C _⦋m⦌ :=
  (vertexCore _).trans <| SSet.yonedaEquiv.symm.trans <|
    (show (Δ[0] ⟶ Mapping Δ[m] C) ≃ (Δ[m] ⊗ Δ[0] ⟶ C) from
      ⟨uncurry,curry,curry_uncurry,uncurry_curry⟩).trans <|
      (Iso.homCongr (show Δ[m] ⊗ Δ[0] ≅ Δ[m] from
        (whiskerLeftIso _ (stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit)) ≪≫ ρ_ _) (Iso.refl _)).trans
          SSet.yonedaEquiv

section SimplicialSpaces
attribute [local instance] uliftCategory

abbrev simplexIndex := nerve (ULift.{u+1} SimplexCategory)

abbrev simplicialSpaces := Mot.Yoneda.presheaves simplexIndex.{u}
end SimplicialSpaces

def coreFunctor : SSet.{u} ⥤ SSet.{u} where
  obj A := (maximalGroupoid A).toSSet
  map f := onGroupoid f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Joyal and Tierney's Γ, retaining both simplicial directions. -/
def gamma : SSet.{u} ⥤ SimplexCategoryᵒᵖ ⥤ SSet.{u} :=
  ((stdSimplex.op ⋙ internalHom).flip) ⋙
    (Functor.whiskeringRight _ _ _).obj coreFunctor

def zeroRow : (SimplexCategoryᵒᵖ ⥤ SSet.{u}) ⥤ SSet.{u} :=
  (Functor.whiskeringRight _ _ _).obj ((evaluation _ _).obj (op ⦋0⦌))

def atZero (A : SSet.{u}) : A ⟶ A ⊗ Δ[0] :=
  (ρ_ _).inv ≫ (A ◁ (stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit).inv)

lemma atZero_naturality {B : SSet.{u}} (f : A ⟶ B) :
    atZero A ≫ (f ▷ Δ[0]) = f ≫ atZero B := by
  unfold atZero
  rw [Category.assoc, whisker_exchange, ← Category.assoc, ← rightUnitor_inv_naturality,Category.assoc]

lemma levelVertices_apply {m : ℕ} (x : Vertex (level m C)) :
    levelVertices m C x =
      SSet.yonedaEquiv (atZero Δ[m] ≫ uncurry (SSet.yonedaEquiv.symm x.val)) := by
  change SSet.yonedaEquiv (atZero Δ[m] ≫ uncurry (SSet.yonedaEquiv.symm x.val) ≫ 𝟙 C) = _
  rw [Category.comp_id]

def recover (C : SSet.{u}) : zeroRow.obj (gamma.obj C) ≅ C :=
  NatIso.ofComponents (fun n => (levelVertices n.unop.len C).toIso) (by
    intro n m f
    ext x
    change Vertex (level n.unop.len C) at x
    change levelVertices m.unop.len C
      (onGroupoid ((pre (stdSimplex.map f.unop)).app C) |>.app _ <| x) =
        C.map f (levelVertices n.unop.len C x)
    erw [levelVertices_apply,levelVertices_apply]
    change SSet.yonedaEquiv (atZero _ ≫ uncurry (SSet.yonedaEquiv.symm
      (((pre (stdSimplex.map f.unop)).app C).app _ x.val))) =
      C.map f.unop.op _
    erw [← SSet.yonedaEquiv_symm_comp,uncurry_pre_app,SSet.yonedaEquiv_naturality,
      ← Category.assoc,atZero_naturality,Category.assoc])

abbrev endpointInclusion : (𝟙_ SSet.{u}) ⟶ coherentIso.{u} := SSet.const coherentIso.x₀
namespace Spine
open SSet.stdSimplex
variable {n d : ℕ}

/-- Simplices whose vertices lie on a single consecutive edge or vertex. -/
def chain (n : ℕ) : (Δ[n] : SSet.{u}).Subcomplex where
  obj _ := {x | ∀ i j, ((objEquiv x).toOrderHom i).val ≤
    ((objEquiv x).toOrderHom j).val + 1}
  map f _ h i j := h (f.unop.toOrderHom i) (f.unop.toOrderHom j)

end Spine
namespace Weighted
variable {A C T B : SSet.{u}}

/-- A T-parametrized compatible family in Γ(C) over the simplices of A. -/
@[ext]
structure Cone (A C T : SSet.{u}) where
  component : ∀ {n : SimplexCategory}, (stdSimplex.obj n ⟶ A) → (T ⟶ (gamma.obj C).obj (op n))
  natural : ∀ {m n : SimplexCategory} (a : m ⟶ n) (x : stdSimplex.obj n ⟶ A),
    component (stdSimplex.map a ≫ x) = component x ≫ (gamma.obj C).map a.op

variable (p : Cone A C T)
def pull (i : B ⟶ A) : Cone B C T where
  component x := p.component (x ≫ i)
  natural a x := by rw [Category.assoc,p.natural]

def reparam {U : SSet.{u}} (k : U ⟶ T) : Cone A C U where
  component x := k ≫ p.component x
  natural a x := by rw [p.natural,Category.assoc]

/-- The simplicial set of compatible families over the simplex diagram of A. -/
def sections (A C : SSet.{u}) : SSet.{u} where
  obj n := Cone A C (stdSimplex.obj n.unop)
  map a := ↾fun q => reparam q (stdSimplex.map a.unop)
  map_id := by
    intro n
    ext q : 3
    apply Cone.ext
    funext m x
    change stdSimplex.map (𝟙 _) ≫ q.component x = q.component x
    rw [CategoryTheory.Functor.map_id,Category.id_comp]
  map_comp := by
    intro n m l a b
    ext q : 3
    apply Cone.ext
    funext k x
    change stdSimplex.map (b.unop ≫ a.unop) ≫ q.component x =
      stdSimplex.map b.unop ≫ stdSimplex.map a.unop ≫ q.component x
    rw [Functor.map_comp,Category.assoc]

def restrictionMap (C : SSet.{u}) (i : B ⟶ A) : sections A C ⟶ sections B C where
  app _ := ↾fun q => pull q i
  naturality := by intros; rfl

end Weighted
namespace Strict
attribute [local instance] uliftCategory
variable {n k : SimplexCategory}

def fromDiagram (F : Index n ⥤ SSet.{u}) (h : ∀ i, (F.obj i).KanComplex) :
    CoherentSimplex KanComplex false n where
  ob i := ⟨F.obj i,h i⟩
  act i j _ _ w := snd _ _ ≫ F.map (homOfLE ((w.2 0).2.2 (w.2 0).1).2)
  inv _ _ _ _ _ e := by contradiction
  natural _ _ _ _ _ _ _ _ := rfl
  unit i m s w _ x := by
    change (F.map (𝟙 i)).app _ x = x
    rw [F.map_id]
    rfl
  comp i j k m s t r w v d _ x := by
    let a := homOfLE ((w.2 0).2.2 (w.2 0).1).2
    let b := homOfLE ((v.2 0).2.2 (v.2 0).1).2
    change (F.map (a ≫ b)).app _ x = _
    rw [F.map_comp]
    rfl

lemma fromDiagram_nat (F : Index n ⥤ SSet.{u}) (h : ∀ i, (F.obj i).KanComplex) (a : k ⟶ n) :
    CoherentSimplex.restrict a (fromDiagram F h) =
      fromDiagram (n := k) (a.toOrderHom.toFunctor ⋙ F) (fun _ => h _) := rfl

def indices (x : simplexIndex.{u}.op.obj (op n)) : Index n ⥤ SimplexCategoryᵒᵖ where
  obj i := op ((opObjEquiv x).obj i.rev).down
  map {i j} f := ((CategoryTheory.ULift.downFunctor).map
    ((opObjEquiv x).map (homOfLE (Fin.rev_le_rev.mpr (leOfHom f))))).op
  map_id i := by
    change ((CategoryTheory.ULift.downFunctor).map ((opObjEquiv x).map (𝟙 i.rev))).op = _
    erw [CategoryTheory.Functor.map_id]
    rfl
  map_comp {i j k} f g := by
    let a := homOfLE (Fin.rev_le_rev.mpr (leOfHom f))
    let b := homOfLE (Fin.rev_le_rev.mpr (leOfHom g))
    change ((CategoryTheory.ULift.downFunctor).map ((opObjEquiv x).map (b ≫ a))).op = _
    erw [(opObjEquiv x).map_comp b a]
    rfl

lemma indices_nat (x : simplexIndex.{u}.op.obj (op n)) (a : k ⟶ n) :
    indices (simplexIndex.op.map a.op x) = a.toOrderHom.toFunctor ⋙ indices x := by
  refine CategoryTheory.Functor.ext (fun i => congrArg (fun j : Index n => op ((opObjEquiv x).obj j.rev).down) (congrArg a.toOrderHom (Fin.rev_rev i))) ?_
  intro i j f
  let F := (opObjEquiv x) ⋙ CategoryTheory.ULift.downFunctor
  have aux (r s t u : Index n) (hr : r = t) (hs : s = u) (f : s ⟶ r) (g : u ⟶ t) :
      (F.map f).op = eqToHom (congrArg (fun z => op (F.obj z)) hr) ≫ (F.map g).op ≫
        eqToHom (congrArg (fun z => op (F.obj z)) hs.symm) := by
    subst t u
    rw [Subsingleton.elim f g]
    simp
  exact aux _ _ _ _ (congrArg Fin.rev (congrArg a.toOrderHom (Fin.rev_rev i)))
    (congrArg Fin.rev (congrArg a.toOrderHom (Fin.rev_rev j))) _ _

def realize (F : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (h : ∀ i, (F.obj i).KanComplex) :
    simplexIndex.{u}.op ⟶ Spaces.{u} where
  app m := ↾fun x => fromDiagram (n := m.unop) (indices x ⋙ F) (fun _ => h _)
  naturality := by
    intro m l a
    ext x
    change fromDiagram (n := l.unop) (indices (simplexIndex.op.map a.unop.op x) ⋙ F)
      (fun _ => h _) = CoherentSimplex.restrict a.unop (fromDiagram (indices x ⋙ F) _)
    rw [fromDiagram_nat]
    generalize_proofs
    congr 1
    rw [indices_nat]
    rfl

def disc (X : Type u) : SSet.{u} := (CategoryTheory.Functor.const _).obj X

def weight (A : SSet.{u}) : SimplexCategoryᵒᵖ ⥤ SSet.{u} :=
  A ⋙ CategoryTheory.Functor.const _

def weightMap {A B : SSet.{u}} (i : A ⟶ B) : weight A ⟶ weight B :=
  Functor.whiskerRight i (CategoryTheory.Functor.const _)

def cylinder (F : Fin 2 ⥤ SimplexCategoryᵒᵖ ⥤ SSet.{u})
    (h : ∀ i j, ((F.obj i).obj j).KanComplex) :
    simplexIndex.{u}.op ⊗ Δ[1] ⟶ Spaces.{u} where
  app m := ↾fun x => fromDiagram (n := m.unop)
    (((stdSimplex.objEquiv x.2).toOrderHom.toFunctor).prod' (indices x.1) ⋙
      Functor.uncurry.obj F) (fun _ => h _ _)
  naturality := by
    intro m l a
    ext x
    change fromDiagram (n := l.unop)
      (((stdSimplex.objEquiv (Δ[1].map a x.2)).toOrderHom.toFunctor).prod'
        (indices (simplexIndex.op.map a.unop.op x.1)) ⋙ Functor.uncurry.obj F) (fun _ => h _ _) =
      CoherentSimplex.restrict a.unop (fromDiagram (n := m.unop)
        (((stdSimplex.objEquiv x.2).toOrderHom.toFunctor).prod' (indices x.1) ⋙
          Functor.uncurry.obj F) (fun _ => h _ _))
    rw [fromDiagram_nat]
    congr 1
    rw [indices_nat]
    rfl


def IsShape {A B : SSet.{u}} (i : A ⟶ B) (e : Relations.Arrow simplicialSpaces.{u}) : Prop :=
  ∃ h : ∀ t j, (((ComposableArrows.mk₁ (weightMap i)).obj t).obj j).KanComplex,
    e = SSet.yonedaEquiv (curry (cylinder (ComposableArrows.mk₁ (weightMap i)) h))

end Strict
open Strict

def IsTests (s : Option ℕ → Relations.Arrow simplicialSpaces.{u}) : Prop :=
  IsShape endpointInclusion (s none) ∧ ∀ n, IsShape (Spine.chain n).ι (s (some n))

def IsGamma (C : SSet.{u}) (y : Vertex simplicialSpaces.{u}) : Prop :=
  ∃ h : ∀ i, ((gamma.obj C).obj i).KanComplex, y = Named (realize (gamma.obj C) h)

namespace Reedy
abbrev row (C : SSet.{u}) (m : SimplexCategory) : SSet.{u} :=
  gamma.obj C ⋙ (evaluation _ _).obj (op m)

variable {m n : SimplexCategory}

def restrict (C : SSet.{u}) (a : m ⟶ n) : row C n ⟶ row C m where
  app k := ((gamma.obj C).obj k).map a.op
  naturality := by
    intro k l f
    exact ((gamma.obj C).map f).naturality a.op |>.symm

def repeatRow (C : SSet.{u}) (n : SimplexCategory) : row C ⦋0⦌ ⟶ row C n :=
  restrict C (n.const ⦋0⦌ 0)

def zeroIso (C : SSet.{u}) : row C ⦋0⦌ ≅ C := recover C

def insert (C : SSet.{u}) (n : SimplexCategory) : C ⟶ row C n :=
  (zeroIso C).inv ≫ repeatRow C n

def expand (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) : weight (zeroRow.obj X) ⟶ X where
  app k :=
    { app m := (X.obj k).map (m.unop.const ⦋0⦌ 0).op
      naturality := by
        intro m l f
        ext x
        change (X.obj k) _⦋0⦌ at x
        change (X.obj k).map (l.unop.const ⦋0⦌ 0).op x =
          (X.obj k).map f ((X.obj k).map (m.unop.const ⦋0⦌ 0).op x)
        rw [← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp]
        exact congrArg (fun a : op ⦋0⦌ ⟶ l => (X.obj k).map a x) (Subsingleton.elim _ _) }
  naturality := by
    intro k l a
    ext m x
    exact NatTrans.naturality_apply (X.map a) (m.unop.const ⦋0⦌ 0).op x |>.symm

def unit (C : SSet.{u}) : weight C ⟶ gamma.obj C :=
  weightMap (recover C).inv ≫ expand (gamma.obj C)


end Reedy
end GeoVolumeTwo.MotCategoriesComparison

namespace GeoVolumeTwo.Mot.SegalDiagrams.Expected
open GeoVolumeTwo.MotCategoriesComparison HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

def tests : Prop := ∃! s, IsTests.{u} s

def realization : Prop := ∀ (C : SSet.{u}) [C.Quasicategory], ∃! y, IsGamma C y

def restrictions : Prop := ∀ (C : SSet.{u}) [C.Quasicategory],
  Kan.Trivial (Weighted.restrictionMap C endpointInclusion) ∧
  ∀ n, Kan.Trivial (Weighted.restrictionMap C (Spine.chain n).ι)

def matching : Prop := ∀ (C : SSet.{u}) [C.Quasicategory] (n : ℕ),
  Fibration (Weighted.restrictionMap C ∂Δ[n].ι)

def insertion : Prop := ∀ (C : SSet.{u}) [C.Quasicategory] (n : SimplexCategory),
  CategoricalEquivalence (Functor.whiskerRight (Reedy.unit C) ((evaluation _ _).obj (op n)))

end GeoVolumeTwo.Mot.SegalDiagrams.Expected
