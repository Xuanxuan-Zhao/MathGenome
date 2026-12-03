import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Models
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

noncomputable section

open CategoryTheory CategoryTheory.Limits Topology
open scoped Simplicial unitInterval

universe u

namespace KTheoryFoundations.SingularPathPullbackSpec

open TopologyModelSpec (HomotopyFiber IsWeakEquivalence vertex fiberMap)

abbrev endingPaths {Z : TopCat.{u}} (b : Z) : TopCat.{u} :=
  TopCat.of {γ : C(I, Z) // γ 1 = b}

def endingPathsStart {Z : TopCat.{u}} (b : Z) : endingPaths b ⟶ Z :=
  TopCat.ofHom ⟨fun γ ↦ γ.val 0, (continuous_eval_const 0).comp continuous_subtype_val⟩

def endingPathsMap {Z Z' : TopCat.{u}} (z : Z ⟶ Z') (b : Z) :
    endingPaths b ⟶ endingPaths (z b) :=
  TopCat.ofHom ⟨fun γ ↦ ⟨z.hom.comp γ.val, congrArg z γ.property⟩,
    ((ContinuousMap.continuous_postcomp z.hom).comp continuous_subtype_val).subtype_mk _⟩

abbrev adjointMap {A : SSet.{u}} {Z : TopCat.{u}} (f : |A| ⟶ Z) :
    A ⟶ TopCat.toSSet.obj Z :=
  sSetTopAdj.homEquiv _ _ f

abbrev singularPathPullback {A : SSet.{u}} {Z : TopCat.{u}} (f : |A| ⟶ Z) (b : Z) :
    SSet.{u} :=
  pullback (adjointMap f) (TopCat.toSSet.map (endingPathsStart b))

abbrev pointProjection {A : SSet.{u}} {Z : TopCat.{u}} (f : |A| ⟶ Z) (b : Z) :
    singularPathPullback f b ⟶ A :=
  pullback.fst _ _

abbrev pathProjection {A : SSet.{u}} {Z : TopCat.{u}} (f : |A| ⟶ Z) (b : Z) :
    singularPathPullback f b ⟶ TopCat.toSSet.obj (endingPaths b) :=
  pullback.snd _ _

private theorem adjoint_counit {A : SSet.{u}} {Z : TopCat.{u}} (f : |A| ⟶ Z) :
    SSet.toTop.map (adjointMap f) ≫ sSetTopAdj.counit.app Z = f :=
  (sSetTopAdj.homEquiv_counit _ _ _).symm.trans ((sSetTopAdj.homEquiv _ _).symm_apply_apply f)

def realizedPath {A : SSet.{u}} {Z : TopCat.{u}} (f : |A| ⟶ Z) (b : Z) :
    |singularPathPullback f b| ⟶ endingPaths b :=
  SSet.toTop.map (pathProjection f b) ≫ sSetTopAdj.counit.app (endingPaths b)

theorem comparison_square {A : SSet.{u}} {Z : TopCat.{u}} (f : |A| ⟶ Z) (b : Z) :
    SSet.toTop.map (pointProjection f b) ≫ f = realizedPath f b ≫ endingPathsStart b := by
  have hn := sSetTopAdj.counit.naturality (endingPathsStart b)
  change SSet.toTop.map (TopCat.toSSet.map (endingPathsStart b)) ≫ sSetTopAdj.counit.app Z =
    sSetTopAdj.counit.app (endingPaths b) ≫ endingPathsStart b at hn
  rw [realizedPath, Category.assoc, ← hn,
    ← SSet.toTop.map_comp_assoc, ← pullback.condition, SSet.toTop.map_comp_assoc, adjoint_counit]

def comparison {A : SSet.{u}} {Z : TopCat.{u}} (f : |A| ⟶ Z) (b : Z) :
    C(|singularPathPullback f b|, HomotopyFiber f.hom b) :=
  ⟨fun x ↦ ⟨(SSet.toTop.map (pointProjection f b) x, (realizedPath f b x).val),
      (ConcreteCategory.congr_hom (comparison_square f b) x).symm,
      (realizedPath f b x).property⟩,
    ((SSet.toTop.map (pointProjection f b)).hom.continuous.prodMk
      (continuous_subtype_val.comp (realizedPath f b).hom.continuous)).subtype_mk _⟩

def map {A A' : SSet.{u}} {Z Z' : TopCat.{u}} {f : |A| ⟶ Z} {g : |A'| ⟶ Z'}
    (a : A ⟶ A') (z : Z ⟶ Z') (h : SSet.toTop.map a ≫ g = f ≫ z) (b : Z) :
    singularPathPullback f b ⟶ singularPathPullback g (z b) :=
  pullback.lift (pointProjection f b ≫ a)
    (pathProjection f b ≫ TopCat.toSSet.map (endingPathsMap z b)) (by
      have ha : a ≫ adjointMap g = adjointMap f ≫ TopCat.toSSet.map z :=
        sSetTopAdj.homEquiv_naturality_left_square a g f z h
      have hz : endingPathsMap z b ≫ endingPathsStart (z b) = endingPathsStart b ≫ z := by
        apply TopCat.hom_ext
        ext γ
        rfl
      calc
        (pointProjection f b ≫ a) ≫ adjointMap g =
            pathProjection f b ≫ TopCat.toSSet.map (endingPathsStart b ≫ z) := by
          rw [Category.assoc, ha, ← Category.assoc, pullback.condition,
            Category.assoc, TopCat.toSSet.map_comp]
        _ = (pathProjection f b ≫ TopCat.toSSet.map (endingPathsMap z b)) ≫
            TopCat.toSSet.map (endingPathsStart (z b)) := by
          rw [← hz, TopCat.toSSet.map_comp, Category.assoc])

def constPath {Z : TopCat.{u}} (b : Z) : endingPaths b :=
  ⟨ContinuousMap.const I b, rfl⟩

def vertexMap {A : SSet.{u}} {Z : TopCat.{u}} (f : |A| ⟶ Z) (b : Z)
    (v : A _⦋0⦌) (h : f (vertex v) = b) : Δ[0] ⟶ singularPathPullback f b :=
  pullback.lift (SSet.yonedaEquiv.symm v)
    (SSet.const (TopCat.toSSetObj₀Equiv.symm (constPath b))) (by
      rw [← sSetTopAdj.homEquiv_naturality_left, sSetTopAdj_homEquiv_stdSimplex_zero]
      have hv : (f : _ ⟶ _) (SSet.toTop.map (SSet.yonedaEquiv.symm v) default) = b := h
      rw [TopCat.comp_app, hv]
      rfl)

def comparisonNaturality : Prop :=
  ∀ {A A' : SSet.{u}} {Z Z' : TopCat.{u}} {f : |A| ⟶ Z} {g : |A'| ⟶ Z'}
    (a : A ⟶ A') (z : Z ⟶ Z') (h : SSet.toTop.map a ≫ g = f ≫ z) (b : Z),
    (comparison g (z b)).comp (SSet.toTop.map (map a z h b)).hom =
      (fiberMap (SSet.toTop.map a).hom z.hom (congrArg TopCat.Hom.hom h.symm) b).comp
        (comparison f b)

def comparisonVertex : Prop :=
  ∀ {A : SSet.{u}} {Z : TopCat.{u}} (f : |A| ⟶ Z) (b : Z)
    (v : A _⦋0⦌) (h : f (vertex v) = b),
    comparison f b (SSet.toTop.map (vertexMap f b v h) default) =
      ⟨(vertex v, ContinuousMap.const I b), h.symm, rfl⟩

def singularCounitWeakEquivalence : Prop :=
  ∀ Z : TopCat.{u}, IsWeakEquivalence (sSetTopAdj.counit.app Z).hom

def comparisonWeakEquivalence : Prop :=
  ∀ {A : SSet.{u}} {Z : TopCat.{u}} (f : |A| ⟶ Z) (b : Z),
    IsWeakEquivalence (comparison f b)

open Lean Elab Term in
local elab "singular_path_type_of% " t:term : term => do
  let e ← elabTerm t none
  Meta.inferType e

def endingPathsType := singular_path_type_of% (@endingPaths)
def endingPathsStartType := singular_path_type_of% (@endingPathsStart)
def endingPathsMapType := singular_path_type_of% (@endingPathsMap)
def singularPathPullbackType := singular_path_type_of% (@singularPathPullback)
def comparisonType := singular_path_type_of% (@comparison)
def mapType := singular_path_type_of% (@map)
def vertexMapType := singular_path_type_of% (@vertexMap)

end KTheoryFoundations.SingularPathPullbackSpec
