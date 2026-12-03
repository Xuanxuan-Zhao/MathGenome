import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.PathPullback
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Batteries.Tactic.OpenPrivate

/-! The realized chart and the coordinatewise finite power comparison for bar rows. -/

noncomputable section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory
open scoped Topology

universe u

namespace KTheoryFoundations.DerivedBarSegalComparisonSpec

open TopologyModelSpec (kification compactlyGeneratedProduct IsWeakEquivalence)
open private kify compactTest from MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.PathPullback

def kificationFunctor : TopCat.{u} ⥤ TopCat.{u} where
  obj := kification
  map {A B} f := @TopCat.ofHom _ _ (kification A).str (kification B).str
    ⟨f, kify A B f f.hom.continuous⟩
  map_id _ := by ext x; rfl
  map_comp _ _ := by ext x; rfl

abbrev kRealization : SSet.{u} ⥤ TopCat.{u} := SSet.toTop ⋙ kificationFunctor

private def pair {T A B : TopCat.{u}} (f : kification T ⟶ A) (g : kification T ⟶ B) :
    kification T ⟶ compactlyGeneratedProduct A B :=
  @TopCat.ofHom _ _ (kification T).str (compactlyGeneratedProduct A B).str
    ⟨fun x ↦ (f x, g x), by
      apply @continuous_from_compactlyGenerated.{u} T _ T.str
        (compactlyGeneratedProduct A B).str
      intro S h
      let h' : C(S, kification T) := ⟨h, compactTest T S h⟩
      exact compactTest (TopCat.of (A × B)) S
        ⟨_, (f.hom.continuous.prodMk g.hom.continuous).comp h'.continuous⟩⟩

/-- The realized module chart over the spine, with the base coordinate first. -/
def moduleChart {P S R : SSet.{u}} (a : P ⟶ S) (r : P ⟶ R) :
    kRealization.obj P ⟶ compactlyGeneratedProduct (kRealization.obj S) (kRealization.obj R) :=
  pair (T := SSet.toTop.obj P) (kRealization.map a) (kRealization.map r)

/-- Use the two input vertices and the right augmentation for the spine coordinate. -/
def chart {P Q X S R L : SSet.{u}} (f : P ⟶ X) (g : Q ⟶ X) (s : X ⟶ S)
    (r : P ⟶ R) (l : Q ⟶ L) :
    PathPullbackSpec.space (kRealization.map f) (kRealization.map g) ⟶
      compactlyGeneratedProduct (kRealization.obj R)
        (compactlyGeneratedProduct (kRealization.obj S) (kRealization.obj L)) :=
  PathPullbackSpec.map (moduleChart (f ≫ s) r) (moduleChart (g ≫ s) l)
    (kRealization.map s)
    (f' := PathPullbackSpec.fst _ _) (g' := PathPullbackSpec.fst _ _)
    (by rw [← Functor.map_comp]; rfl) (by rw [← Functor.map_comp]; rfl) ≫
      PathPullbackSpec.projectedProduct _ _ _

def chartCoordinates : Prop :=
  ∀ {P Q X S R L : SSet.{u}} (f : P ⟶ X) (g : Q ⟶ X) (s : X ⟶ S)
    (r : P ⟶ R) (l : Q ⟶ L) (p : PathPullbackSpec.space (kRealization.map f) (kRealization.map g)),
    chart f g s r l p =
      (kRealization.map r p.val.1, kRealization.map (f ≫ s) p.val.1, kRealization.map l p.val.2.1)

def chartWeakEquivalence : Prop :=
  ∀ {P Q X S R L : SSet.{u}} (f : P ⟶ X) (g : Q ⟶ X) (s : X ⟶ S)
    (r : P ⟶ R) (l : Q ⟶ L),
    IsWeakEquivalence (SSet.toTop.map s).hom →
    IsWeakEquivalence (SSet.toTop.map (lift (f ≫ s) r)).hom →
    IsWeakEquivalence (SSet.toTop.map (lift (g ≫ s) l)).hom →
    IsWeakEquivalence (chart f g s r l).hom

/-- Finite powers are formed degreewise, with the simplicial operators acting pointwise. -/
def simplicialPower (M : SSet.{u}) (n : ℕ) : SSet.{u} where
  obj m := Fin n → M.obj m
  map f := ↾fun x i ↦ M.map f (x i)
  map_id m := by ext x i; simp
  map_comp f g := by ext x i; simp

def powerProjection (M : SSet.{u}) {n : ℕ} (i : Fin n) : simplicialPower M n ⟶ M where
  app _ := ↾fun x ↦ x i
  naturality _ _ _ := rfl

abbrev topologicalPower (A : TopCat.{u}) (n : ℕ) : TopCat.{u} :=
  kification (TopCat.of (Fin n → A))

def realizationPower : Prop :=
  ∀ (M : SSet.{u}) (n : ℕ),
    ∃ e : kRealization.obj (simplicialPower M n) ≅ topologicalPower (kRealization.obj M) n,
      ∀ z (i : Fin n), e.hom z i = kRealization.map (powerProjection M i) z

open Lean in
def kRealizationType := type_of% (@kRealization)
open Lean in
def chartType := type_of% (@chart)
open Lean in
def simplicialPowerType := type_of% (@simplicialPower)
open Lean in
def powerProjectionType := type_of% (@powerProjection)
open Lean in
def topologicalPowerType := type_of% (@topologicalPower)

end KTheoryFoundations.DerivedBarSegalComparisonSpec
