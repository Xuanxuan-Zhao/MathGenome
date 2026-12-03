import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.DerivedBarSegalComparison
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
import Mathlib.CategoryTheory.Filtered.Basic

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial Topology

universe u

namespace KTheoryFoundations.CountableSegalDiagramsSpec

open TopologyModelSpec (realization IsWeakEquivalence)
open DerivedBarSegalComparisonSpec (simplicialPower)

variable {I : Type} [SmallCategory I]

/-- An actual simplicial subcomplex at every object, stable under the arrows of the diagram. -/
structure Subdiagram (F : I ⥤ SSet.{u}) where
  obj : ∀ i, (F.obj i).Subcomplex
  map_mem : ∀ {i j} (f : i ⟶ j) (m : SimplexCategoryᵒᵖ) {x : (F.obj i).obj m},
    x ∈ (obj i).obj m → (F.map f).app m x ∈ (obj j).obj m

namespace Subdiagram

variable {F : I ⥤ SSet.{u}}

instance : PartialOrder (Subdiagram F) :=
  PartialOrder.lift Subdiagram.obj (by
    intro A B h
    cases A
    cases B
    cases h
    rfl)

theorem le_iff {A B : Subdiagram F} : A ≤ B ↔ ∀ i, A.obj i ≤ B.obj i := Iff.rfl

/-- Restrict the ambient simplicial maps to the chosen subcomplexes. -/
def toFunctor (A : Subdiagram F) : I ⥤ SSet.{u} where
  obj i := (A.obj i : SSet)
  map {i j} f := SSet.Subcomplex.lift ((A.obj i).ι ≫ F.map f) (by
    rintro m _ ⟨x, rfl⟩
    exact A.map_mem f m x.property)
  map_id i := by
    apply (cancel_mono (A.obj i).ι).mp
    simp
  map_comp {i j k} f g := by
    apply (cancel_mono (A.obj k).ι).mp
    ext m : 1
    apply ConcreteCategory.ext_apply
    intro x
    change (F.map (f ≫ g)).app m x.val = (F.map g).app m ((F.map f).app m x.val)
    rw [Functor.map_comp]
    rfl

/-- The leg into the original functor consists of the actual subcomplex inclusions. -/
def inclusion (A : Subdiagram F) : A.toFunctor ⟶ F where
  app i := (A.obj i).ι
  naturality _ _ _ := rfl

/-- The transition for increasing subdiagrams is likewise given by inclusions. -/
def transition {A B : Subdiagram F} (h : A ≤ B) : A.toFunctor ⟶ B.toFunctor where
  app i := SSet.Subcomplex.homOfLE (le_iff.mp h i)
  naturality _ _ _ := rfl

/-- Regard a set of subdiagrams as a diagram ordered by inclusion. -/
def diagram (P : Set (Subdiagram F)) : P ⥤ (I ⥤ SSet.{u}) where
  obj A := A.val.toFunctor
  map h := transition (leOfHom h)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The union cocone with the original functor as vertex. -/
def cocone (P : Set (Subdiagram F)) : Cocone (diagram P) where
  pt := F
  ι.app A := A.val.inclusion
  ι.naturality _ _ _ := rfl

end Subdiagram

/-- The chart induced by the specified projection arrows, computed coordinatewise. -/
def productChart (F : I ⥤ SSet.{u}) {a b : I} {n : ℕ} (p : Fin n → (a ⟶ b)) :
    F.obj a ⟶ simplicialPower (F.obj b) n where
  app m := ↾fun x j ↦ (F.map (p j)).app m x
  naturality m k f := by
    apply ConcreteCategory.ext_apply
    intro x
    funext j
    exact ConcreteCategory.congr_hom ((F.map (p j)).naturality f) x

/-- A filtered union by degreewise countable subdiagrams that retain the
distinguished vertex and the weak equivalences of all the inherited charts. -/
def countableSegalDiagrams : Prop :=
  ∀ {I : Type} [SmallCategory I] [Countable I] [∀ i j : I, Countable (i ⟶ j)]
    (F : I ⥤ SSet.{u}) (a : ℕ → I) (b : I) (p : ∀ n, Fin n → (a n ⟶ b))
    (v : (F.obj (a 0)) _⦋0⦌),
    (∀ n, IsWeakEquivalence (realization.map (productChart F (p n))).hom) →
    ∃ (P : Set (Subdiagram F)), IsFiltered P ∧ Nonempty (IsColimit (Subdiagram.cocone P)) ∧
      ∀ A : P,
        (∀ (i : I) (m : SimplexCategoryᵒᵖ), Countable ((A.val.toFunctor.obj i).obj m)) ∧
        (∀ n, IsWeakEquivalence
          (realization.map (productChart A.val.toFunctor (p n))).hom) ∧
        v ∈ (A.val.obj (a 0)).obj _

end KTheoryFoundations.CountableSegalDiagramsSpec
