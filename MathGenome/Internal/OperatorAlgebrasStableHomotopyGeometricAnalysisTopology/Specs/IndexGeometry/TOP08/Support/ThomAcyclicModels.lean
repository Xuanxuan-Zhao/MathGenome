import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Ordinary
import Mathlib.Algebra.Homology.Embedding.RestrictionHomology
import Mathlib.CategoryTheory.Comma.Over.Basic

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped Simplicial
open IndexGeometry.TOP05.OrdinarySpec
universe u
namespace IndexGeometry.TOP08.ThomAcyclicModels.Spec

def translation (k : ℤ) : (ComplexShape.down ℤ).Embedding (ComplexShape.down ℤ) :=
  ComplexShape.Embedding.mk' _ _ (· + k) (fun _ _ h => add_right_cancel h)
    (by intros i j; change j + 1 = i ↔ j + k + 1 = i + k; omega)

instance (k : ℤ) : (translation k).IsRelIff := by
  constructor
  intro i j h
  change j+k+1 = i+k at h
  change j+1 = i
  omega

def up (k : ℤ) : Ch.{u} ⥤ Ch.{u} := (translation k).restrictionFunctor _
def upType := ℤ → (Ch.{u} ⥤ Ch.{u})

def upHomology (k i : ℤ) (C : Ch.{u}) :
    ((up k).obj C).homology i ≅ C.homology (i+k) :=
  C.restrictionHomologyIso (translation k) (i+1) i (i-1)
    (ComplexShape.prev_eq' _ rfl) (ComplexShape.next_eq' _ (sub_add_cancel i 1))
    (i' := i+k+1) (k' := i+k-1)
    (by change i+1+k = _; omega) rfl (by change i-1+k = _; omega)
    (ComplexShape.prev_eq' _ rfl) (ComplexShape.next_eq' _ (sub_add_cancel _ 1))

def upHomologyType := ∀ (k i : ℤ) (C : Ch.{u}),
    ((up k).obj C).homology i ≅ C.homology (i+k)

def natural : Prop := ∀ (k i : ℤ) {C E : Ch.{u}} (f : C ⟶ E),
    homologyMap ((up k).map f) i ≫ (upHomology k i E).hom =
      (upHomology k i C).hom ≫ homologyMap f (i+k)

abbrev S (X : TopCat.{u}) := Over.forget X ⋙ sing
abbrev Δ (n : ℕ) := SimplexCategory.toTop.{u}.obj ⦋n⦌
abbrev pt := TopCat.of (PUnit : Type u)
variable {X : TopCat.{u}}
def point (x : X) : Over X := Over.mk (TopCat.ofHom (ContinuousMap.const pt x))

def vertex (i : Fin 2) : pt.{u} ⟶ Δ 1 :=
  TopCat.ofHom (ContinuousMap.const pt (default : Δ 0)) ≫
    SimplexCategory.toTop.map (SimplexCategory.δ i)

def inclusion (σ : Δ 1 ⟶ X) (i : Fin 2) :
    point (σ (vertex i PUnit.unit)) ⟶ Over.mk σ :=
  Over.homMk (vertex i) (by rfl)

def Acyclic (D : Over X ⥤ Ch.{u}) : Prop :=
  ∀ (n : ℕ) (σ : Δ n ⟶ X) (j : ℤ), 0 < j → IsZero ((D.obj (Over.mk σ)).homology j)

abbrev Data (D : Over X ⥤ Ch.{u}) :=
  ∀ x : X, (sing.obj pt.{u}).homology 0 ⟶ (D.obj (point x)).homology 0

def Compatible {D : Over X ⥤ Ch.{u}} (a : Data D) : Prop :=
  ∀ σ : Δ 1 ⟶ X,
    a (σ (vertex 0 PUnit.unit)) ≫ homologyMap (D.map (inclusion σ 0)) 0 =
    a (σ (vertex 1 PUnit.unit)) ≫ homologyMap (D.map (inclusion σ 1)) 0

def existence : Prop := ∀ {X : TopCat.{u}} (D : Over X ⥤ Ch.{u}), Acyclic D →
  ∀ a : Data D, Compatible a →
    ∃ F : S X ⟶ D, ∀ x : X, homologyMap (F.app (point x)) 0 = a x

def uniqueness : Prop := ∀ {X : TopCat.{u}} (D : Over X ⥤ Ch.{u}), Acyclic D →
  ∀ F G : S X ⟶ D, (∀ x : X, homologyMap (F.app (point x)) 0 =
    homologyMap (G.app (point x)) 0) →
    ∀ (T : Over X) (i : ℤ), homologyMap (F.app T) i = homologyMap (G.app T) i

def baseChange : Prop := ∀ {X Y : TopCat.{u}} (b : X ⟶ Y) (D : Over Y ⥤ Ch.{u}),
  Acyclic D → Acyclic (Over.map b ⋙ D)
