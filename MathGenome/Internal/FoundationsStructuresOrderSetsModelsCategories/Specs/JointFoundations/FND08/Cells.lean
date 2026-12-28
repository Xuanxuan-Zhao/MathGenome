import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Simplicial
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.AlgebraicTopology.SimplicialSet.Finite

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
open SSet SSet.relativeCellComplexOfMono
namespace Specs.JointFoundations.FND08
universe u

def uniqueDecompositionType : Prop :=
  ∀ (X : SSet.{u}) (n : ℕ) (x : X _⦋n⦌),
    ∃! a : Σ m : ℕ, (⦋n⦌ ⟶ ⦋m⦌) × X.nonDegenerate m,
      Epi a.2.1 ∧ x = X.map a.2.1.op a.2.2

def boundaryStagesType : Prop :=
  ∀ {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i],
    skeletonOfMono i 0 = Subcomplex.range i ∧
    (⨆ n, skeletonOfMono i n) = ⊤ ∧
    ∀ n, IsPushout (t i n) (l i n) (r i n) (b i n)

-- At each dimension, a finite chain (possibly empty) of single pushouts.
def finiteBoundaryStagesType : Prop :=
  ∀ {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i] [Y.Finite],
    ∃ D : ℕ, skeletonOfMono i D = ⊤ ∧
      ∀ n : ℕ, n < D → Relation.ReflTransGen
        (fun A B : Y.Subcomplex =>
          ∃ (c : Cell i n) (_ : c.simplex ∉ A.obj _) (h : A ≤ B)
            (f : (∂Δ[n] : SSet) ⟶ A) (g : Δ[n] ⟶ B),
            g ≫ B.ι = c.map ∧ IsPushout f ∂Δ[n].ι (Subcomplex.homOfLE h) g)
        (skeletonOfMono i n) (skeletonOfMono i (n+1))

def liftsAllMonosType : Prop :=
  ∀ {X Y : SSet.{u}} (p : X ⟶ Y), IsTrivialKanFibration p →
    ∀ {A B : SSet.{u}} (i : A ⟶ B) [Mono i], HasLiftingProperty i p

def sectionHomotopyType : Prop :=
  ∀ {X Y : SSet.{u}} (p : X ⟶ Y), IsTrivialKanFibration p →
    ∃ s : Y ⟶ X, s ≫ p = 𝟙 Y ∧
      ∃ H : X ⊗ Δ[1] ⟶ X, SSet.ι₀ ≫ H = p ≫ s ∧ SSet.ι₁ ≫ H = 𝟙 X ∧
        H ≫ p = fst _ _ ≫ p

end Specs.JointFoundations.FND08
