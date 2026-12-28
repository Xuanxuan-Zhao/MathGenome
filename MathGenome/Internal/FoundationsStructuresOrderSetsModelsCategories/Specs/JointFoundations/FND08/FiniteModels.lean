import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.ModelAdjunction
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.KanPullbacks

open CategoryTheory SSet MonoidalClosed
open scoped Simplicial
noncomputable section
namespace Specs.JointFoundations.FND08.Models
universe u

def MappingEquivalence {X Y : SSet.{u}} (f : X ⟶ Y) : Prop :=
  KanComplex X ∧ KanComplex Y ∧ SimplicialHomotopyEquivalence f ∧ WeakHomotopyEquivalence f

def constantPoint (A : SSet.{u}) {K : SSet.{u}} (k : K _⦋0⦌) :
    Δ[0] ⟶ (ihom A).obj K := curry (SSet.const k)

def FiniteComparison {C : Diagram.{u}} (q : C ⟶ stdSimplex) : Prop :=
  ∀ (T K : SSet.{u}) [T.Finite] [KanComplex K],
    MappingEquivalence ((pre ((projection q).app T)).app K) ∧
    ∀ {A : SSet.{u}} [A.Finite] (i : A ⟶ T) [Mono i] (k : K _⦋0⦌)
      {P P' : SSet.{u}} (l : P ⟶ Δ[0]) (r : P ⟶ (ihom T).obj K)
      (l' : P' ⟶ Δ[0]) (r' : P' ⟶ (ihom ((L C).obj T)).obj K),
      IsPullback l r (constantPoint A k) ((pre i).app K) →
      IsPullback l' r' (constantPoint ((L C).obj A) k) ((pre ((L C).map i)).app K) →
      ∃ p : P ⟶ P', p ≫ l' = l ∧ p ≫ r' = r ≫ (pre ((projection q).app T)).app K ∧
        MappingEquivalence p

def finiteModels : Prop :=
  FiniteComparison PQ.proj.{u} ∧ FiniteComparison (Wide.pinch.{u} ≫ PQ.proj)

end Specs.JointFoundations.FND08.Models
