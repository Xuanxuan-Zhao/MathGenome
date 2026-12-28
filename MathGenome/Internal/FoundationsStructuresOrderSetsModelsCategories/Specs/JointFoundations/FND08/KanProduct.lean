import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Simplicial
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

open CategoryTheory MonoidalCategory MonoidalClosed
open scoped Simplicial
namespace Specs.JointFoundations.FND08
universe u

/-- Identify the closed structure with the prescribed simplicial exponential. -/
def kanExponentialComparison : Prop :=
  ∀ (A Y : SSet.{u}), Nonempty ((ihom A).obj Y ≅ SimplicialExponential A Y)

/-- The comparison to any pullback of restriction and postcomposition. -/
def kanRelativeExponential : Prop :=
  ∀ {A B E S : SSet.{u}} (i : A ⟶ B) [Mono i] (p : E ⟶ S),
    IsKanFibration p → ∀ (sq : internalHom.PullbackObjObj i p), IsKanFibration sq.π

def kanRestriction : Prop :=
  ∀ {A B : SSet.{u}} (i : A ⟶ B) [Mono i] (K : SSet.{u}) [IsKanComplex K],
    IsKanFibration ((pre i).app K)

/-- Push out the two products along their common part. -/
def kanProductHorn : Prop :=
  ∀ {A B E S : SSet.{u}} (i : A ⟶ B) [Mono i] (p : E ⟶ S),
    IsKanFibration p → ∀ (n : ℕ) (k : Fin (n + 2))
      (sq : (curriedTensor SSet).PushoutObjObj i (HornInclusion (n+1) k)),
      LiftsAgainst sq.ι p

/-- The two cofaces select the two ends of the interval. -/
def kanHomotopyExtension : Prop :=
  ∀ {A B E S : SSet.{u}} (i : A ⟶ B) [Mono i] (p : E ⟶ S),
    IsKanFibration p → ∀ (k : Fin 2)
      (sq : (curriedTensor SSet).PushoutObjObj i (SSet.stdSimplex.δ k)),
      LiftsAgainst sq.ι p

end Specs.JointFoundations.FND08
