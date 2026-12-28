import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Simplicial
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj

open CategoryTheory MonoidalCategory MonoidalClosed
open scoped Simplicial
namespace Specs.JointFoundations.FND08
universe u

def exponentialComparisonType : Prop :=
  ∀ (A Y : SSet.{u}), Nonempty ((ihom A).obj Y ≅ SimplicialExponential A Y)

/-- The projection from E^B to the pullback for any choice of pullback. -/
def prescribedInnerType : Prop :=
  ∀ {A B E S : SSet.{u}} (i : A ⟶ B) [Mono i] (p : E ⟶ S), IsInnerFibration p →
    ∀ q : MonoidalClosed.internalHom.PullbackObjObj i p, IsInnerFibration q.π

def prescribedBoundaryType : Prop :=
  ∀ {A B E S : SSet.{u}} (i : A ⟶ B) [Mono i] (p : E ⟶ S), IsTrivialKanFibration p →
    ∀ q : MonoidalClosed.internalHom.PullbackObjObj i p, IsTrivialKanFibration q.π

def prescribedPushoutType : Prop :=
  ∀ {A B E S : SSet.{u}} (i : A ⟶ B) [Mono i] (p : E ⟶ S), IsInnerFibration p →
    ∀ (n : ℕ) (k : Fin (n+1)), 0 < k → k < Fin.last n →
    ∀ r : (curriedTensor SSet).PushoutObjObj i (HornInclusion n k), LiftsAgainst r.ι p

def prescribedEndsType : Prop :=
  ∀ (P : SSet.{u}),
    let i := P ◁ BoundaryInclusion 1
    (∃ a b : P ⟶ P ⊗ (∂Δ[1] : SSet), a ≫ i = SSet.ι₀ ∧ b ≫ i = SSet.ι₁ ∧
      ∀ {Z : SSet.{u}} (f g : P ⊗ (∂Δ[1] : SSet) ⟶ Z),
        a ≫ f = a ≫ g → b ≫ f = b ≫ g → f = g) ∧
    ∀ {E S : SSet.{u}} (p : E ⟶ S) (q : MonoidalClosed.internalHom.PullbackObjObj i p),
      (IsInnerFibration p → IsInnerFibration q.π) ∧
      (IsTrivialKanFibration p → IsTrivialKanFibration q.π)

end Specs.JointFoundations.FND08
