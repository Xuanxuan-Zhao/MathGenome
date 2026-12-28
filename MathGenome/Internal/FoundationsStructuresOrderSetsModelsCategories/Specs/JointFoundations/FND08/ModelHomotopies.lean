import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.FiniteModels
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteProd

open CategoryTheory Limits SSet MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial
noncomputable section
namespace Specs.JointFoundations.FND08.Models
universe u

/-- Marking by the empty inclusion allows even the empty target.
For a basepoint use A = Δ[0] and v = const k. -/
def PrismComparison (C : Diagram.{u}) : Prop :=
  ∀ (ad : L C ⊣ R C) {A T K : SSet.{u}} [A.Finite] [T.Finite] [KanComplex K]
    (i : A ⟶ T) [Mono i] (v : (L C).obj A ⟶ K)
    {E D : SSet.{u}}
    (l : E ⟶ Δ[0]) (r : E ⟶ (ihom ((L C).obj T)).obj K)
    (l' : D ⟶ Δ[0]) (r' : D ⟶ (ihom ((L C).obj (T ⊗ Δ[1]))).obj K),
    IsPullback l r (curry (fst _ Δ[0] ≫ v)) ((pre ((L C).map i)).app K) →
    IsPullback l' r' (curry (fst _ Δ[0] ≫ (L C).map (fst A Δ[1]) ≫ v))
      ((pre ((L C).map (i ▷ Δ[1]))).app K) →
    ∃ (p : E ⟶ D) (a b : D ⟶ E),
      p ≫ r' = r ≫ (pre ((L C).map (fst T Δ[1]))).app K ∧
      a ≫ r = r' ≫ (pre ((L C).map ι₀)).app K ∧
      b ≫ r = r' ≫ (pre ((L C).map ι₁)).app K ∧
      MappingEquivalence p ∧ IsKanFibration (lift a b) ∧
      ∃ e : { f : T ⟶ (R C).obj K // i ≫ f = ad.homEquiv _ _ v } ≃ E _⦋0⦌,
        (∀ f, r.app _ (e f) = yonedaEquiv
          (curry (fst _ Δ[0] ≫ (ad.homEquiv _ _).symm f.val))) ∧
        ∀ f g, π₀.mk (e f) = π₀.mk (e g) ↔
          ∃ H : T ⊗ Δ[1] ⟶ (R C).obj K, ι₀ ≫ H = f.val ∧ ι₁ ≫ H = g.val ∧
            i ▷ Δ[1] ≫ H = fst A Δ[1] ≫ ad.homEquiv _ _ v

def modelHomotopies : Prop :=
  PrismComparison PQ.Q.{u} ∧ PrismComparison Wide.W.{u}
end Specs.JointFoundations.FND08.Models
