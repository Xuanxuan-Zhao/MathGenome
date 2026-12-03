import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

open CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory HomotopicalAlgebra
open scoped Simplicial
open SSet.modelCategoryQuillen

universe u

namespace KTheoryFoundations.MinimalKanFactorizationSpec

/-- A relative homotopy of simplices over a fixed base simplex has equal endpoints
if it fixes the entire simplex boundary. -/
def fiberwiseMinimal {E B : SSet.{u}} (q : E ⟶ B) : Prop :=
  ∀ (n : ℕ) (H : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ E),
    H ≫ q = fst Δ[n] Δ[1] ≫ SSet.ι₀ ≫ H ≫ q →
    (∂Δ[n]).ι ▷ Δ[1] ≫ H =
      fst (∂Δ[n] : SSet.{u}) Δ[1] ≫ (∂Δ[n]).ι ≫ SSet.ι₀ ≫ H →
    SSet.ι₀ ≫ H = SSet.ι₁ ≫ H

def fiberwiseMinimalType := type_of% (@fiberwiseMinimal)

/-- Every Kan fibration factors through a fiberwise minimal Kan fibration by
a map with the right lifting property against all monomorphisms. -/
def minimalKanFactorization : Prop :=
  ∀ {E B : SSet.{u}} (p : E ⟶ B) [Fibration p],
    ∃ (M : SSet.{u}) (r : E ⟶ M) (q : M ⟶ B),
      r ≫ q = p ∧ Fibration q ∧ fiberwiseMinimal q ∧
        (MorphismProperty.monomorphisms SSet).rlp r

end KTheoryFoundations.MinimalKanFactorizationSpec
