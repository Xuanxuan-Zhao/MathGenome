import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Simplicial
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.KanTest

open CategoryTheory MonoidalCategory
open scoped Simplicial
noncomputable section
namespace JointFoundations.FND08
universe u

abbrev ExponentialPrecomp := @Specs.JointFoundations.FND08.ExponentialPrecomp.{u}
abbrev KanTest := @Specs.JointFoundations.FND08.KanTest.{u}
abbrev FiniteSimplicialSet := @Specs.JointFoundations.FND08.FiniteSimplicialSet.{u}

/-- In degree n the restriction acts by c × id on the domain of a simplex. -/
theorem exponentialPrecomp_app {C D : SSet.{u}} (c : C ⟶ D) (L : SSet.{u})
    (n : ℕ) (f : D ⊗ Δ[n] ⟶ L) :
    (ExponentialPrecomp c L).app (Opposite.op ⦋n⦌) f = c ▷ Δ[n] ≫ f := rfl

theorem finiteSimplicialSet_iff (X : SSet.{u}) :
    FiniteSimplicialSet X ↔ Finite X.N :=
  ⟨fun h => h.finite, fun h => ⟨h⟩⟩

end JointFoundations.FND08
