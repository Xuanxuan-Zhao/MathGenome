import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.BasedTests

open CategoryTheory Limits MonoidalCategory
open scoped Simplicial
namespace Specs.JointFoundations.FND08
universe u

def kanContractType : Prop :=
  ∀ (K : SSet.{u}) [IsKanComplex K],
    ((Nonempty (K _⦋0⦌) ∧ Subsingleton (VertexComponents K) ∧
      ∀ (v : K _⦋0⦌) (n : ℕ), Subsingleton (BasedClasses v (n+1))) →
      IsTrivialKanFibration (terminal.from K) ∧
      ∃ (v : K _⦋0⦌) (H : K ⊗ Δ[1] ⟶ K), SSet.ι₀ ≫ H = 𝟙 K ∧
        SSet.ι₁ ≫ H = SSet.const v) ∧
    ((∃ v : K _⦋0⦌, SimpliciallyHomotopic (𝟙 K) (SSet.const v)) →
      IsTrivialKanFibration (terminal.from K) ∧ Nonempty (K _⦋0⦌) ∧
      Subsingleton (VertexComponents K) ∧
      ∀ (v : K _⦋0⦌) (n : ℕ), Subsingleton (BasedClasses v (n+1)))

end Specs.JointFoundations.FND08
