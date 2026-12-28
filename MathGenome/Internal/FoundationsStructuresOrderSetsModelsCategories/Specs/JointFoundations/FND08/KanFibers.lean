import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.KanComparison
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.KanExact
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.KanContract

open CategoryTheory Limits MonoidalCategory
open scoped Simplicial
namespace Specs.JointFoundations.FND08
universe u

/-- Surjectivity supplies a presentation of every vertex fiber as the
strict fiber used in the pointed exact sequence. -/
def kanFibersType : Prop :=
  ∀ {V W : SSet.{u}} (q : V ⟶ W), IsKanComplex V → IsKanComplex W →
    IsKanFibration q → WeakHomotopyEquivalence q →
    Function.Surjective (q.app (Opposite.op ⦋0⦌)) ∧
    ∀ v : V _⦋0⦌, let D := (KanSequence.fiber q v).toSSet
      IsKanComplex D ∧ IsTrivialKanFibration (terminal.from D) ∧
      ∃ (x : D _⦋0⦌) (H : D ⊗ Δ[1] ⟶ D), SSet.ι₀ ≫ H = 𝟙 D ∧
        SSet.ι₁ ≫ H = SSet.const x

end Specs.JointFoundations.FND08
