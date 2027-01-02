import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.BinomialDigits

namespace PC2D1.FND05.Expected

def bitAndGraph : Prop :=
  ∀ {α : Type} [Finite α] {f g : (α → ℕ) → ℕ}, FiniteGraph f → FiniteGraph g →
    FiniteGraph (fun x => f x &&& g x)

def digitTests : Prop :=
  ∀ {α : Type} [Finite α] (i j : α),
    FiniteGraph (fun x => x i ^ x j) ∧
    FiniteGraph (fun x => (x i).choose (x j)) ∧
    FiniteDioph {x | BitIncluded (x i) (x j)} ∧
    FiniteGraph (fun x => x i &&& x j)

end PC2D1.FND05.Expected
