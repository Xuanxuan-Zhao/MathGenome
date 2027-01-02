import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.FiniteDioph

namespace PC2D1.FND05

def BitIncluded (u v : ℕ) : Prop :=
  ∀ i : ℕ, u.testBit i = true → v.testBit i = true

namespace Expected

def chooseDigit : Prop :=
  ∀ n k : ℕ, let b := 2 ^ (n + 1)
             n.choose k = (1 + b) ^ n / b ^ k % b

def chooseAbove : Prop :=
  ∀ n k : ℕ, n < k → n.choose k = 0

def chooseGraph : Prop :=
  ∀ {α : Type} [Finite α] {f g : (α → ℕ) → ℕ}, FiniteGraph f → FiniteGraph g →
    FiniteGraph (fun x => (f x).choose (g x))

def bitIncluded_iff : Prop :=
  ∀ u v : ℕ, BitIncluded u v ↔ v.choose u % 2 = 1

def bitIncludedDioph : Prop :=
  ∀ {α : Type} [Finite α] {f g : (α → ℕ) → ℕ}, FiniteGraph f → FiniteGraph g →
    FiniteDioph {x | BitIncluded (f x) (g x)}

end Expected
end PC2D1.FND05
