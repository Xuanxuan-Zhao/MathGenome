import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.PrefixMachine
import Mathlib.Computability.Primrec.List

namespace PC2D1.FND05.Kraft
open BinaryTrees WordWeight PrefixMachine
noncomputable section

/-- Number of occurrences of cylinders containing x. -/
def hits (x : SequenceTrees.Cantor) (w : BitWord) : ℕ := by
  classical
  exact if x ∈ cylinder w then 1 else 0

/-- At every finite stage the free cylinders and the assignments made so far
partition Cantor space, counting occurrences. The value of p at silence is ignored. -/
def Invariant (r : RequestStream) (p : ℕ → BitWord) (free : ℕ → List BitWord) : Prop :=
  ∀ N, ((free N).map List.length).Nodup ∧
    ∀ x, ((free N).map (hits x)).sum +
      (∑ i ∈ Finset.range N, if (r i).isSome then hits x (p i) else 0) = 1

def Spec : Prop :=
  ∀ r : RequestStream, ComputableRequests r → KraftBound r →
  ∃ (p : ℕ → BitWord) (free : ℕ → List BitWord) (M : Machine),
    Computable p ∧ Computable free ∧ Invariant r p free ∧
    (∀ i n u, r i = some (n,u) → (p i).length = n ∧ u ∈ M.val (p i)) ∧
    (∀ i j, (r i).isSome → (r j).isSome → List.IsPrefix (p i) (p j) → i = j) ∧
    (∀ w u, u ∈ M.val w ↔ ∃ i n, r i = some (n,u) ∧ p i = w)

end
end PC2D1.FND05.Kraft
