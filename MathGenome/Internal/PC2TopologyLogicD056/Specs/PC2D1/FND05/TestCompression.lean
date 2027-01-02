import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.PrefixMachine

namespace PC2D1.FND05.TestCompression
open BinaryTrees WordWeight PrefixMachine
open SequenceTrees (Cantor initial)

def Spec : Prop :=
  ∀ G : ℕ → Set Cantor, MartinLofTest G →
  ∃ (a r : RequestStream) (M : Machine),
    ComputableRequests a ∧
    (∀ k, 1 ≤ k → row a k = G (2*k)) ∧
    (∀ i k u, a i = some (k,u) → 1 ≤ k ∧ 2*k ≤ u.length) ∧
    (∀ i j k u v, a i = some (k,u) → a j = some (k,v) → i ≠ j →
      Disjoint (BinaryTrees.cylinder u) (BinaryTrees.cylinder v)) ∧
    (∀ i, r i = (a i).map (fun p => (p.2.length - p.1, p.2))) ∧
    ComputableRequests r ∧ KraftBound r ∧
    (∀ i n u, r i = some (n,u) → ∃ p : BitWord, p.length = n ∧ u ∈ M.val p) ∧
    ∀ x, Captures G x → ∀ k, 1 ≤ k →
      ∃ (n : ℕ) (p : BitWord), 2*k ≤ n ∧ p.length + k = n ∧ initial x n ∈ M.val p

end PC2D1.FND05.TestCompression
