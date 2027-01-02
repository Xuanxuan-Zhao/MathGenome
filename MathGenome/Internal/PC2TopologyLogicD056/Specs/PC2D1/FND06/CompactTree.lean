import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C03_01
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C02_10a

namespace PC2D1.FND06.CompactTree
open PC2D1.FND05.SequenceTrees TopologicalSpace
universe u

open scoped Classical in
noncomputable abbrev treeTopology : TopologicalSpace (FND05.SequenceTrees.Tree ℕ) :=
  .induced (fun T : FND05.SequenceTrees.Tree ℕ => fun s : List ℕ => decide (s ∈ T.val)) inferInstance

/-- The node read so far, current zero count, and whether the next bit is free.
A delimiter commits its digit immediately, even at the end of a cylinder. -/
abbrev State := List ℕ × ℕ × Bool

def step (q : State) (b : Bool) : State :=
  if q.2.2 then (q.1, 0, false)
  else if b then (q.1 ++ [q.2.1], 0, true)
  else (q.1, q.2.1 + 1, false)

def scan (x : Cantor) : ℕ → State
  | 0 => ([], 0, false)
  | n+1 => step (scan x n) (x n)

def codes (T : FND05.SequenceTrees.Tree ℕ) : Set Cantor :=
  {x | ∀ n, (scan x n).1 = [] ∨ (scan x n).1 ∈ T.val}

namespace Expected
def cylinder_test : Prop :=
  ∀ (T : FND05.SequenceTrees.Tree ℕ) (x : Cantor) (n : ℕ),
    (codes T ∩ PiNat.cylinder x n).Nonempty ↔
      (scan x n).1 = [] ∨ (scan x n).1 ∈ T.val

def reduction : Prop :=
  letI := treeTopology
  ∀ (X : Type u) [TopologicalSpace X] [PolishSpace X] [Uncountable X],
    ∃ (e : Cantor → X) (K : FND05.SequenceTrees.Tree ℕ → Compacts X),
      Topology.IsEmbedding e ∧ Continuous K ∧
      ∀ T, (K T : Set X) = e '' codes T ∧
        ((K T : Set X).Countable ↔ body T = ∅) ∧
        ((body T).Nonempty → ∃ f : Cantor → X, Topology.IsEmbedding f ∧
          Set.range f ⊆ (K T : Set X))
end Expected
end PC2D1.FND06.CompactTree
