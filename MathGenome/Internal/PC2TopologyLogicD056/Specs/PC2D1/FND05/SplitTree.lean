import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C03_01
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.BinaryTrees

namespace PC2D1.FND05.SplitTree
open SequenceTrees BinaryTrees

structure Embedding where
  node : BitWord → BitWord
  effective : Computable node
  grows : ∀ s b, List.IsPrefix (node s) (node (s ++ [b])) ∧
    (node s).length < (node (s ++ [b])).length
  separates : ∀ s, ¬ List.IsPrefix (node (s ++ [false])) (node (s ++ [true])) ∧
    ¬ List.IsPrefix (node (s ++ [true])) (node (s ++ [false]))

def Path (T : Embedding) (P : Cantor) : Prop :=
  ∃ a : Cantor, ∀ n, P ∈ SequenceTrees.cylinder (T.node (initial a n))

def Subtree (S T : Embedding) : Prop :=
  Set.range S.node ⊆ Set.range T.node ∧ ∀ P, Path S P → Path T P

def Expected.thinning : Prop :=
  ∀ (T : Embedding) (e : ℕ), ∃ S : Embedding, Subtree S T ∧
    ∀ (P : Cantor) (f : ℕ → ℕ), Path S P → Oracle.computes e (asSet P) f →
      Computable f ∨ Oracle.turingLE (asSet P) (OracleBlocks.graph f)

end PC2D1.FND05.SplitTree
