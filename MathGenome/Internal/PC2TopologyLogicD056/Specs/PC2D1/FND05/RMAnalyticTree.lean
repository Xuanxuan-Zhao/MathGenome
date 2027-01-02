import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMTrees

namespace PC2D1.FND05.RMAnalyticTree
open PC2D1.FND04 TwoSort RM RMRecords RMTrees

/-- One set codes the whole family. Its x-th column is exactly T.
All three auxiliary set names are fresh for the given predicate. -/
def representation (x : Nat) (a : Formula) : Formula :=
  let U := fresh a.fs
  let T := U + 1
  let G := U + 2
  let col := Formula.all (x+1) (.iff (.mem (v (x+1)) T)
    (column U (v x) (v (x+1))))
  .exSet U (.all x (.exSet T (.conj col (.conj (tree T)
    (.conj (node T Arithmetic.zero Arithmetic.zero Arithmetic.zero)
      (.iff a (.exSet G (path T G))))))))

def Expected.analyticTree : Prop :=
  ∀ (x : Nat) (a : Formula), Analytic a → Proves ACA0 (close (representation x a))

end PC2D1.FND05.RMAnalyticTree
