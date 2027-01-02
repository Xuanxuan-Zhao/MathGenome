import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMTrees

namespace PC2D1.FND05.D03
open PC2D1.FND04 TwoSort RM RMRecords RMTrees

/-- Set 0 codes the family, set 1 its section at number 0. -/
def sectionEq : Formula :=
  .all 1 (.iff (.mem (v 1) 1) (column 0 (v 0) (v 1)))

def treeFamily : Formula :=
  .all 0 (.exSet 1 (.conj sectionEq (tree 1)))

def noBranch : Formula :=
  (Formula.exSet 1 (.exSet 2 (.conj sectionEq (path 1 2)))).neg

def wellFoundedIndices : Theory :=
  {close (.allSet 0 (.imp treeFamily
    (.exSet 3 (.all 0 (.iff (.mem (v 0) 3) noBranch)))))}

def Expected.comprehensionFromIndices : Prop :=
  equivalentOver RCA0 coanalyticComprehension wellFoundedIndices

end PC2D1.FND05.D03
