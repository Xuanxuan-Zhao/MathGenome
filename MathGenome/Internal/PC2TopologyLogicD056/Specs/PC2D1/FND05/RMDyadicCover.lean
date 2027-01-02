import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMTrees
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMReals

namespace PC2D1.FND05.RMDyadicCover
open PC2D1.FND04 TwoSort RM RMRecords RMGraphs RMArithmetic RMReals RMTrees

/-- A fast name with no upper estimate below zero and no lower estimate above one. -/
def unitName (x : Nat) : Formula :=
  .conj (fast x) (.conj (sample x 10 (ltF (upper 10) Z)).neg
    (sample x 10 (ltF U (lower 10))).neg)

/-- At index (number slot 0) compare x strictly with the rational in graph g.
The flag is true at the right endpoint. -/
def side (right : Bool) (g x : Nat) : Formula :=
  .ex 3 (.conj (graphAt g (v 0) (v 3)) (unpack 3 30 (gap right x)))

def inside (l r x : Nat) : Formula := .conj (side false l x) (side true r x)

/-- Set slots 0,1 store the two sequences, with arbitrary rational representatives.
Empty intervals do not contribute. Number slot 5 stores the prefix length. -/
def covers (bounded : Bool) : Formula :=
  .allSet 2 (.imp (unitName 2) (if bounded then
    boundedEx true 0 (v 5) (inside 0 1 2) else .ex 0 (inside 0 1 2)))

def openCover : Sentence :=
  close (.imp (function false (graphAt 0 (v 0) (v 3)))
    (.imp (function false (graphAt 1 (v 0) (v 3)))
      (.imp (covers false) (.ex 5 (covers true)))))

namespace Expected
def forward : Prop := Proves WKL0 openCover
end Expected
end PC2D1.FND05.RMDyadicCover
