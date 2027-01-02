import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMReals
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMTrees

namespace PC2D1.FND05.RMCantorCover
open PC2D1.FND04 TwoSort RM RMRecords RMArithmetic RMReals RMTrees
open Arithmetic (zero succ add mul)

/-- The rational term uses slots above 16. -/
def below (x : Nat) (t : R) := sample x 10 (ltF (upper 10) t)
def above (x : Nat) (t : R) := sample x 10 (ltF t (lower 10))
def point (x : Nat) := Formula.conj (fast x) (.conj (below x Z).neg (above x U).neg)

/-- Two total graphs, indexed together. As for fast names, rational
codes are triangular triples with denominator equal to the last digit plus one. -/
def endpoints (l u : Nat) (body : Formula) :=
  Formula.ex 1 (.ex 2 (.conj (graphAt l (v 0) (v 1))
    (.conj (graphAt u (v 0) (v 2)) (unpack 1 20 (unpack 2 30 body)))))
def intervals (l u : Nat) :=
  Formula.conj (totalGraph l) (.conj (totalGraph u)
    (.all 0 (endpoints l u (ltF (raw true 20) (raw true 30)))))
def inside (l u x : Nat) := endpoints l u
  (.conj (above x (raw true 20)) (below x (raw true 30)))
def covers (l u x : Nat) :=
  Formula.allSet x (.imp (point x) (.ex 0 (inside l u x)))
/-- Every finite set of indices is bounded, so initial segments suffice. -/
def finiteCover (l u x : Nat) :=
  Formula.ex 8 (.allSet x (.imp (point x) (boundedEx true 0 (v 8) (inside l u x))))
def counterexample (T : Nat) :=
  Formula.imp (.conj (.conj (infiniteTree T) (binaryTree T)) (Formula.exSet 1 (path T 1)).neg)
    (.exSet 2 (.exSet 3 (.conj (intervals 2 3) (.conj (covers 2 3 4) (finiteCover 2 3 4).neg))))

/-- Cell [a/d,(a+1)/d], with a,d in slots 40,41. -/
def two := succ one
def three := succ two
def precision := mul (mul (mul two two) three) (v 41)
def cut (k i : Tm) : R := ⟨add (mul k (v 40)) i,zero,mul k (v 41)⟩
def mid := cut two one
def leftEdge := cut three one
def rightEdge := cut three two
def test (x : Nat) (b : Formula) :=
  sample x 10 (.conj (.equal (v 10) precision) b)
def chooseLeft (x : Nat) := test x (ltF (raw true 14) mid)
def chooseRight (x : Nat) := test x (ltF mid (raw true 14))

namespace Expected
def reversal : Prop := Derives RCA0 (counterexample 0)
def midpoint : Prop := ∀ x, Derives RCA0 (.imp (fast x) (.imp (lt zero (v 41))
  (.conj (test x (lt precision (v 12)))
    (.conj (.imp (above x leftEdge).neg (.conj (chooseLeft x) (chooseRight x).neg))
      (.imp (below x rightEdge).neg (.conj (chooseRight x) (chooseLeft x).neg))))))
end Expected
end PC2D1.FND05.RMCantorCover
