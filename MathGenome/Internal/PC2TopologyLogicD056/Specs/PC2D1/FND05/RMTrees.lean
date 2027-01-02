import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMRecords

/-! FND05 D03. All number and set quantifiers below are object quantifiers.
Nat arguments name variables, with independent names in the two sorts. -/
namespace PC2D1.FND05.RMTrees
open PC2D1.FND04 TwoSort RM RMRecords
open Arithmetic (zero succ)

def recordCode (l b d : Tm) : Tm := pair l (pair b d)

/-- Least representative of a length and list of residues (D03-01).
Both competing components are bounded by the current code, by pairing. -/
def canonical (l b d : Tm) : Formula :=
  let i := fresh (l.varFinset ∪ b.varFinset ∪ d.varFinset)
  let j := i + 1
  let n := recordCode l b d
  boundedAll false i n (boundedAll false j n
    (.imp (agrees l b d (v i) (v j)) (le n (recordCode l (v i) (v j)))))

def node (T : Nat) (l b d : Tm) : Formula :=
  .conj (canonical l b d) (.mem (recordCode l b d) T)

/-- Every member is a genuine canonical record, and every prefix
(including length zero) occurs in its own canonical representation. -/
def tree (T : Nat) : Formula :=
  let prefixes := boundedAll false 4 (v 1)
    (.ex 5 (.ex 6 (.conj (node T (v 4) (v 5) (v 6))
      (agrees (v 4) (v 2) (v 3) (v 5) (v 6)))))
  .all 0 (.imp (.mem (v 0) T) (.ex 1 (.ex 2 (.ex 3
    (.conj (.equal (v 0) (recordCode (v 1) (v 2) (v 3)))
      (.conj (canonical (v 1) (v 2) (v 3)) prefixes))))))

def infiniteTree (T : Nat) : Formula :=
  .conj (tree T) (.all 0 (.ex 1 (.ex 2 (node T (v 0) (v 1) (v 2)))))

def totalGraph (G : Nat) : Formula := functionOn G 0 (.equal zero zero)

/-- Path test relative to T. The tree condition is imposed on T separately. -/
def path (T G : Nat) : Formula :=
  let matchesGraph := boundedAll true 3 (v 0) (boundedAll false 4 (v 1)
    (.imp (read (v 1) (v 2) (v 3) (v 4)) (graphAt G (v 3) (v 4))))
  .conj (totalGraph G) (.all 0 (.ex 1 (.ex 2
    (.conj (node T (v 0) (v 1) (v 2)) matchesGraph))))

def childLabel (T : Nat) (l b d x : Tm) : Formula :=
  let i := fresh (l.varFinset ∪ b.varFinset ∪ d.varFinset ∪ x.varFinset)
  let j := i + 1
  .ex i (.ex j (.conj (node T (succ l) (v i) (v j))
    (.conj (agrees l b d (v i) (v j)) (read (v i) (v j) l x))))

/-- The body uses number names 0,1,2 for length, dividend and step. -/
def allNodes (T : Nat) (body : Formula) : Formula :=
  .all 0 (.all 1 (.all 2 (.imp (node T (v 0) (v 1) (v 2)) body)))

def binaryTree (T : Nat) : Formula :=
  .conj (tree T) (allNodes T (boundedAll true 3 (v 0)
    (.disj (read (v 1) (v 2) (v 3) zero) (read (v 1) (v 2) (v 3) one))))

def finitelyBranching (T : Nat) : Formula :=
  .conj (tree T) (allNodes T (.ex 3 (.all 4
    (.imp (childLabel T (v 0) (v 1) (v 2) (v 4)) (lt (v 4) (v 3))))))

/-- The two possible labels may coincide and need not occur. -/
def atMostTwo (T : Nat) : Formula :=
  .conj (tree T) (allNodes T (.ex 3 (.ex 4 (.all 5
    (.imp (childLabel T (v 0) (v 1) (v 2) (v 5))
      (.disj (.equal (v 5) (v 3)) (.equal (v 5) (v 4))))))))

def levelBounded (T B : Nat) : Formula :=
  .conj (tree T) (.conj (totalGraph B) (allNodes T
    (boundedAll true 3 (v 0) (boundedAll false 4 (v 1)
      (.imp (read (v 1) (v 2) (v 3) (v 4))
        (.ex 5 (.conj (graphAt B (v 3) (v 5)) (lt (v 4) (v 5)))))))))

def weakKonig : Sentence :=
  close (.imp (.conj (infiniteTree 0) (binaryTree 0)) (.exSet 1 (path 0 1)))

def WKL0 : Theory := RCA0 ∪ {weakKonig}

/-- A code consists of a field F and the graph R of a strict order.
Explicit pair equalities exclude noncodes even if zero is in F. -/
def linearOrder (F R : Nat) : Formula :=
  let rel := pairMem R
  let supported := Formula.all 0 (.imp (.mem (v 0) R)
    (.ex 1 (.ex 2 (.conj (.equal (v 0) (pair (v 1) (v 2)))
      (.conj (.mem (v 1) F) (.mem (v 2) F))))))
  let irrefl := Formula.all 0 (rel (v 0) (v 0)).neg
  let trans := Formula.all 0 (.all 1 (.all 2
    (.imp (.conj (rel (v 0) (v 1)) (rel (v 1) (v 2))) (rel (v 0) (v 2)))))
  let total := Formula.all 0 (.all 1 (.imp (.conj (.mem (v 0) F) (.mem (v 1) F))
    (.disj (.equal (v 0) (v 1)) (.disj (rel (v 0) (v 1)) (rel (v 1) (v 0))))))
  .conj supported (.conj irrefl (.conj trans total))

def descending (F R G : Nat) : Formula :=
  .conj (totalGraph G) (.all 0 (.all 1 (.imp (graphAt G (v 0) (v 1))
    (.conj (.mem (v 1) F) (.all 2 (.imp (graphAt G (succ (v 0)) (v 2))
      (pairMem R (v 2) (v 1))))))))

def wellOrder (F R : Nat) : Formula :=
  .conj (linearOrder F R) (Formula.exSet (max F R + 1) (descending F R (max F R + 1))).neg

def supportedOn (F H : Nat) : Formula :=
  .all 0 (.imp (.mem (v 0) H) (.ex 1 (.ex 2
    (.conj (.equal (v 0) (pair (v 1) (v 2))) (.mem (v 1) F)))))

/-- Z is exactly the earlier part of H, tested on *all* numbers.
In particular a noncode cannot enter Z via the default projections. -/
def history (R H Z a : Nat) : Formula :=
  let n := a + 1
  let b := a + 2
  let i := a + 3
  .all n (.iff (.mem (v n) Z) (.conj (.mem (v n) H)
    (.ex b (.ex i (.conj (.equal (v n) (pair (v b) (v i))) (pairMem R (v b) (v a)))))))

/-- The slots a,m,Z of θ are bound in place. The two order variables
and solution are fresh even if θ ignores the history slot. All other
parameters remain fixed across the recursion and are closed at the end. -/
def atrInstance (a m Z : Nat) (θ : Formula) : Sentence :=
  let F := fresh (insert Z θ.fs)
  let R := F + 1
  let H := F + 2
  let equations := Formula.all a (.imp (.mem (v a) F)
    (.exSet Z (.conj (history R H Z a)
      (.all m (.iff (column H (v a) (v m)) θ)))))
  close (.imp (wellOrder F R) (.exSet H (.conj (supportedOn F H) equations)))

def arithmeticTransfiniteRecursion : Theory :=
  {s | ∃ a m Z θ, a ≠ m ∧ Formula.IsArithmetic θ ∧ s = atrInstance a m Z θ}

def ATR0 : Theory := RCA0 ∪ arithmeticTransfiniteRecursion

namespace Expected
def recordCodeType := Tm → Tm → Tm → Tm
def canonicalType := Tm → Tm → Tm → Formula
def nodeType := Nat → Tm → Tm → Tm → Formula
def treeType := Nat → Formula
def infiniteTreeType := Nat → Formula
def totalGraphType := Nat → Formula
def pathType := Nat → Nat → Formula
def childLabelType := Nat → Tm → Tm → Tm → Tm → Formula
def allNodesType := Nat → Formula → Formula
def binaryTreeType := Nat → Formula
def finitelyBranchingType := Nat → Formula
def atMostTwoType := Nat → Formula
def levelBoundedType := Nat → Nat → Formula
def weakKonigType := Sentence
def WKL0Type := Theory
def linearOrderType := Nat → Nat → Formula
def descendingType := Nat → Nat → Nat → Formula
def wellOrderType := Nat → Nat → Formula
def supportedOnType := Nat → Nat → Formula
def historyType := Nat → Nat → Nat → Nat → Formula
def atrInstanceType := Nat → Nat → Nat → Formula → Sentence
def arithmeticTransfiniteRecursionType := Theory
def ATR0Type := Theory
end Expected
end PC2D1.FND05.RMTrees
