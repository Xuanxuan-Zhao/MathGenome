import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMVector

namespace PC2D1.FND05.RMReduction
open PC2D1.FND04 TwoSort RM RMRecords RMGraphs RMArithmetic RMVector
open Arithmetic (zero succ add)

/- External data slots start at 100. The low slots are local to the
RMVector macros. Use copies so no parameter is captured. -/
def bind (i x : Nat) (a : Formula) := witness i (sameCode i x) a
def vec (x : Nat) := bind 3 x (row 3)
def rat (x : Nat) := bind 3 x (domain true 3)
def nullQ (x : Nat) := bind 3 x (names true 3 Z)
def len (x n : Nat) := bind 3 x (bind 4 n (lengthIs 3 4))
def low (x h : Nat) := bind 3 x (bind 4 h (supportBelow 3 4))
def atQ (x h a : Nat) := bind 3 x (bind 4 h (bind 5 a (coordinate 3 4 5)))
def basis (h e : Nat) := bind 3 h (bind 5 e generator)
def calcRow (p : Bool) (x y z : Nat) :=
  bind 3 x (bind 4 y (bind 5 z (rowOperation p)))
def emptyRow (x : Nat) := Formula.equal (v x) zero

/-- y + a e_h = x + a (λ t). For a = x_h this eliminates coordinate h.
For unrestricted a it subtracts an arbitrary multiple of the relation. -/
def changeBy (x h l t a y : Nat) :=
  witness 70 (basis h 70)
    (witness 71 (calcRow true a 70 71)
    (witness 72 (calcRow true l t 72)
    (witness 73 (calcRow true a 72 73)
    (witness 74 (calcRow false y 71 74) (calcRow false x 73 74)))))
def replaceAt (x h l t y : Nat) :=
  witness 75 (atQ x h 75) (changeBy x h l t 75 y)

/- A list at r consists of length r and three parallel beta records
for the left indices, multipliers and rows respectively. -/
def cell (r i x : Nat) := read (v r) (v (r+1)) (v i) (v x)
def dataAt (r i h l t : Nat) :=
  Formula.conj (cell (r+1) i h) (.conj (cell (r+3) i l) (cell (r+5) i t))
def rule (r h l t : Nat) := boundedEx true 76 (v r) (dataAt r 76 h l t)
def freeAt (r h : Nat) := boundedAll true 76 (v r) (cell (r+1) 76 h).neg
def admissible (h l t : Nat) :=
  Formula.conj (rat l) (.conj (nullQ l).neg (low t h))
def rules (r : Nat) :=
  boundedAll true 77 (v r)
    (.ex 78 (.ex 79 (.ex 80 (.conj (dataAt r 77 78 79 80)
      (.conj (admissible 78 79 80) (boundedAll true 81 (v 77) (cell (r+1) 81 78).neg))))))
def reduced (r x : Nat) :=
  Formula.conj (vec x) (boundedAll true 77 (v r)
    (witness 78 (cell (r+1) 77 78) (witness 79 (atQ x 78 79) (nullQ 79))))

def step (r h x y : Nat) :=
  Formula.disj (.conj (freeAt r h) (sameCode x y))
    (.ex 82 (.ex 83 (.conj (rule r h 82 83) (replaceAt x h 82 83 y))))
def move (r x y : Nat) :=
  Formula.ex 81 (.ex 82 (.ex 83 (.conj (rule r 81 82 83)
    (witness 84 (rat 84) (changeBy x 81 82 83 84 y)))))
/-- At time i < n reduce at h with i+h+1=n, or, in span mode,
subtract any multiple of any listed difference. -/
def transition (descending : Bool) (r : Nat) :=
  witness 88 (read (v 86) (v 87) (v 89) (v 88))
    (witness 90 (read (v 86) (v 87) (succ (v 89)) (v 90))
      (if descending then
        witness 91 (.equal (succ (add (v 89) (v 91))) (v 85)) (step r 91 88 90)
       else move r 88 90))
def path (descending : Bool) (r x y : Nat) :=
  Formula.ex 85 (.conj (if descending then len x 85 else .equal zero zero)
    (.ex 86 (.ex 87 (.conj (read (v 86) (v 87) zero (v x))
      (.conj (boundedAll true 89 (v 85) (transition descending r))
        (read (v 86) (v 87) (v 85) (v y)))))))
def nf (r x y : Nat) := Formula.conj (vec x) (path true r x y)
/-- x-y is a finite sum of scalar multiples of the rule differences,
witnessed by the record of successive remainders. -/
def related (r x y : Nat) := path false r x y
def extendsBy (r s h l t : Nat) :=
  Formula.conj (rules s) (.all 92 (.all 93 (.all 94
    (.iff (rule s 92 93 94) (.disj (rule r 92 93 94)
      (.conj (sameCode 92 h) (.conj (sameCode 93 l) (sameCode 94 t))))))))
def mapFormula := bind 100 0 (bind 101 3 (nf 110 100 101))
def mapHyp := Formula.conj (rules 110) (vec 0)
def graphCode := Formula.ex 0 (.ex 3 (.conj (.equal (v 9) (pair (v 0) (v 3))) mapFormula))

local notation "D" => Derives RCA0
namespace Expected
def total : Prop :=
  D (.imp mapHyp (RMGraphs.total 3 mapFormula)) ∧
  D (.imp (rules 110) (.exSet 0 (.all 9 (.iff (.mem (v 9) 0) graphCode))))
def normal : Prop :=
  D (.imp (rules 110) (.imp (nf 110 100 101)
    (.conj (reduced 110 101) (.conj (.imp (reduced 110 100) (sameCode 100 101))
      (.imp (low 100 102) (low 101 102))))))
def linear : Prop :=
  D (.imp (rules 110) (.imp (nf 110 100 101) (.imp (nf 110 102 103)
    (.imp (calcRow false 100 102 104) (.imp (nf 110 104 105) (calcRow false 101 103 105)))))) ∧
  D (.imp (rules 110) (.imp (nf 110 100 101)
    (.imp (calcRow true 102 100 104) (.imp (nf 110 104 105) (calcRow true 102 101 105)))))
def kernel : Prop :=
  D (.imp (rules 110) (.imp (nf 110 100 101)
    (.conj (related 110 100 101) (.all 102 (.imp (emptyRow 102)
      (.iff (emptyRow 101) (related 110 100 102))))))) ∧
  D (.imp (rules 110) (.imp (rule 110 102 103 104)
    (.imp (basis 102 105) (.imp (calcRow true 103 104 106)
      (.imp (nf 110 105 107) (nf 110 106 107))))))
def extension : Prop :=
  D (.imp (rules 110) (.imp (freeAt 110 102) (.imp (admissible 102 103 104)
    (.imp (extendsBy 110 120 102 103 104) (.imp (nf 110 100 101)
      (.imp (nf 110 104 105) (.all 106
        (.iff (nf 120 100 106) (replaceAt 101 102 103 105 106)))))))))
def exceptional : Prop :=
  D (.imp (rules 110) (.imp (freeAt 110 102) (.imp (admissible 102 103 104)
    (.imp (admissible 102 108 104) (.imp (nf 110 100 101)
    (.imp (emptyRow 101).neg (.imp (nf 110 104 105) (.imp (emptyRow 105).neg
    (.imp (extendsBy 110 120 102 103 104) (.imp (extendsBy 110 130 102 108 104)
    (.imp (emptyRow 106) (.imp (nf 120 100 106) (.imp (nf 130 100 106)
      (sameCode 103 108))))))))))))))
end Expected
end PC2D1.FND05.RMReduction
