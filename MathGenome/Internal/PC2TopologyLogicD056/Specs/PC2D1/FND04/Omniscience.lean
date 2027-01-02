import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.BinaryTheory

namespace PC2D1.FND04.Omniscience
open BinaryTheory

/- Sequence terms contain no number variables, so the numerical binders
   below are fresh for every argument, including even subsequences. -/
def Z (a : Tm .seq) : Form :=
  .all .num 0 (.equal (a.apply (.var 0)) (numeral 0))

def N (a : Tm .seq) : Form :=
  .ex .num 0 (.equal (a.apply (.var 0)) (numeral 1))

def U (a : Tm .seq) : Form :=
  let i : Tm .num := .var 0
  let j : Tm .num := .var 1
  .all .num 0 (.all .num 1 (.imp
    (.conj (.equal (a.apply i) (numeral 1)) (.equal (a.apply j) (numeral 1)))
    (.equal i j)))

def Z₀ (a : Tm .seq) : Form :=
  .all .num 0 (.equal (a.apply (mul (.var 0) (numeral 2))) (numeral 0))

def Z₁ (a : Tm .seq) : Form :=
  .all .num 0 (.equal (a.apply (add (mul (.var 0) (numeral 2)) (numeral 1))) (numeral 0))

def MP : Form :=
  .all .seq 0 (.imp (N (.var 0)).neg.neg (N (.var 0)))

def LPO : Form :=
  .all .seq 0 (.disj (Z (.var 0)) (N (.var 0)))

def WLPO : Form :=
  .all .seq 0 (.disj (Z (.var 0)) (Z (.var 0)).neg)

def LLPO : Form :=
  .all .seq 0 (.imp (U (.var 0)) (.disj (Z₀ (.var 0)) (Z₁ (.var 0))))

namespace Expected
def PredicateType := Tm .seq → Form
def SentenceType := Form
end Expected
end PC2D1.FND04.Omniscience
