import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.TwoSort

/-! FND05 D03. All indices of variables are names. Number data and set
data occur as object terms and set variables. We use the Q presentation,
including TwoSort.Delta0's designated comparisons and bounded binders. -/
namespace PC2D1.FND05.RM
open PC2D1.FND04 TwoSort
open Arithmetic (zero succ add mul)

def inductionInstance (x : Nat) (a : Formula) : Sentence :=
  close (.imp (.conj (a.inst x zero)
    (.all x (.imp a (a.inst x (succ (.var x)))))) (.all x a))

def sigmaInduction : Theory :=
  {s | ∃ x a, Sigma1 a ∧ s = inductionInstance x a}

/-- The fixed parameters remain free until the entire implication is closed. -/
def deltaInstance (x u : Nat) (p q : Formula) : Sentence :=
  close (.imp (.all x (.iff p q.neg))
    (.exSet u (.all x (.iff (.mem (.var x) u) p))))

def deltaComprehension : Theory :=
  {s | ∃ x u p q, Sigma1 p ∧ Sigma1 q ∧ u ∉ p.fs ∧ u ∉ q.fs ∧
    s = deltaInstance x u p q}

def RCA0 : Theory := Q ∪ {extensionality} ∪ sigmaInduction ∪ deltaComprehension

def comprehensionScheme (C : Formula → Prop) : Theory :=
  {s | ∃ x u a, C a ∧ u ∉ a.fs ∧ s = comprehension x u a}

def arithmeticComprehension : Theory := comprehensionScheme Formula.IsArithmetic

def ACA0 : Theory := RCA0 ∪ arithmeticComprehension

def Analytic (a : Formula) : Prop :=
  ∃ (us : List Nat) (b : Formula), b.IsArithmetic ∧ a = us.foldr Formula.exSet b

/-- Both usual representatives are admitted directly. An empty block
includes every arithmetic matrix. -/
def Coanalytic (a : Formula) : Prop :=
  (∃ (us : List Nat) (b : Formula), b.IsArithmetic ∧ a = us.foldr Formula.allSet b) ∨
  ∃ b, Analytic b ∧ a = b.neg

def coanalyticComprehension : Theory := comprehensionScheme Coanalytic

def Pi11CA0 : Theory := RCA0 ∪ coanalyticComprehension

def provesScheme (T A : Theory) : Prop := ∀ s ∈ A, Proves T s

def equivalentOver (base A B : Theory) : Prop :=
  provesScheme (base ∪ A) B ∧ provesScheme (base ∪ B) A

def pair (x y : Tm) : Tm :=
  let s := add x y
  succ (add (mul s s) x)

def inPairRange (n : Tm) : Formula :=
  let i := n.varFinset.sup id + 1
  let j := i + 1
  boundedEx false i n (boundedEx false j n (.equal n (pair (.var i) (.var j))))

/-- Joint graph of the two projections, with default (0,0). -/
def unpair (n x y : Tm) : Formula :=
  .disj (.equal n (pair x y))
    (.conj (inPairRange n).neg (.conj (.equal x zero) (.equal y zero)))

def pairMem (u : Nat) (x y : Tm) : Formula := .mem (pair x y) u

def column (u : Nat) (i n : Tm) : Formula := pairMem u i n

def graphAt (g : Nat) (x y : Tm) : Formula := pairMem g x y

/-- Only inputs in the indicated domain are tested. The output binders
have scope inside the consequent and cannot bind domain parameters. -/
def functionOn (g x : Nat) (domain : Formula) : Formula :=
  let y := x + 1
  let z := x + 2
  .all x (.imp domain (.ex y (.conj (graphAt g (.var x) (.var y))
    (.all z (.imp (graphAt g (.var x) (.var z)) (.equal (.var z) (.var y)))))))

def initialSegment (k i : Tm) : Formula := lt i k

namespace Expected
def inductionInstanceType := Nat → Formula → Sentence
def sigmaInductionType := Theory
def deltaInstanceType := Nat → Nat → Formula → Formula → Sentence
def deltaComprehensionType := Theory
def RCA0Type := Theory
def comprehensionSchemeType := (Formula → Prop) → Theory
def arithmeticComprehensionType := Theory
def ACA0Type := Theory
def AnalyticType := Formula → Prop
def CoanalyticType := Formula → Prop
def coanalyticComprehensionType := Theory
def Pi11CA0Type := Theory
def provesSchemeType := Theory → Theory → Prop
def equivalentOverType := Theory → Theory → Theory → Prop
def pairType := Tm → Tm → Tm
def inPairRangeType := Tm → Formula
def unpairType := Tm → Tm → Tm → Formula
def pairMemType := Nat → Tm → Tm → Formula
def columnType := Nat → Tm → Tm → Formula
def graphAtType := Nat → Tm → Tm → Formula
def functionOnType := Nat → Nat → Formula → Formula
def initialSegmentType := Tm → Tm → Formula
end Expected
end PC2D1.FND05.RM
