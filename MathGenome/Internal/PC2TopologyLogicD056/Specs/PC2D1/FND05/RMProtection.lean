import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMReduction

namespace PC2D1.FND05.RMProtection
open PC2D1.FND04 TwoSort RM RMRecords RMGraphs RMArithmetic RMReduction
open RMVector (witness sameCode)
open Arithmetic (zero succ add)

/- Σ₁ predicates are ∃1 p and ∃1 q with input 0. Slot 1 may
bound a whole tuple of witnesses. Number parameters start at 300,
set parameters are arbitrary except for output 0. Set 1 lists rows. -/
def Matrix (p : Formula) := Delta0 p ∧ 0 ∉ p.fs ∧ ∀ i ∈ p.fv, i ≤ 1 ∨ 300 ≤ i
def listed (i x : Nat) := graphAt 1 (v i) (v x)
def enumeration := Formula.conj
  (.all 210 (witness 211 (listed 210 211) (.conj (vec 211)
    (.all 212 (.imp (listed 210 212) (sameCode 212 211))))))
  (.all 211 (.imp (vec 211) (.ex 210 (listed 210 211))))
def hyp (p q : Formula) := Formula.conj enumeration
  (.all 0 (.imp (.ex 1 p) (Formula.ex 1 q).neg))

def splitAt (i j k : Nat) (a : Formula) :=
  boundedEx false j (v i) (boundedEx false k (v i)
    (.conj (D03.tri (v j) (v k) (v i)) a))
/-- State is a triangular tuple of count and three beta records. -/
def unpackBook (x : Nat) (a : Formula) :=
  splitAt x 110 107 (splitAt 107 108 109 (splitAt 108 111 112
    (splitAt 109 105 106 (splitAt 105 113 114 (splitAt 106 115 116 a)))))
def copied (b : Nat) :=
  boundedAll true 121 (v 110) (boundedAll false 122 (v b)
    (.imp (cell b 121 122) (cell (b+20) 121 122)))
def appended (x : Nat) :=
  splitAt x 130 127 (splitAt 127 128 129 (splitAt 128 131 132
    (splitAt 129 125 126 (splitAt 125 133 134 (splitAt 126 135 136
      (.conj (.equal (v 130) (succ (v 110)))
        (.conj (copied 111) (.conj (copied 113) (.conj (copied 115)
          (dataAt 130 110 150 151 152))))))))))
def firstAppend :=
  Formula.conj (appended 181) (boundedAll true 137 (v 181) (appended 137).neg)

/-- The triple index is T(i,T(j,n)). Pairing with both lengths
makes the location injective without a running maximum. -/
def location (i j k h : Nat) :=
  witness 141 (len i 141) (witness 142 (len j 142)
    (.equal (v h) (succ (succ (pair (pair (v k) (v 141)) (v 142))))))
def assignment (k h : Nat) :=
  splitAt k 160 161 (splitAt 161 162 163
    (witness 164 (listed 160 164) (witness 165 (listed 162 165)
      (location 164 165 k h))))
def seen (p : Formula) :=
  boundedEx false 0 (v 163) (.conj (sameCode 0 163) (boundedEx true 1 (v 153) p))

abbrev Reduction := Nat → Nat → Formula
abbrev Replacement := Nat → Nat → Nat → Nat → Nat → Formula
/-- 153 = s+1, 150 is h, 152 the target, 154 its normal form.
155 is a zero-based candidate for λ. -/
def trial (F : Reduction) (G : Replacement) (ok : Bool) :=
  witness 157 (listed 156 157) (witness 158 (F 157 158)
    (witness 159 (G 158 150 151 154 159)
      (if ok then .disj (emptyRow 158) (emptyRow 159).neg
       else .conj (emptyRow 158).neg (emptyRow 159))))
def factorTest := names true 3 (natF (succ (v 155)))
def passes (F : Reduction) (G : Replacement) :=
  boundedAll true 156 (v 153) (trial F G true)
def fails (F : Reduction) (G : Replacement) :=
  witness 151 (bind 3 151 factorTest)
    (witness 156 (lt (v 156) (v 153)) (trial F G false))
def chooseRule (F : Reduction) (G : Replacement) :=
  witness 155 (le (v 155) (v 153))
    (witness 151 (bind 3 151 factorTest)
      (.conj (passes F G) (.conj (boundedAll true 166 (v 155) (bind 155 166 (fails F G)))
        firstAppend)))
def consider (F : Reduction) (G : Replacement) :=
  witness 154 (F 152 154) (.disj (.conj (emptyRow 154) (sameCode 180 181))
    (.conj (emptyRow 154).neg (chooseRule F G)))
def visit (p q : Formula) (F : Reduction) (G : Replacement) :=
  Formula.disj (.conj (freeAt 110 150).neg (sameCode 180 181))
    (.conj (freeAt 110 150)
      (.disj (.conj (.conj (seen p).neg (seen q).neg) (sameCode 180 181))
        (witness 152 (.disj (.conj (seen p) (sameCode 152 164))
          (.conj (seen q) (sameCode 152 165))) (consider F G))))
/-- At clock T(a,k) visit triple k at stage a+k. -/
def tick (p q : Formula) (F : Reduction) (G : Replacement) :=
  unpackBook 180 (splitAt 182 170 171
    (witness 153 (.equal (v 153) (succ (add (v 170) (v 171))))
    (splitAt 171 160 161 (splitAt 161 162 163
      (witness 164 (listed 160 164) (witness 165 (listed 162 165)
        (witness 150 (location 164 165 171 150) (visit p q F G))))))))
def history (p q : Formula) (F : Reduction) (G : Replacement) :=
  Formula.ex 183 (.ex 184 (.conj (read (v 183) (v 184) zero zero)
    (.conj (boundedAll true 182 (v 185)
      (witness 180 (read (v 183) (v 184) (v 182) (v 180))
        (witness 181 (read (v 183) (v 184) (succ (v 182)) (v 181)) (tick p q F G))))
      (read (v 183) (v 184) (v 185) (v 186)))))
def run (p q : Formula) := history p q (nf 110) replaceAt
def finish (t : Nat) := witness 187 (D03.tri zero (v t) (v 187))
  (.equal (v 185) (succ (v 187)))
def test (p q : Formula) (F : Reduction) (G : Replacement) (ok : Bool) :=
  witness 188 (listed 188 9) (witness 185 (finish 188)
    (witness 186 (history p q F G) (unpackBook 186
      (witness 189 (F 9 189) (if ok then emptyRow 189 else (emptyRow 189).neg)))))
def kernelTest (p q : Formula) := test p q (nf 110) replaceAt true
def vanishes := unpackBook 186 (witness 189 (nf 110 9 189) (emptyRow 189))
def ever (p q : Formula) := Formula.ex 185 (witness 186 (run p q) vanishes)
def subspace (a : Formula) :=
  let m := fun i => bind 9 i a
  Formula.conj (.all 190 (.imp (emptyRow 190) (m 190)))
    (.all 190 (.imp (m 190) (.conj (vec 190)
      (.all 191 (.all 192 (.conj
        (.imp (m 191) (.imp (calcRow false 190 191 192) (m 192)))
        (.imp (calcRow true 191 190 192) (m 192))))))))
local notation "D" => Derives RCA0
namespace Expected
/-- Compress an arbitrary finite existential prefix using slot 1
as the fresh common bound. Free parameters follow the convention above. -/
def blocks : Prop := ∀ (xs : List Nat) (a : Formula), Delta0 a → 1 ∉ xs →
  1 ∉ a.fv → 0 ∉ a.fs → (∀ i ∈ (xs.foldr Formula.ex a).fv, i = 0 ∨ 300 ≤ i) →
  Matrix (RMTables.limited 1 xs a) ∧
    D (.iff (xs.foldr Formula.ex a) (.ex 1 (RMTables.limited 1 xs a)))
def locationGraph : Prop := graph false enumeration (bind 190 0 (bind 191 3 (assignment 190 191)))
def locations : Prop :=
  D (.imp enumeration (.ex 191 (assignment 190 191))) ∧
  D (.imp enumeration (.imp (assignment 190 191) (.conj (lt one (v 191))
    (.conj (.imp (assignment 190 192) (sameCode 191 192))
      (.imp (assignment 193 191) (sameCode 190 193)))))) ∧
  D (.imp (location 164 165 171 150) (.imp (.conj (vec 164) (vec 165))
    (.conj (low 164 150) (low 165 150))))
def stages : Prop := ∀ p q, Matrix p → Matrix q →
  D (.imp (hyp p q) (.conj (.ex 186 (run p q))
    (.imp (run p q) (.conj (unpackBook 186 (rules 110))
      (.imp (bind 186 190 (run p q)) (sameCode 186 190))))))
def protection : Prop := ∀ p q, Matrix p → Matrix q →
  D (.imp (hyp p q) (.imp (run p q) (.imp (listed 188 9)
    (.imp (finish 188) (.iff vanishes (ever p q))))))
def kernel : Prop := ∀ p q, Matrix p → Matrix q →
  D (.imp (hyp p q) (.exSet 0 (.all 9 (.iff (.mem (v 9) 0) (kernelTest p q))))) ∧
  D (.imp (hyp p q) (.conj (.iff (kernelTest p q) (ever p q))
    (subspace (kernelTest p q))))
end Expected
end PC2D1.FND05.RMProtection
