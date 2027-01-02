import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMProtection

namespace PC2D1.FND05.D03_08
open PC2D1.FND04 TwoSort RM RMRecords RMGraphs RMReduction RMProtection
open RMVector (witness sameCode)
open Arithmetic (zero)

/- The presentation is by the canonical image of the free row space.
Each graph has its own set comprehension, with reusable output slot 0.
The input and output arguments of these macros are in 220..249. -/
def relatedRows (p q : Formula) (x y : Nat) :=
  witness 250 (calcRow false 250 y x) (bind 9 250 (kernelTest p q))
def image (p q : Formula) (x y : Nat) :=
  Formula.conj (relatedRows p q x y)
    (boundedAll true 251 (v y) (relatedRows p q x 251).neg)
def carrier (p q : Formula) (x : Nat) := image p q x x
def operation (p q : Formula) (b : Bool) (x y z : Nat) :=
  Formula.conj (if b then rat x else carrier p q x)
    (.conj (carrier p q y) (witness 252 (calcRow b x y 252) (image p q 252 z)))
def coded (a : Formula) := Formula.exSet 0 (.all 9 (.iff (.mem (v 9) 0) a))
def mapCode (p q : Formula) :=
  code false (bind 220 0 (bind 221 3 (image p q 220 221)))
def opCode (p q : Formula) (b : Bool) :=
  code true (bind 220 0 (bind 221 7 (bind 222 3 (operation p q b 220 221 222))))

def projection (p q : Formula) :=
  Formula.conj (.imp (vec 220) (.ex 221 (image p q 220 221)))
    (.imp (image p q 220 221) (.conj (carrier p q 221)
      (.conj (.imp (image p q 220 222) (sameCode 221 222))
        (.iff (emptyRow 221) (bind 9 220 (kernelTest p q))))))
def descends (p q : Formula) (b : Bool) :=
  Formula.imp (calcRow b 220 221 222)
    (.imp (if b then sameCode 220 223 else image p q 220 223)
      (.imp (image p q 221 224) (.iff (image p q 222 225) (operation p q b 223 224 225))))
def functional (p q : Formula) (b : Bool) :=
  Formula.imp (if b then rat 220 else carrier p q 220)
    (.imp (carrier p q 221) (witness 222 (operation p q b 220 221 222)
      (.conj (carrier p q 222) (.all 223 (.imp (operation p q b 220 221 223) (sameCode 223 222))))))
/- Laws on the actual fixed-point codes. Free number slots are
universally quantified in derivability. The scalars use the same
canonical names and operations as RMVector.rationalField. -/
def addLaws (p q : Formula) :=
  let A := operation p q false
  Formula.conj
    (.imp (emptyRow 229) (.conj (carrier p q 229) (.imp (carrier p q 220)
      (.conj (A 220 229 220) (.ex 221 (A 220 221 229))))))
    (.conj (.imp (A 220 221 223) (A 221 220 223))
      (.imp (A 220 221 223) (.imp (A 221 222 224)
        (.imp (A 223 222 225) (A 220 224 225)))))
def scalarLaws (p q : Formula) :=
  let A := operation p q false
  let M := operation p q true
  Formula.conj
    (.imp (RMArithmetic.names true 13 RMArithmetic.U) (.imp (carrier p q 220) (M 13 220 220)))
    (.conj
      (.imp (A 220 221 222) (.imp (M 13 220 223)
        (.imp (M 13 221 224) (.imp (M 13 222 225) (A 223 224 225)))))
      (.imp (rat 13) (.imp (rat 14) (.conj
        (.imp (RMVector.rationalOp true 13 14 15)
          (.imp (M 14 220 221) (.imp (M 15 220 222) (M 13 221 222))))
        (.imp (RMVector.rationalOp false 13 14 15)
          (.imp (M 13 220 223) (.imp (M 14 220 224)
            (.imp (M 15 220 225) (A 223 224 225)))))))))

def independent (p q : Formula) :=
  bind 230 220 (bind 231 221
    (.imp (.equal (v 230) zero) (.imp (.equal (v 231) one)
      (witness 232 (basis 230 232) (witness 233 (basis 231 233)
        (.all 234 (.all 235 (.all 236 (.all 237 (.all 238 (.all 239
          (.imp (calcRow true 234 232 236) (.imp (calcRow true 235 233 237)
            (.imp (calcRow false 236 237 238) (.imp (image p q 238 239)
              (.imp (emptyRow 239) (.conj (nullQ 234) (nullQ 235))))))))))))))))))
def multiple (p q : Formula) (x : Nat) :=
  witness 226 (image p q x 226) (.imp (emptyRow 226).neg
    (witness 227 (rat 227) (.conj (nullQ 227).neg (operation p q true 227 226 225))))
def requirements (p q : Formula) :=
  RMProtection.splitAt 220 160 161 (RMProtection.splitAt 161 162 163
    (witness 221 (listed 160 221) (witness 222 (listed 162 222)
    (witness 223 (assignment 220 223)
      (.conj (low 221 223) (.conj (low 222 223)
      (witness 224 (basis 223 224) (witness 225 (image p q 224 225)
        (bind 0 163 (.conj (.imp (.ex 1 p) (multiple p q 221))
          (.conj (.imp (.ex 1 q) (multiple p q 222))
            (.imp (.conj (Formula.ex 1 p).neg (Formula.ex 1 q).neg)
              (.all 228 (.imp (low 228 223) (image p q 228 225).neg))))))))))))))

local notation "D" => Derives RCA0
/-- A rational quotient presented by a subspace and a surjective
linear projection onto fixed points, with both induced operations. -/
def Expected : Prop :=
  RMArithmetic.Expected.arithmetic ∧
  RMProtection.Expected.blocks ∧ RMProtection.Expected.locations ∧
  RMProtection.Expected.locationGraph ∧ RMProtection.Expected.kernel ∧
  ∀ p q, Matrix p → Matrix q →
  D (.imp (hyp p q) (coded (mapCode p q))) ∧
  D (.imp (hyp p q) (coded (bind 220 9 (carrier p q 220)))) ∧
  (∀ b, D (.imp (hyp p q) (coded (opCode p q b))) ∧
    D (.imp (hyp p q) (functional p q b)) ∧ D (.imp (hyp p q) (descends p q b))) ∧
  D (.imp (hyp p q) (projection p q)) ∧
  D (.imp (hyp p q) (addLaws p q)) ∧
  D (.imp (hyp p q) (scalarLaws p q)) ∧
  D (.imp (hyp p q) (independent p q)) ∧
  D (.imp (hyp p q) (requirements p q))
end PC2D1.FND05.D03_08
