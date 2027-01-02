import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D03_08

namespace PC2D1.FND05.RMSubspaceReverse
open PC2D1.FND04 TwoSort RM RMRecords RMGraphs RMReduction RMProtection D03_08
open RMVector (witness holds)
open Arithmetic (zero succ)

/- The two principles need only be instantiated on D03_08's coded rational
spaces. Set 1 enumerates rows, 2 is the proposed W, 0 is reserved for
comprehension. The matrix parameters can use all remaining set slots. -/
def proper (p q : Formula) :=
  Formula.conj (.mem zero 2)
    (.conj (.all 220 (.imp (holds 2 220) (.conj (carrier p q 220)
      (.all 221 (.all 222 (.conj
        (.imp (holds 2 221) (.imp (operation p q false 221 220 222) (holds 2 222)))
        (.imp (operation p q true 221 220 222) (holds 2 222))))))))
    (.conj (witness 220 (holds 2 220) (emptyRow 220).neg)
      (witness 220 (carrier p q 220) (holds 2 220).neg)))

/- Nonempty list with head 240 and tail of length 241 in beta record
242,243. Coefficients are head 230 and a trimmed row 231 of length
232 at most 241 (implicit trailing zeros). Sum the tail on representatives
in beta record 233,234, then add the head and project. -/
def step (combine : Bool → Nat → Nat → Nat → Formula) :=
  witness 224 (cell 242 223 224) (witness 225 (atQ 231 223 225)
    (witness 226 (combine true 225 224 226) (witness 227 (cell 233 223 227)
      (witness 228 (combine false 227 226 228)
        (read (v 233) (v 234) (succ (v 223)) (v 228))))))
def expansion (combine : Bool → Nat → Nat → Nat → Formula)
    (proj : Nat → Nat → Formula) (x : Nat) :=
  witness 232 (len 231 232) (.conj (low 231 241)
    (.ex 233 (.ex 234 (.conj (read (v 233) (v 234) zero zero)
    (.conj (boundedAll true 223 (v 232) (step combine))
      (witness 235 (cell 233 232 235) (witness 236 (combine true 230 240 236)
        (witness 237 (combine false 236 235 237) (proj 237 x)))))))))
def coordinates (p q : Formula) := expansion calcRow (image p q)
def finite (p q : Formula) :=
  Formula.conj (holds 2 240)
    (.conj (boundedAll true 223 (v 241) (witness 224 (cell 242 223 224) (holds 2 224)))
      (.conj (.all 220 (.imp (holds 2 220) (.ex 230 (.ex 231 (coordinates p q 220)))))
        (.all 220 (.imp (emptyRow 220) (.all 230 (.all 231 (.imp (coordinates p q 220)
          (.conj (nullQ 230) (emptyRow 231)))))))))
def hasSpace (p q : Formula) (basisRequired : Bool) :=
  Formula.exSet 2 (.conj (proper p q) (if basisRequired then
    .ex 240 (.ex 241 (.ex 242 (.ex 243 (finite p q)))) else .equal zero zero))
def line (p q : Formula) := Formula.ex 230 (operation p q true 230 240 9)
def sep (p q : Formula) :=
  Formula.exSet 0 (.all 0 (.conj (.imp (.ex 1 p) (holds 0 0))
    (.imp (.ex 1 q) (holds 0 0).neg)))
def ran (p : Formula) := Formula.exSet 0 (.all 0 (.iff (holds 0 0) (.ex 1 p)))
def never := (Formula.equal zero zero).neg
def admissibleMatrix (p : Formula) := Matrix p ∧ 1 ∉ p.fs ∧ 2 ∉ p.fs
def injectionRange := graphAt 3 (v 1) (v 0)
local notation "D" => Derives RCA0
def Expected : Prop :=
  D (.exSet 1 enumeration) ∧
  (∀ p q, admissibleMatrix p → admissibleMatrix q →
    D (.imp (hyp p q) (.imp (hasSpace p q false) (sep p q)))) ∧
  (∀ p q, Matrix p → Matrix q →
    D (.imp (hyp p q) (.imp (proper p q) (.imp (finite p q) (coded (line p q)))))) ∧
  (∀ p, admissibleMatrix p →
    D (.imp enumeration (.imp (hasSpace p never true) (ran p)))) ∧
  D (.imp enumeration (.imp (hasSpace injectionRange never true) (ran injectionRange)))
end PC2D1.FND05.RMSubspaceReverse
