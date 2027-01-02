import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D03_01
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Oracle

namespace PC2D1.FND05.RMOracleBounded
open PC2D1.FND04 TwoSort RM RMRecords RMGraphs D03
open Arithmetic (zero succ add mul numeral)
noncomputable section
def bind (xs : List Nat) (a : Formula) := xs.foldr Formula.ex a
def twiceT (x : Tm) := add x x
def incCode (r i c : Tm) :=
  Formula.ex 43 (.conj (tri r i (v 43)) (.equal c (twiceT (succ (twiceT (v 43))))))
def branchCode (query : Bool) (r i j c : Tm) :=
  Formula.ex 42 (.ex 43 (.conj (tri i j (v 42)) (.conj (tri r (v 42) (v 43))
    (.equal c (if query then succ (twiceT (v 43)) else twiceT (succ (succ (twiceT (v 43)))))))))

/- 0 index, 1 input, 2 output, 3 text, 4 tag, 5 length, 6/7 program record.
8 width, 9 time, 10/11 pc record, 12/13 flattened register record.
14 time cursor, 15 pc, 16 opcode, 17 next pc, 18 addressed register,
19/20 targets, 21/22 old/new addressed values, 23 register cursor. -/
def reg (t i x : Tm) := read (v 12) (v 13) (add (mul t (v 8)) i) x
def frame := boundedAll true 23 (v 8) (.disj (.equal (v 23) (v 18))
  (.ex 24 (.conj (reg (v 14) (v 23) (v 24)) (reg (succ (v 14)) (v 23) (v 24)))))
def chooseTarget (a : Formula) :=
  Formula.disj (.conj a (.equal (v 17) (v 19))) (.conj a.neg (.equal (v 17) (v 20)))
def action (u : Nat) :=
  Formula.disj (.conj (incCode (v 18) (v 17) (v 16)) (.equal (v 22) (succ (v 21))))
    (.disj (.conj (branchCode false (v 18) (v 19) (v 20) (v 16))
      (.disj (.conj (.equal (v 21) (succ (v 22))) (.equal (v 17) (v 19)))
        (.conj (.equal (v 21) zero) (.conj (.equal (v 22) zero) (.equal (v 17) (v 20))))))
    (.conj (branchCode true (v 18) (v 19) (v 20) (v 16))
      (.conj (.equal (v 22) (v 21)) (chooseTarget (.mem (v 21) u)))))
def fetch (t c : Tm) (a : Formula) :=
  Formula.ex 15 (.conj (read (v 10) (v 11) t (v 15))
    (.conj (lt (v 15) (v 5)) (.conj (read (v 6) (v 7) (v 15) c) a)))
def transition (u : Nat) :=
  bind [16,17,18,19,20,21,22] (fetch (v 14) (v 16)
    (.conj (read (v 10) (v 11) (succ (v 14)) (v 17))
    (.conj (lt (v 18) (v 8)) (.conj (reg (v 14) (v 18) (v 21))
    (.conj (reg (succ (v 14)) (v 18) (v 22)) (.conj frame (action u)))))))
def trace (u : Nat) (init : Formula) :=
  bind [3,4,5,6,7,8,9,10,11,12,13]
    (.conj (tri (v 3) (v 4) (v 0)) (.conj (pack false 5 6 7 3)
    (.conj (lt zero (v 8)) (.conj (read (v 10) (v 11) zero zero)
    (.conj init (.conj (boundedAll true 14 (v 9) (transition u))
      (fetch (v 9) zero (reg (v 9) zero (v 2)))))))))
def clearFrom (k : Tm) := boundedAll true 23 (v 8)
  (.disj (lt (v 23) k) (reg zero (v 23) zero))
def result (u : Nat) := trace u (.conj (reg zero zero (v 1)) (clearFrom one))
def halts (u : Nat) := Formula.ex 2 (result u)
def outputsBit (u : Nat) := Formula.conj (result u)
  (.disj (.equal (v 2) zero) (.equal (v 2) one))

/-- Code operations on the string part, with tag added separately.
Constant block for register r starts at slot 7 and falls through. -/
def constants (r : Nat) :=
  Formula.ex 11 (.conj (.equal (v 11) (v 0))
    (rebuild (incCode (numeral r) (succ (add (v 7) (v 14))) (v 15))))
def relocateBranch (q : Bool) :=
  Formula.conj (branchCode q (v 31) (v 32) (v 33) (v 30))
    (branchCode q (v 31) (add (v 7) (v 32)) (add (v 7) (v 33)) (v 15))
def moved :=
  bind [30,31,32,33] (.conj (read (v 1) (v 2) (v 14) (v 30))
    (.disj (.conj (.equal (v 30) zero) (.equal (v 15) zero))
    (.disj (.conj (incCode (v 31) (v 32) (v 30))
      (incCode (v 31) (add (v 7) (v 32)) (v 15)))
    (.disj (relocateBranch false) (relocateBranch true)))))
def relocate := bind [11,1,2] (.conj (pack false 11 1 2 0) (rebuild moved))

def load : Nat → Formula
  | 0 => .equal zero zero
  | k+1 => .conj (load k) (reg zero (numeral k) (v (60+k)))
def test (u k : Nat) := trace u (.conj (le (numeral k) (v 8))
  (.conj (load k) (clearFrom (numeral k))))
def columns (u : Nat) (a : Formula) :=
  (a.fs.sort (· ≤ ·)).foldr (fun j b => Formula.conj
    (.all 50 (.iff (column u (numeral j) (v 50)) (.mem (v 50) j))) b) (.equal zero zero)
def truth (a : Formula) := a.subst (fun j => v (60+j)) id
def answer (a : Formula) :=
  Formula.disj (.conj (truth a) (.equal (v 2) one))
    (.conj (truth a).neg (.equal (v 2) zero))

namespace Expected
local notation "D" => Derives RCA0
def transcripts : Prop := ∀ u, Pos (result u) ∧ normalized (result u) ∧
  normalized (halts u) ∧ normalized (outputsBit u)
def assembly : Prop := computed true concat ∧ (∀ r, computed true (constants r)) ∧
  computed true relocate
def testing : Prop := ∀ a : Formula, Delta0 a → ∀ k, (∀ i ∈ a.fv, i < k) →
  ∀ u, u ∉ a.fs → D (.exSet u (columns u a)) ∧
  ∃ p : Oracle.Program, D (.imp (columns u a)
    (.imp (.equal (v 0) (numeral (Oracle.encodeProgram p 0))) (.iff (test u k) (answer a))))
def standard : Prop :=
  letI := Arithmetic.standard
  ∀ (I : Set (Set Nat)) [Nonempty I] (ρ : Nat → Nat) (η : Nat → I) (u : Nat),
    let f := Oracle.phi (ρ 0) (η u).val (ρ 1)
    ((result u).Realize I ρ η ↔ ρ 2 ∈ f) ∧
    ((halts u).Realize I ρ η ↔ f.Dom) ∧
    ((outputsBit u).Realize I ρ η ↔ ρ 2 ∈ f ∧ (ρ 2 = 0 ∨ ρ 2 = 1))
end Expected
end
end PC2D1.FND05.RMOracleBounded
