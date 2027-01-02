import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMRecords

namespace PC2D1.FND05.RMGraphs
open PC2D1.FND04 TwoSort RM RMRecords
open Arithmetic (zero succ)

/-- Positive existential formulas including bounded universal checks. -/
inductive Pos : Formula → Prop where
  | basic {a} : Delta0 a → Pos a
  | ex (i : Nat) {a} : Pos a → Pos (.ex i a)
  | both {a b} : Pos a → Pos b → Pos (.conj a b)
  | either {a b} : Pos a → Pos b → Pos (.disj a b)
  | loop (i j : Nat) {a} : i ≠ j → Pos a → Pos (boundedAll true i (v j) a)

def omits (a : Formula) (l : List Nat) := ∀ i ∈ l, i ∉ a.fv

/-- Slot 4 is scratch for comparing two values of the output slot. -/
def unique (i : Nat) (a : Formula) :=
  Formula.all 4 (.imp (.ex i (.conj a (.equal (v i) (v 4))))
    (.all i (.imp a (.equal (v i) (v 4)))))

def total (i : Nat) (a : Formula) := Formula.conj (.ex i a) (unique i a)
def inputs (binary : Bool) (a : Formula) :=
  Formula.all 0 (if binary then .all 7 a else a)
def function (binary : Bool) (a : Formula) := inputs binary (total 3 a)

def code (binary : Bool) (a : Formula) :=
  let t := if binary then pair (v 0) (v 7) else v 0
  let b := Formula.ex 3 (.conj (.equal (v 9) (pair t (v 3))) a)
  Formula.ex 0 (if binary then .ex 7 b else b)

local notation "D" => Derives RCA0
def normalized (a : Formula) := ∃ p, Sigma1 p ∧ D (.iff a p)

/-- The set is formed with the positive definition of the coded pairs.
Its negative test is available under the same hypotheses. -/
def graph (binary : Bool) (h a : Formula) :=
  normalized a ∧ D (.imp h (function binary a)) ∧
  ∃ p q u, Sigma1 p ∧ Sigma1 q ∧ u ∉ p.fs ∧ u ∉ q.fs ∧ u ∉ a.fs ∧
    D (.iff (code binary a) p) ∧
    D (.imp h (.all 9 (.iff p q.neg))) ∧
    D (.imp h (.exSet u (.all 9 (.iff (.mem (v 9) u) p))))

def compose (a b : Formula) := Formula.ex 2 (.conj a b)

/- Slot 0 is a persistent input. Initial output is 3. Step reads time 1
and state 2 and writes 3. Slot 7 is length, 5 and 6 code the record.
Other free names serve as parameters. -/
def compatible (a b : Formula) :=
  omits a [1,2,4,5,6,7,9] ∧ omits b [4,5,6,7,9]

def history (a b : Formula) :=
  Formula.ex 5 (.ex 6 (.conj
    (.ex 3 (.conj (read (v 5) (v 6) zero (v 3)) a))
    (.conj (boundedAll true 1 (v 7)
      (.ex 2 (.ex 3 (.conj (read (v 5) (v 6) (v 1) (v 2))
        (.conj (read (v 5) (v 6) (succ (v 1)) (v 3)) b)))))
      (read (v 5) (v 6) (v 7) (v 3)))))

def recursionHyp (a b : Formula) :=
  Formula.all 0 (.conj (total 3 a) (.all 1 (.all 2 (total 3 b))))

/-- Stop at the first terminal configuration. Terminal configurations
have no outgoing transition. The state can include the returned value. -/
def terminal (c : Formula) :=
  Formula.ex 1 (.ex 2 (.conj (.equal (v 1) (v 7)) (.conj (.equal (v 2) (v 3)) c)))
def search (a b c : Formula) := Formula.ex 7 (.conj (history a b) (terminal c))
def searchHyp (a b c : Formula) :=
  Formula.all 0 (.conj (unique 3 a)
    (.conj (.all 1 (.all 2 (.conj (unique 3 b) (.imp c (Formula.ex 3 b).neg))))
      (.ex 3 (search a b c))))

def parallel (p q : Formula) :=
  Formula.disj (.conj p (.equal (v 3) one)) (.conj q (.equal (v 3) zero))

namespace Expected
def normal : Prop := ∀ a, Pos a → normalized a
def sigma : Prop := ∀ a, Sigma1 a → Pos a
def graphs : Prop := ∀ d a, Pos a → omits a [4,9] → graph d (function d a) a
def composition : Prop := ∀ a b, Pos a → Pos b → omits a [3,4,9] → omits b [4,9] →
  graph false (.all 0 (.conj (total 2 a) (.all 2 (total 3 b)))) (compose a b)
def recursion : Prop := ∀ a b, Pos a → Pos b → compatible a b →
  graph true (recursionHyp a b) (history a b)
def runs : Prop := ∀ a b c, Pos a → Pos b → Pos c → normalized (search a b c)
def searches : Prop := ∀ a b c, Pos a → Pos b → Pos c → compatible a b →
  omits c [3,4,5,6,7,9] → graph false (searchHyp a b c) (search a b c)
def decisions : Prop := ∀ p q, Pos p → Pos q → omits p [3,4,9] → omits q [3,4,9] →
  graph false (.all 0 (.iff p q.neg)) (parallel p q)
def primitives : Prop :=
  (∀ t : Tm, 3 ∉ t.varFinset → 4 ∉ t.varFinset → 9 ∉ t.varFinset →
    Delta0 (.equal (v 3) t) ∧ graph false (.equal zero zero) (.equal (v 3) t)) ∧
  ∀ u, Delta0 (parallel (.mem (v 0) u) (Formula.mem (v 0) u).neg) ∧
    graph false (.equal zero zero) (parallel (.mem (v 0) u) (Formula.mem (v 0) u).neg)
end Expected
end PC2D1.FND05.RMGraphs
