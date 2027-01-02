import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMOracleBounded

namespace PC2D1.FND05.RMOracle
open PC2D1.FND04 TwoSort RM RMRecords RMGraphs D03 RMOracleBounded
open Arithmetic (zero numeral)
noncomputable section

/-- Parameter slots 1 through k, in descending order. Slot 0 is the witness. -/
def tag (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => PairData.pairT (f (k+1)) (tag f k)

def textCode (p : Oracle.Program) := StringCodes.code (p.map Oracle.encodeInstr)

/-- Bound the suffix by the current pair. Parameter j is supplied at 60+j. -/
def suffixGraph : Nat → Nat → Formula
  | 0,d => .equal (v d) zero
  | k+1,d => boundedEx false (d+1) (v d)
      (.conj (tri (v (60+(k+1))) (v (d+1)) (v d)) (suffixGraph k (d+1)))

def indexGraph (p : Oracle.Program) (k : Nat) :=
  boundedEx false (61+k) (v 0)
    (.conj (tri (numeral (textCode p)) (v (61+k)) (v 0)) (suffixGraph k (61+k)))

def diagonal (u : Nat) := Formula.ex 1 (.conj (.equal (v 1) (v 0)) (halts u))

namespace Expected
def numbering : Prop := RMOracleBounded.Expected.transcripts ∧
  RMOracleBounded.Expected.standard ∧ RMOracleBounded.Expected.assembly ∧
  RMOracleBounded.Expected.testing ∧ ∀ u, normalized (diagonal u)
def coding : Prop := ∀ (p : Oracle.Program) (k : Nat),
  Delta0 (indexGraph p k) ∧ Derives RCA0 (total 0 (indexGraph p k)) ∧
  ∀ {α : Type} [Primcodable α] (f : Nat → α → Nat), (∀ j, Primrec (f j)) →
    Primrec (fun x => Oracle.encodeProgram p (tag (fun j => f j x) k))
def search : Prop := ∀ a : Formula, Delta0 a → ∀ k, (∀ i ∈ a.fv, i ≤ k) →
  ∃ p : Oracle.Program, ∀ u, u ∉ a.fs →
    Derives RCA0 (.exSet u (columns u a)) ∧
    Derives RCA0 (.imp (columns u a) (.imp (indexGraph p k)
      (.iff (diagonal u) (.ex 60 (truth a)))))
end Expected
end
end PC2D1.FND05.RMOracle
