import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMRecords

namespace PC2D1.FND05.RMTables
open PC2D1.FND04 TwoSort RM RMRecords
open Arithmetic (zero succ)

/-- All entries below k and no repetition. The three scratch variables
start at r, disjoint from the four argument names in the uses below. -/
def good (k l b d r : Nat) : Formula :=
  boundedAll true r (v l) (boundedEx true (r+1) (v k)
    (.conj (read (v b) (v d) (v r) (v (r+1)))
      (boundedAll true (r+2) (v r)
        (read (v b) (v d) (v (r+2)) (v (r+1))).neg)))

def hit (l b d x i : Nat) : Formula :=
  boundedEx true i (v l) (read (v b) (v d) (v i) (v x))

/-- 0 is the size of the range, 1 the length, 2,3 the input record,
4,5 the record of running counts of occupied values. -/
def counts : Formula :=
  .conj (read (v 4) (v 5) zero zero)
    (boundedAll true 6 (v 0) (boundedAll false 7 (v 4)
      (.imp (read (v 4) (v 5) (v 6) (v 7))
        (.conj (.imp (hit 1 2 3 6 8) (read (v 4) (v 5) (succ (v 6)) (succ (v 7))))
          (.imp (hit 1 2 3 6 8).neg (read (v 4) (v 5) (succ (v 6)) (v 7)))))))

def limited (u : Nat) (xs : List Nat) (a : Formula) :=
  xs.foldr (fun i => boundedEx true i (v u)) a

def Fresh (n x : Nat) (xs : List Nat) (a : Formula) : Prop :=
  x < n ∧ (∀ i ∈ xs, i < n) ∧ ∀ i ∈ a.fv, i < n

/-- n is the free size parameter. n+1 bounds all witnesses.
n+2,n+3,n+4 are the length and two data of the list of true indices. -/
def table (n x : Nat) (xs : List Nat) (a : Formula) : Formula :=
  let p := xs.foldr Formula.ex a
  .ex (n+1) (.ex (n+2) (.ex (n+3) (.ex (n+4)
    (.conj (le (v (n+2)) (v n))
      (.conj (good n (n+2) (n+3) (n+4) (n+5))
        (boundedAll true x (v n)
          (.conj (.iff p (hit (n+2) (n+3) (n+4) x (n+5)))
            (.imp p (limited (n+1) xs a)))))))))

def collect (n x : Nat) (xs : List Nat) (a : Formula) : Formula :=
  .imp (boundedAll true x (v n) (xs.foldr Formula.ex a))
    (.ex (n+1) (boundedAll true x (v n) (limited (n+1) xs a)))

namespace Expected
def counting : Prop := Derives RCA0 (.imp (good 0 1 2 3 6)
  (.ex 4 (.ex 5 (.conj counts (read (v 4) (v 5) (v 0) (v 1))))))
def pigeonhole : Prop := Derives RCA0 (.imp (good 0 1 2 3 6) (le (v 1) (v 0)))
def tables : Prop := ∀ (n x : Nat) (xs : List Nat) (a : Formula),
  Fresh n x xs a → Delta0 a → Derives RCA0 (table n x xs a)
def collection : Prop := ∀ (n x : Nat) (xs : List Nat) (a : Formula),
  Fresh n x xs a → Delta0 a → Derives RCA0 (collect n x xs a)
end Expected
end PC2D1.FND05.RMTables
