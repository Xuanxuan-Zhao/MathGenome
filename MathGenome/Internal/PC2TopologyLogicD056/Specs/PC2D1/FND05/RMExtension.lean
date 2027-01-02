import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMReals

namespace PC2D1.FND05.RMExtension
open PC2D1.FND04 TwoSort RM RMRecords RMGraphs D03 RMArithmetic RMReals
open Arithmetic (zero succ)
local notation "D" => Derives RCA0

/-- Arguments use slots above 7. -/
def getF (g : Nat) (i j : Tm) := Formula.ex 0 (.ex 3
  (.conj (.equal (v 0) i) (.conj (.equal (v 3) j) (graphAt g (v 0) (v 3)))))
def powF (i j : Tm) := Formula.ex 0 (.ex 7 (.ex 3
  (.conj (.equal (v 0) zero) (.conj (.equal (v 7) i) (.conj (.equal (v 3) j) power)))))
def twice (t : Tm) := succ (succ t)
def inc (q : R) (i : Nat) := plus q ⟨one,zero,v i⟩
def leF (p q : R) := (ltF q p).neg
def unitF (q : R) := Formula.conj (leF Z q) (leF q U)
def near (p q : R) (i : Nat) := Formula.conj (leF p (inc q i)) (leF q (inc p i))
def rat (i a : Nat) := Formula.conj (domain true i) (unpack i a (unitF (raw true a)))

/-- A standalone name or a row of the given table, indexed by a rational code. -/
structure Stream where
  g : Nat
  row : Option Nat := none
def readF (s : Stream) (i j : Tm) :=
  getF s.g (match s.row with | none => i | some a => pair (v a) i) j
def probe (s : Stream) (a : Nat) (b : Formula) :=
  Formula.all a (.all (a+1) (.all (a+2)
    (.imp (readF s (v a) (v (a+1))) (.imp (powF (v a) (v (a+2)))
      (unpack (a+1) (a+4) b)))))
def bound (s t : Stream) (i : Option Nat) :=
  probe s 10 (probe t 20
    (leF (lower 10) (match i with | none => upper 20 | some j => inc (upper 20) j)))
def closeF (s t : Stream) (i : Option Nat) := Formula.conj (bound s t i) (bound t s i)
def row (f a : Nat) : Stream := ⟨f,some a⟩
def single (x : Nat) : Stream := ⟨x,none⟩
def rows (f : Nat) := Formula.all 8 (.imp (rat 8 50)
  (.conj (.all 10 (.conj (.ex 11 (readF (row f 8) (v 10) (v 11)))
    (.all 11 (.all 12 (.imp (readF (row f 8) (v 10) (v 11))
      (.imp (readF (row f 8) (v 10) (v 12)) (.equal (v 11) (v 12))))))))
    (bound (row f 8) (row f 8) none)))
def modulusF (f m : Nat) := Formula.all 40 (.all 41 (.all 42 (.all 43
  (.imp (getF m (v 40) (v 41)) (.imp (powF (v 41) (v 42)) (.imp (powF (v 40) (v 43))
    (.all 8 (.all 9 (.imp (rat 8 50) (.imp (rat 9 60)
      (.imp (unpack 8 50 (unpack 9 60 (near (raw true 50) (raw true 60) 42)))
        (bound (row f 8) (row f 9) (some 43)))))))))))))
def dataF (f m : Nat) := Formula.conj (function false (graphAt m (v 0) (v 3)))
  (.conj (rows f) (modulusF f m))
def point (x : Nat) := Formula.conj (fast x)
  (probe (single x) 10 (.conj (leF Z (upper 10)) (leF (lower 10) U)))

/-- Slot 41 is max(k, μ(0), …, μ(k)) with k in slot 40. -/
def maximumF (m : Nat) := Formula.conj (le (v 40) (v 41))
  (.conj (.ex 44 (.conj (.equal (v 44) (succ (v 40)))
    (boundedAll true 45 (v 44) (.ex 46 (.conj (getF m (v 45) (v 46)) (le (v 46) (v 41)))))))
    (.disj (.equal (v 40) (v 41)) (.ex 45 (.conj (le (v 45) (v 40)) (getF m (v 45) (v 41))))))
def normalize (m : Nat) := Formula.ex 40 (.ex 41
  (.conj (.equal (v 40) (v 0)) (.conj (.equal (v 41) (v 3)) (maximumF m))))
def clampF (q : R) := Formula.disj (.conj (ltF q Z) (names true 8 Z))
  (.disj (.conj (ltF U q) (names true 8 U)) (.conj (unitF q) (names true 8 q)))
def evaluate (f m x : Nat) := Formula.ex 40 (.ex 41 (.ex 10 (.ex 11 (.ex 8 (.ex 13
  (.conj (.equal (v 40) (twice (v 0))) (.conj (.equal (v 13) (v 3))
    (.conj (maximumF m) (.conj (.equal (v 10) (twice (v 41)))
      (.conj (getF x (v 10) (v 11)) (.conj (unpack 11 14 (clampF (raw true 14)))
        (readF (row f 8) (v 40) (v 13)))))))))))))
def resultF (f m x y : Nat) := Formula.all 0 (.all 3
  (.iff (graphAt y (v 0) (v 3)) (evaluate f m x)))
def hyp (f m x : Nat) := Formula.conj (dataF f m) (point x)
def atPoint (f m x y : Nat) := Formula.conj (point x) (resultF f m x y)
def extendsF (f x y : Nat) := Formula.all 8 (.imp (rat 8 50)
  (.imp (unpack 8 30 (constantName x)) (closeF (single y) (row f 8) none)))
def continuousF (m x z y t : Nat) := Formula.all 40 (.all 41 (.all 42 (.all 43
  (.imp (lt zero (v 40)) (.imp (maximumF m) (.imp (powF (succ (v 41)) (v 42))
    (.imp (powF (v 40) (v 43)) (.imp (closeF (single x) (single z) (some 42))
      (closeF (single y) (single t) (some 43))))))))))

namespace Expected
def extension : Prop :=
  (∀ m, graph false (function false (graphAt m (v 0) (v 3))) (normalize m)) ∧
  (∀ f m x, graph false (hyp f m x) (evaluate f m x)) ∧
  (∀ f m x y, D (.imp (dataF f m) (.imp (atPoint f m x y)
    (.conj (fast y) (extendsF f x y))))) ∧
  ∀ f m x z y t, D (.imp (dataF f m) (.imp (atPoint f m x y) (.imp (atPoint f m z t)
    (.conj (.imp (agree x z) (agree y t)) (continuousF m x z y t)))))
end Expected
end PC2D1.FND05.RMExtension
