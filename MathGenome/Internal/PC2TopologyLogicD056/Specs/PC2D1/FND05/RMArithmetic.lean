import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D03_01

namespace PC2D1.FND05.RMArithmetic
open PC2D1.FND04 TwoSort RM RMRecords RMGraphs D03
open Arithmetic (zero succ add mul)
local notation "D" => Derives RCA0

/-- (positive part minus negative part) over a positive denominator. -/
structure F (α : Type) where
  p : α
  n : α
  d : α

abbrev R := F Tm
def natF (x : Tm) : R := ⟨x,zero,one⟩
def opp (x : R) : R := ⟨x.n,x.p,x.d⟩
def plus (x y : R) : R :=
  ⟨add (mul x.p y.d) (mul x.d y.p),add (mul x.n y.d) (mul x.d y.n),mul x.d y.d⟩
def times (x y : R) : R :=
  ⟨add (mul x.p y.p) (mul x.n y.n),add (mul x.n y.p) (mul x.p y.n),mul x.d y.d⟩
def cross (x y : R) := add (mul x.p y.d) (mul y.n x.d)
def eqF (x y : R) := Formula.equal (cross x y) (cross y x)
def ltF (x y : R) := lt (cross x y) (cross y x)
def raw (q : Bool) (a : Nat) : R := ⟨v a,v (a+1),if q then succ (v (a+2)) else one⟩

/-- Decode i = T(T(p,n),d) with T the triangular pairing.
The integer interpretation ignores the denominator digit. -/
def unpack (i a : Nat) (b : Formula) :=
  boundedEx false (a+3) (v i) (boundedEx false (a+2) (v i)
    (.conj (tri (v (a+3)) (v (a+2)) (v i))
      (boundedEx false a (v (a+3)) (boundedEx false (a+1) (v (a+3))
        (.conj (tri (v a) (v (a+1)) (v (a+3))) b)))))
def minimal (q : Bool) (i : Nat) (x : R) :=
  boundedAll true 39 (v i) (unpack 39 40 (eqF (raw q 40) x)).neg
def domain (q : Bool) (i : Nat) := unpack i 30 (minimal q i (raw q 30))
def names (q : Bool) (i : Nat) (x : R) :=
  unpack i 30 (.conj (minimal q i (raw q 30)) (eqF (raw q 30) x))
def compareF (q strict : Bool) (i j : Nat) :=
  unpack i 10 (unpack j 20 ((if strict then ltF else eqF) (raw q 10) (raw q 20)))

inductive Op where
  | norm | embed | neg | sum | prod | inv
  deriving DecidableEq
def action (q : Bool) (o : Op) (x y : R) (k : Nat) : Formula :=
  match o with
  | .norm => names q k x
  | .embed => names q k (natF (v 0))
  | .neg => names q k (opp x)
  | .sum => names q k (plus x y)
  | .prod => names q k (times x y)
  | .inv =>
    .disj (.conj (.equal x.p x.n) (names q k (natF zero)))
      (.disj
        (boundedEx false 8 (v 10) (.conj (.equal x.p (add x.n (succ (v 8)))) (names q k ⟨x.d,zero,succ (v 8)⟩)))
        (boundedEx false 8 (v 11) (.conj (.equal x.n (add x.p (succ (v 8)))) (names q k ⟨zero,x.d,succ (v 8)⟩))))
def operation (q : Bool) (o : Op) :=
  unpack 0 10 (unpack 7 20 (action q o (raw q 10) (raw q 20) 3))

def Z := natF zero
def U := natF one
def laws (x y z : R) : List Formula :=
  [eqF (plus x y) (plus y x), eqF (plus (plus x y) z) (plus x (plus y z)),
   eqF (plus x Z) x, eqF (plus x (opp x)) Z,
   eqF (times x y) (times y x), eqF (times (times x y) z) (times x (times y z)),
   eqF (times x U) x, eqF (times x (plus y z)) (plus (times x y) (times x z)),
   ltF Z U, .disj (ltF x y) (.disj (eqF x y) (ltF y x)),
   .imp (ltF x y) (.imp (ltF y z) (ltF x z)),
   .iff (ltF (plus x z) (plus y z)) (ltF x y),
   .imp (ltF Z x) (.imp (ltF Z y) (ltF Z (times x y))),
   .imp (eqF x y) (.conj (eqF (plus x z) (plus y z))
      (.conj (eqF (times x z) (times y z))
        (.conj (.iff (eqF x z) (eqF y z)) (.iff (ltF x z) (ltF y z))))),
   .imp (.equal x.p (add x.n (succ (v 8)))) (eqF (times x ⟨x.d,zero,succ (v 8)⟩) U),
   .imp (.equal x.n (add x.p (succ (v 8)))) (eqF (times x ⟨zero,x.d,succ (v 8)⟩) U)]

/-- Base b = input + 2. Length is slot 7. -/
def radix := succ (succ (v 0))
def initial := Formula.equal (v 3) one
def advance := Formula.equal (v 3) (mul (v 2) radix)
def power := history initial advance
def geom (p : Tm) : R := ⟨p,one,p⟩
def weight (p : Tm) : R := ⟨succ (v 0),zero,p⟩
def series (sum : Bool) := Formula.ex 8 (.conj
  (.ex 3 (.conj power (.equal (v 3) (v 8))))
  (names true 3 (if sum then geom (v 8) else weight (v 8))))

namespace Expected
def arithmetic : Prop := ∀ q : Bool,
  Delta0 (domain q 0) ∧
  D (.exSet 0 (.all 0 (.iff (.mem (v 0) 0) (domain q 0)))) ∧
  (∀ s, Delta0 (compareF q s 0 7) ∧ computed true
    (parallel (compareF q s 0 7) (compareF q s 0 7).neg)) ∧
  (∀ o, (o = Op.inv → q = true) → computed true (operation q o)) ∧
  D (.imp (domain q 0) (.imp (domain q 7)
    (.iff (compareF q false 0 7) (.equal (v 0) (v 7))))) ∧
  D (.ex 3 (.conj (domain q 3) (lt (v 0) (v 3)))) ∧
  ∀ f ∈ laws (raw q 10) (raw q 20) (raw q 30), D f

def geometric : Prop :=
  computed true power ∧ (∀ s, computed true (series s)) ∧
  D (.imp power (.conj (lt (v 7) (v 3))
    (.conj (.imp (.equal (v 7) zero) (eqF (geom (v 3)) Z))
    (.conj (ltF (geom (v 3)) U)
      (eqF (plus (geom (v 3)) (weight (mul (v 3) radix))) (geom (mul (v 3) radix))))))) ∧
  D (.imp power (.ex 8 (.ex 6 (.conj (.equal (v 8) (succ (v 7)))
    (.conj (.equal (v 6) (mul (v 3) radix))
      (.ex 7 (.ex 3 (.conj (.equal (v 7) (v 8)) (.conj (.equal (v 3) (v 6)) power))))))))) ∧
  D (.imp (lt (v 11) (v 10)) (.ex 0 (.ex 7 (.ex 3 (.conj (.equal (v 0) zero)
    (.conj power (ltF ⟨succ one,zero,v 3⟩ (raw true 10))))))))
end Expected
end PC2D1.FND05.RMArithmetic
