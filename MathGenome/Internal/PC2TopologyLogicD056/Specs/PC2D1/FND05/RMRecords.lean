import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMLogic

namespace PC2D1.FND05.RMRecords
open PC2D1.FND04 TwoSort RM
open Arithmetic (zero succ add mul)

def v (i : Nat) : Tm := .var i
def fresh (s : Finset Nat) := s.sup id + 1

def division (u m q r : Tm) : Formula :=
  .conj (.equal u (add (mul q m) r))
    (.conj (lt r m) (.conj (le q u) (le r u)))

def residue (u m r : Tm) : Formula :=
  let q := fresh (u.varFinset ∪ m.varFinset ∪ r.varFinset)
  boundedEx false q u (division u m (v q) r)

def modulus (i d : Tm) := add one (mul (succ i) d)
def read (b d i r : Tm) := residue b (modulus i d) r

def divides (g m : Tm) : Formula :=
  let q := fresh (g.varFinset ∪ m.varFinset)
  boundedEx false q m (.equal (mul g (v q)) m)

def coprime (a m : Tm) : Formula :=
  let g := fresh (a.varFinset ∪ m.varFinset)
  boundedAll false g m (.imp (.conj (divides (v g) a) (divides (v g) m))
    (.equal (v g) one))

def invertible (a m : Tm) : Formula :=
  let t := fresh (a.varFinset ∪ m.varFinset)
  boundedEx true t m (residue (mul (v t) a) m one)

def multiple (d n : Tm) : Formula :=
  let i := fresh (d.varFinset ∪ n.varFinset)
  boundedAll true i n (divides (succ (v i)) d)

def agrees (l b d B D : Tm) : Formula :=
  let i := fresh (l.varFinset ∪ b.varFinset ∪ d.varFinset ∪ B.varFinset ∪ D.varFinset)
  let r := i + 1
  boundedAll true i l (boundedAll false r b
    (.imp (read b d (v i) (v r)) (read B D (v i) (v r))))

/- Free names 0,1,2,3,4 denote length, old dividend, old step,
new entry, new step. Names 5,6,7 denote stage, dividend, multiplier. -/
def suitable : Formula :=
  .conj (lt (succ (add (v 1) (v 3))) (v 4)) (multiple (v 4) (succ (v 0)))

def fitted : Formula :=
  boundedAll true 8 (v 5)
    (.conj (.imp (lt (v 8) (v 0))
      (boundedAll false 9 (v 1)
        (.imp (read (v 1) (v 2) (v 8) (v 9)) (read (v 6) (v 4) (v 8) (v 9)))))
      (.imp (.equal (v 8) (v 0)) (read (v 6) (v 4) (v 8) (v 3))))

def simultaneous : Formula :=
  .conj fitted (.conj (lt zero (v 7))
    (.conj (boundedAll true 8 (v 5) (divides (modulus (v 8) (v 4)) (v 7)))
      (boundedAll false 8 (v 0) (.imp (le (v 5) (v 8))
        (invertible (v 7) (modulus (v 8) (v 4)))))))

namespace Expected
local notation "D" => Derives RCA0
local notation "x" => v 0
local notation "y" => v 1
local notation "z" => v 2
local notation "w" => v 3

def semiring : Prop :=
  D (.equal (add (add x y) z) (add x (add y z))) ∧
  D (.equal (add x y) (add y x)) ∧
  D (.imp (.equal (add x z) (add y z)) (.equal x y)) ∧
  D (.equal (mul (mul x y) z) (mul x (mul y z))) ∧
  D (.equal (mul x y) (mul y x)) ∧
  D (.equal (mul x (add y z)) (add (mul x y) (mul x z))) ∧
  D (.equal (mul x one) x) ∧
  D (.equal (add x one) (succ x))

def ordered : Prop :=
  D (le zero x) ∧ D (le x x) ∧ D (.disj (le x y) (le y x)) ∧
  D (.imp (le x y) (.imp (le y x) (.equal x y))) ∧
  D (.imp (le x y) (.imp (le y z) (le x z))) ∧
  D (.iff (lt x y) (le y x).neg) ∧
  D (.iff (le (add x z) (add y z)) (le x y)) ∧
  D (.imp (lt zero z) (.iff (lt (mul x z) (mul y z)) (lt x y))) ∧
  D (.imp (le x y) (le (mul x z) (mul y z)))

def divide : Prop :=
  D (.imp (lt zero y) (boundedEx false 2 x (boundedEx false 3 x (division x y z w)))) ∧
  D (.imp (division x y z w) (.imp (division x y (v 4) (v 5))
    (.conj (.equal z (v 4)) (.equal w (v 5)))))

def pairing : Prop :=
  D (.imp (lt (add x y) (add z w)) (lt (pair x y) (pair z w))) ∧
  D (.conj (le x (pair x y)) (le y (pair x y))) ∧
  D (.imp (.equal (pair x y) (pair z w)) (.conj (.equal x z) (.equal y w))) ∧
  D (boundedEx false 1 x (boundedEx false 2 x (unpair x y z))) ∧
  D (.imp (unpair x y z) (.imp (unpair x w (v 4))
    (.conj (.equal y w) (.equal z (v 4)))))

def tests : Prop :=
  (∀ a b c, Delta0 (unpair a b c)) ∧
  (∀ a b c d, Delta0 (division a b c d)) ∧
  (∀ a b c d, Delta0 (read a b c d)) ∧
  (∀ a b c d e, Delta0 (agrees a b c d e)) ∧
  (∀ a b, Delta0 (coprime a b) ∧ Delta0 (invertible a b) ∧ Delta0 (multiple a b)) ∧
  Delta0 suitable ∧ Delta0 simultaneous ∧
  Sigma1 (.ex 4 suitable) ∧ Sigma1 (.ex 6 (.ex 7 simultaneous))

def reading : Prop :=
  D (boundedEx false 3 x (read x y z w)) ∧
  D (.imp (read x y z w) (.imp (read x y z (v 4)) (.equal w (v 4))))

def inverse : Prop :=
  D (.imp (lt zero x) (.imp (lt one y) (.imp (coprime x y) (invertible x y))))

def moduli : Prop :=
  D (.ex 4 suitable) ∧
  D (.imp suitable (.imp (lt (v 8) (v 9)) (.imp (le (v 9) x)
    (coprime (modulus (v 8) (v 4)) (modulus (v 9) (v 4))))))

def residues : Prop :=
  D (.imp suitable (.imp (le (v 5) (succ x)) (.ex 6 (.ex 7 simultaneous))))

def append : Prop :=
  D (.ex 4 (.ex 6 (.conj suitable
    (.conj (agrees x y z (v 6) (v 4)) (read (v 6) (v 4) x w)))))
end Expected
end PC2D1.FND05.RMRecords
