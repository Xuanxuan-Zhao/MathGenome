import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D03_02
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D03_04

namespace PC2D1.FND04.TheoryT.IntSet
open Expr Syntax Judgment PathOps D03_01 D03_02 Hedberg

def Z := plus nat nat
def zCode := cPlus cNat cNat
def pos := left nat nat
/-- neg n represents −1−n. -/
def neg := right nat nat
def forward := lam Z Z (cases nat nat Z (pos (succ (var 0)))
  (natRec Z (pos zero) (neg (var 1)) (var 0)) (var 0))
def backward := lam Z Z (cases nat nat Z
  (natRec Z (neg zero) (pos (var 1)) (var 0)) (neg (succ (var 0))) (var 0))

namespace Expected
def small : Prop := ∀ {Γ}, T (valid Γ) →
  T (ty Γ Z) ∧ T (tm Γ zCode univ) ∧ T (tyEq Γ (el zCode) Z)
def decidability : Prop := ∀ {Γ}, T (valid Γ) →
  Holds Γ (decEqType nat) ∧ Holds Γ (decEqType Z) ∧ Holds Γ (setType Z)
def maps : Prop := ∀ {Γ}, T (valid Γ) →
  T (tm Γ forward (arr Z Z)) ∧ T (tm Γ backward (arr Z Z)) ∧
  T (tmEq Γ (ev Z Z forward (neg zero)) (pos zero) Z) ∧
  T (tmEq Γ (ev Z Z backward (pos zero)) (neg zero) Z) ∧
  ∀ {n}, T (tm Γ n nat) →
    T (tm Γ (pos n) Z) ∧ T (tm Γ (neg n) Z) ∧
    T (tmEq Γ (ev Z Z forward (pos n)) (pos (succ n)) Z) ∧
    T (tmEq Γ (ev Z Z forward (neg (succ n))) (neg n) Z) ∧
    T (tmEq Γ (ev Z Z backward (neg n)) (neg (succ n)) Z) ∧
    T (tmEq Γ (ev Z Z backward (pos (succ n))) (pos n) Z)
def inverseLaws : Prop := ∀ {Γ}, T (valid Γ) →
  Holds Γ (roundTrip Z Z forward backward) ∧ Holds Γ (roundTrip Z Z backward forward) ∧
  Holds Γ (isEquiv Z Z forward)
end Expected
end PC2D1.FND04.TheoryT.IntSet
