import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.TreeCodes
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.ACA

namespace PC2D1.FND04.BadDescent
open PABase FiniteRecords CantorCompare TwoSort
local notation "Z₀" => Arithmetic.zero
local notation "s₀" => Arithmetic.succ
local infixr:30 " ⟹ " => Formula.imp
local infixr:35 " ⋏ " => Formula.conj
local infixr:32 " ⋎ " => Formula.disj
local infix:50 " ≐ " => Formula.equal

-- U is set variable 0 and the graph is set variable 1.
def missing (a : F) (x : T) :=
  ofArithmetic (yes a x) ⋏ (Formula.mem x 0).neg
def lower (a c : F) (x y : T) :=
  missing a y ⋏ ofArithmetic (before c y x)
def failure (a c : F) :=
  Formula.all 0 (missing a (v 0) ⟹ Formula.ex 1 (lower a c (v 0) (v 1))) ⋏
    Formula.ex 0 (missing a (v 0))

def start (a : F) (x : T) :=
  missing a x ⋏ Formula.all 10 (lt (v 10) x ⟹ (missing a (v 10)).neg)
def step (a c : F) (x y : T) :=
  (missing a x ⋏ lower a c x y ⋏
    Formula.all 10 (lt (v 10) y ⟹ (lower a c x (v 10)).neg)) ⋎
  (missing a x).neg ⋏ y ≐ Z₀

-- k is the final index. Auxiliary number names 6 through 10 are bound.
def record (a c l g : F) (k r : T) :=
  ofArithmetic (at1 l r (s₀ k)) ⋏
  Formula.ex 6 (ofArithmetic (at2 g r Z₀ (v 6)) ⋏ start a (v 6)) ⋏
  Formula.all 7 (lt (v 7) k ⟹ Formula.ex 8 (Formula.ex 9 (
    ofArithmetic (at2 g r (v 7) (v 8)) ⋏
    ofArithmetic (at2 g r (s₀ (v 7)) (v 9)) ⋏ step a c (v 8) (v 9))))

def graphBody (a c l g : F) :=
  Formula.ex 1 (Formula.ex 2 (Formula.ex 3 (
    v 0 ≐ pair (v 1) (v 2) ⋏ record a c l g (v 1) (v 3) ⋏
    ofArithmetic (at2 g (v 3) (v 1) (v 2)))))

def graphEq (a c l g : F) :=
  Formula.all 0 (.iff (.mem (v 0) 1) (graphBody a c l g))

def entry (i x : T) := Formula.mem (pair i x) 1
def total :=
  Formula.all 0 (Formula.ex 1 (entry (v 0) (v 1) ⋏
    Formula.all 2 (entry (v 0) (v 2) ⟹ v 2 ≐ v 1)))
def values (p : T → Formula) := Formula.all 0 (Formula.all 1 (entry (v 0) (v 1) ⟹ p (v 1)))
def ordered (p : T → T → Formula) :=
  Formula.all 0 (Formula.all 1 (Formula.all 2 (Formula.all 3 (
    lt (v 0) (v 1) ⟹ entry (v 0) (v 2) ⟹ entry (v 1) (v 3) ⟹ p (v 2) (v 3)))))
def bad (d e : F) :=
  total ⋏ values (fun x => ofArithmetic (yes d x)) ⋏
    ordered (fun x y => (ofArithmetic (before e x y)).neg)
def result (a c l g d e : F) :=
  graphEq a c l g ⋏ values (missing a) ⋏
  ordered (fun x y => ofArithmetic (before c y x)) ⋏ bad d e

def expected : Prop :=
  ∃ a c l g d e : F,
    unary a (fun x => (Cantor.valid x).toNat) ∧
    binary c (fun x y => (Cantor.less x y).toNat) ∧
    unary l Records.length ∧ binary g Records.read ∧
    ∃ (D : Nat → Nat) (E : Nat → Nat → Nat),
      Primrec D ∧ Primrec₂ E ∧ unary d D ∧ binary e E ∧
      (∀ x, D x = 1 ↔ ∃ s, TreeCodes.code s = x) ∧
      (∀ x y, E x y = 1 ↔ ∃ s t, TreeCodes.code s = x ∧ TreeCodes.code t = y ∧ BinaryTrees.Embeds s t) ∧
      Proves ACA (close (failure a c ⟹ Formula.exSet 1 (result a c l g d e)))
end PC2D1.FND04.BadDescent
