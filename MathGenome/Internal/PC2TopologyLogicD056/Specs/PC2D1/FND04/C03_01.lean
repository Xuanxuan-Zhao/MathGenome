import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Graph
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Records

namespace PC2D1.FND04.FiniteRecords
open Arithmetic HilbertSyntax PABase Graph PARecordExist

/-- Argument slots start at one. Slot zero holds the result. -/
def at1 (a : F) (x y : T) := a.subst fun | 0 => y | _ => x
def at2 (a : F) (x z y : T) := a.subst fun | 0 => y | 1 => x | _ => z

def unary (a : F) (f : Nat → Nat) : Prop :=
  Sigma1 a ∧ (∀ i ∈ a.fv, i ≤ 1) ∧
  (∀ ρ, TrueInNat a ρ ↔ ρ 0 = f (ρ 1)) ∧
  valid (.ex 0 (a.conj (.all 2 ((at1 a (v 1) (v 2)).imp (.equal (v 2) (v 0))))))

def binary (a : F) (f : Nat → Nat → Nat) : Prop :=
  Sigma1 a ∧ (∀ i ∈ a.fv, i ≤ 2) ∧
  (∀ ρ, TrueInNat a ρ ↔ ρ 0 = f (ρ 1) (ρ 2)) ∧
  valid (.ex 0 (a.conj (.all 3 ((at2 a (v 1) (v 2) (v 3)).imp (.equal (v 3) (v 0))))))

def pair (x y : T) : T := succ (add (mul (add x y) (add x y)) x)
def code (l b d : T) := pair l (pair b d)
local infixr:30 " ⟹ " => Formula.imp
local infixr:35 " ⋏ " => Formula.conj

structure Laws (left right len num stride get cut push : F) : Prop where
  projections : ∀ x y, valid (at1 left (pair x y) x ⋏ at1 right (pair x y) y)
  fields : ∀ l b d, valid (at1 len (code l b d) l ⋏ at1 num (code l b d) b ⋏
    at1 stride (code l b d) d)
  empty : valid (at1 len (code zero zero zero) zero)
  access : ∀ l b d i u, valid (Arithmetic.lt i l ⟹ readAt b d i u ⟹ at2 get (code l b d) i u)
  outside : ∀ r l i, valid (at1 len r l ⟹ Arithmetic.le l i ⟹ at2 get r i zero)
  restriction : ∀ r l n t i u, valid (at1 len r l ⟹ at2 cut r n t ⟹
    (Arithmetic.le n l ⟹ at1 len t n) ⋏ (Arithmetic.le l n ⟹ at1 len t l) ⋏
    (Arithmetic.lt i n ⟹ at2 get r i u ⟹ at2 get t i u))
  extension : ∀ r l x t i u, valid (at1 len r l ⟹ at2 push r x t ⟹
    at1 len t (succ l) ⋏ at2 get t l x ⋏
    (Arithmetic.lt i l ⟹ at2 get r i u ⟹ at2 get t i u))

def expected : Prop :=
  Graph.Expected.representation ∧ Pack.Spec.packPR ∧ Pack.Spec.decodePR ∧
  Records.Spec.operationsPR ∧ Records.Spec.represent ∧ Records.Spec.solution ∧
  Records.Spec.access ∧ Records.Spec.initial ∧ Records.Spec.outside ∧
  Records.Spec.restriction ∧ Records.Spec.extension ∧
  ∃ a b c d e f g h : F, unary a Pack.left ∧ unary b Pack.right ∧
    unary c Records.length ∧ unary d Records.num ∧ unary e Records.step ∧
    binary f Records.read ∧ binary g Records.restrict ∧ binary h Records.extend ∧
    Laws a b c d e f g h
end PC2D1.FND04.FiniteRecords
