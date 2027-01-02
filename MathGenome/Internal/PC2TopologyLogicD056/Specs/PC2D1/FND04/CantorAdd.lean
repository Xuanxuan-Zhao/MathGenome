import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.CantorCompare

namespace PC2D1.FND04.CantorAdd
open Arithmetic PABase HilbertSyntax Graph FiniteRecords CantorCompare
local infixr:30 " ⟹ " => Formula.imp
local infixr:35 " ⋏ " => Formula.conj
local infixr:32 " ⋎ " => Formula.disj
local infix:50 " ≐ " => Formula.equal

def power (a : T) := pair a zero

structure Laws (c a s n m : F) : Prop where
  identities : ∀ x, valid (at2 s x zero x ⋏ at2 s zero x x)
  cut : ∀ x t y u, valid (before c x y ⟹ at2 s (pair x t) (pair y u) (pair y u))
  keep : ∀ x t y u z, valid ((before c x y).neg ⟹ at2 s t (pair y u) z ⟹
    at2 s (pair x t) (pair y u) (pair x z))
  sorted : ∀ b d z, valid (yes a b ⟹ yes a d ⟹ at2 s b d z ⟹ yes a z)
  assoc : ∀ b d f x y z, valid (yes a b ⟹ yes a d ⟹ yes a f ⟹
    at2 s b d x ⟹ at2 s d f y ⟹ at2 s x f z ⟹ at2 s b y z)
  strict : ∀ b d f x y, valid (yes a b ⟹ yes a d ⟹ yes a f ⟹
    at2 s b d x ⟹ at2 s b f y ⟹ before c d f ⟹ before c x y)
  interval : valid (yes a (v 1) ⟹ yes a (v 2) ⟹ yes a (v 3) ⟹
    (v 1 ≐ v 2 ⋎ before c (v 1) (v 2)) ⟹ at2 s (v 1) (power (v 3)) (v 4) ⟹
    before c (v 2) (v 4) ⟹ .ex 0 (yes a (v 0) ⋏ before c (v 0) (power (v 3)) ⋏
      at2 s (v 1) (v 0) (v 2)))
  emptyLength : valid (at1 n zero zero)
  lengthStep : ∀ e t j, valid (at1 n t j ⟹ at1 n (pair e t) (succ j))
  emptyMultiple : ∀ e, valid (at2 m e zero zero)
  copies : ∀ e i z, valid (at2 m e i z ⟹ at2 m e (succ i) (pair e z))
  multiple : ∀ e i z w, valid (yes a e ⟹ at2 m e i z ⟹ at2 m e (succ i) w ⟹
    yes a z ⋏ at2 s z (power e) w)
  bound : ∀ e t x j z, valid (yes a (pair e t) ⟹ yes a x ⟹ before c (pair e t) (power x) ⟹
    at1 n (pair e t) j ⟹ at2 m e (succ j) z ⟹ before c e x ⋏ before c (pair e t) z)

def expected : Prop :=
  ∃ (l r g c a h k s n m : F) (H K : Nat → Nat) (A B : Nat → Nat → Nat),
    unary l Pack.left ∧ unary r Pack.right ∧ binary g Records.read ∧
    binary c (fun x y => (Cantor.less x y).toNat) ∧ unary a (fun x => (Cantor.valid x).toNat) ∧
    Primrec H ∧ Primrec K ∧ unary h H ∧ unary k K ∧ CantorCompare.Laws l r g c a h k ∧
    Primrec₂ A ∧ binary s A ∧ unary n Cantor.length ∧ Primrec₂ B ∧ binary m B ∧ Laws c a s n m
end PC2D1.FND04.CantorAdd
