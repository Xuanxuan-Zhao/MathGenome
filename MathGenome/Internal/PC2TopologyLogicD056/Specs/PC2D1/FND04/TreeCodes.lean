import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.BinaryTrees
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.CantorCompare

namespace PC2D1.FND04.TreeCodes
open BinaryTrees Arithmetic PABase HilbertSyntax Graph FiniteRecords PACollect CantorCompare

def code : Tree → Nat
  | .leaf => 0
  | .node s t => Pack.pack (code s) (code t)

local infixr:30 " ⟹ " => Formula.imp
local infixr:35 " ⋏ " => Formula.conj
local infixr:32 " ⋎ " => Formula.disj
local infix:50 " ≐ " => Formula.equal

/-- The row index is the target, the column index is the source. -/
structure Rules (g c a d e h k : F) : Prop where
  trees : ∀ n x t z, valid (Arithmetic.le x n ⟹ at1 k n t ⟹
    equivalent (at2 g t x z) (at1 d x z))
  rows : ∀ n x y t z, valid (Arithmetic.le x n ⟹ Arithmetic.le y n ⟹ at1 h n t ⟹
    equivalent (at2 g t (pair y x) z) (at2 e x y z))
  treeBit : ∀ x, valid (at1 d x zero ⋎ yes d x)
  embedBit : ∀ x y, valid (at2 e x y zero ⋎ before e x y)
  leaf : valid (yes d zero)
  node : ∀ x y, valid (equivalent (yes d (pair x y)) (yes d x ⋏ yes d y))
  shape : valid (yes d (v 0) ⟹ v 0 ≐ zero ⋎
    Formula.ex 1 (.ex 2 ((v 0 ≐ pair (v 1) (v 2)) ⋏ yes d (v 1) ⋏ yes d (v 2))))
  domain : ∀ x y, valid (before e x y ⟹ yes d x ⋏ yes d y)
  bottom : ∀ y, valid (equivalent (before e zero y) (yes d y))
  noNode : ∀ x t, valid (before e (pair x t) zero).neg
  step : ∀ x t y u, valid (yes d (pair x t) ⟹ yes d (pair y u) ⟹
    equivalent (before e (pair x t) (pair y u))
      (before e (pair x t) y ⋎ before e (pair x t) u ⋎ before e x y ⋏ before e t u))
  inclusion : ∀ x, valid (yes a x ⟹ yes d x)
  comparison : ∀ x y, valid (yes a x ⟹ yes a y ⟹ before e x y ⟹ x ≐ y ⋎ before c x y)

def expected : Prop :=
  Function.Injective code ∧
  ∃ (l r g c a b f d e h k : F) (B J D H K : Nat → Nat) (E : Nat → Nat → Nat),
    unary l Pack.left ∧ unary r Pack.right ∧ binary g Records.read ∧
    binary c (fun x y => (Cantor.less x y).toNat) ∧ unary a (fun x => (Cantor.valid x).toNat) ∧
    Primrec B ∧ Primrec J ∧ unary b B ∧ unary f J ∧ Laws l r g c a b f ∧
    Primrec D ∧ Primrec₂ E ∧ Primrec H ∧ Primrec K ∧
    unary d D ∧ binary e E ∧ unary h H ∧ unary k K ∧ Rules g c a d e h k ∧
    (∀ x, D x = 0 ∨ D x = 1) ∧ (∀ x y, E x y = 0 ∨ E x y = 1) ∧
    (∀ x, D x = 1 ↔ ∃ s, code s = x) ∧
    (∀ x y, E x y = 1 ↔ ∃ s t, code s = x ∧ code t = y ∧ Embeds s t)
end PC2D1.FND04.TreeCodes
