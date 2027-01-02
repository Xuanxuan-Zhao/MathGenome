import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.CantorCodes
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.PARecCodes

namespace PC2D1.FND04.CantorCompare
open Arithmetic PABase HilbertSyntax Graph FiniteRecords PACollect

def yes (a : F) (x : T) := at1 a x (succ zero)
def before (c : F) (x y : T) := at2 c x y (succ zero)

local infixr:30 " ⟹ " => Formula.imp
local infixr:35 " ⋏ " => Formula.conj
local infixr:32 " ⋎ " => Formula.disj
local infix:50 " ≐ " => Formula.equal

/-- The comparison table is flattened using the same pairing as the cells.
Stage n contains every pair in the square through n. -/
structure Laws (l r g c a h k : F) : Prop where
  projections : ∀ x y, valid (at1 l (pair x y) x ⋏ at1 r (pair x y) y)
  stableCmp : ∀ n x y t z, valid (Arithmetic.le x n ⟹ Arithmetic.le y n ⟹
    at1 h n t ⟹ equivalent (at2 g t (pair x y) z) (at2 c x y z))
  stableValid : ∀ n x t z, valid (Arithmetic.le x n ⟹ at1 k n t ⟹
    equivalent (at2 g t x z) (at1 a x z))
  cmpBit : ∀ x y, valid (at2 c x y zero ⋎ before c x y)
  validBit : ∀ x, valid (at1 a x zero ⋎ yes a x)
  empty : valid (yes a zero)
  cell : ∀ x t b, valid (at1 l t b ⟹ equivalent (yes a (pair x t))
    (yes a x ⋏ yes a t ⋏ (t ≐ zero ⋎ b ≐ x ⋎ before c b x)))
  decode : ∀ x e t, valid (yes a x ⟹ (x ≐ zero).neg ⟹ at1 l x e ⟹ at1 r x t ⟹
    x ≐ pair e t)
  first : ∀ x, valid (equivalent (before c zero x) (x ≐ zero).neg ⋏ (before c x zero).neg)
  lex : ∀ x t y u, valid (equivalent (before c (pair x t) (pair y u))
    (before c x y ⋎ x ≐ y ⋏ before c t u))
  trichotomy : ∀ x y, valid (yes a x ⟹ yes a y ⟹ before c x y ⋎ x ≐ y ⋎ before c y x)
  identical : ∀ x y, valid (yes a x ⟹ yes a y ⟹
    equivalent ((before c x y).neg ⋏ (before c y x).neg) (x ≐ y))
  transitive : ∀ x y z, valid (yes a x ⟹ yes a y ⟹ yes a z ⟹
    before c x y ⟹ before c y z ⟹ before c x z)
  bounds : ∀ e t, valid (Arithmetic.lt e (pair e t) ⋏ Arithmetic.lt t (pair e t) ⋏
    (yes a (pair e t) ⟹ before c e (pair e t) ⋏ before c t (pair e t)))

def expected : Prop :=
  ∃ (l r g c a h k : F) (H K : Nat → Nat),
    unary l Pack.left ∧ unary r Pack.right ∧ binary g Records.read ∧
    binary c (fun x y => (Cantor.less x y).toNat) ∧ unary a (fun x => (Cantor.valid x).toNat) ∧
    Primrec H ∧ Primrec K ∧ unary h H ∧ unary k K ∧ Laws l r g c a h k
end PC2D1.FND04.CantorCompare
