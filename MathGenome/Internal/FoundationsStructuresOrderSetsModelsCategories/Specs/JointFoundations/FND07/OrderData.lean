import Mathlib.Order.Bounds.Defs
import Mathlib.Order.Preorder.Chain
import Mathlib.Order.Ideal
import Mathlib.Order.Hom.BoundedLattice

/-! Shared conventions for FND-07, chapters 1, 2 and 6.
Use [Lattice L] [Nonempty L] for a lattice in the text.
For bounded lattices the bounds already witness nonemptiness. -/

universe u v

namespace Specs.JointFoundations.FND07

abbrev ChainOn {P : Type u} [Preorder P] : Set P → Prop :=
  IsChain (· ≤ ·)

def ChainOnType := ∀ {P : Type u} [Preorder P], Set P → Prop

abbrev Dir {P : Type u} [Preorder P] : Set P → Prop :=
  fun D => D.Nonempty ∧ DirectedOn (· ≤ ·) D

def DirType := ∀ {P : Type u} [Preorder P], Set P → Prop

abbrev IsJoin {P : Type u} [Preorder P] : Set P → P → Prop :=
  IsLUB

def IsJoinType := ∀ {P : Type u} [Preorder P], Set P → P → Prop

abbrev IsMeet {P : Type u} [Preorder P] : Set P → P → Prop :=
  IsGLB

def IsMeetType := ∀ {P : Type u} [Preorder P], Set P → P → Prop

abbrev principalLower {P : Type u} [Preorder P] : P → Set P :=
  Set.Iic

def principalLowerType := ∀ {P : Type u} [Preorder P], P → Set P

abbrev principalUpper {P : Type u} [Preorder P] : P → Set P :=
  Set.Ici

def principalUpperType := ∀ {P : Type u} [Preorder P], P → Set P

abbrev Down (P : Type u) [PartialOrder P] : Type u :=
  LowerSet P

def DownType := ∀ (P : Type u) [PartialOrder P], Type u

abbrev IsDcpo (P : Type u) [PartialOrder P] : Prop :=
  ∀ D : Set P, Dir D → ∃ x, IsLUB D x

def IsDcpoType := ∀ (P : Type u) [PartialOrder P], Prop

abbrev OrderIdeal (P : Type u) [PartialOrder P] : Type u :=
  Order.Ideal P

def OrderIdealType := ∀ (P : Type u) [PartialOrder P], Type u

abbrev OrderFilter (P : Type u) [PartialOrder P] : Type u :=
  Order.Ideal Pᵒᵈ

def OrderFilterType := ∀ (P : Type u) [PartialOrder P], Type u

abbrev LatticeMap (L : Type u) (M : Type v) [Lattice L] [Nonempty L] [Lattice M] [Nonempty M] : Type (max u v) :=
  LatticeHom L M

def LatticeMapType := ∀ (L : Type u) (M : Type v) [Lattice L] [Nonempty L] [Lattice M] [Nonempty M], Type (max u v)

abbrev BoundedLatticeMap (L : Type u) (M : Type v) [Lattice L] [Lattice M] [BoundedOrder L] [BoundedOrder M] : Type (max u v) :=
  BoundedLatticeHom L M

def BoundedLatticeMapType := ∀ (L : Type u) (M : Type v) [Lattice L] [Lattice M] [BoundedOrder L] [BoundedOrder M], Type (max u v)

end Specs.JointFoundations.FND07
