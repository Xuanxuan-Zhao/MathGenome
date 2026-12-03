import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.AbsoluteKOne
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ElementaryBlockFactorization
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Statements of Whitehead's lemma and block additivity for absolute `K₁` (B03). -/

universe u

namespace KTheoryFoundations.Specs.WhiteheadLemma

open StableLinear ElementaryGroups AbsoluteKOne ElementaryBlockFactorization
open scoped QuotientGroup

/-- The stable elementary subgroup is the derived subgroup of the stable linear group. -/
def ElementarySubgroupEqCommutator : Prop :=
  ∀ (R : Type u) [Ring R], ElementarySubgroup R = commutator (StableGL R)

/-- The stable elementary subgroup is normal. -/
def ElementarySubgroupNormal : Prop :=
  ∀ (R : Type u) [Ring R], (ElementarySubgroup R).Normal

/-- The canonical identification takes the abelianization class to the elementary coset. -/
def EquivElementaryQuotient : Prop :=
  ∀ (R : Type u) [Ring R], ∃ h : (ElementarySubgroup R).Normal,
    letI := h
    ∃! e : KOne R ≃* (StableGL R ⧸ ElementarySubgroup R),
      ∀ x : StableGL R, e (of x) = QuotientGroup.mk x

/-- For any two finite sizes, the class of the block sum is the sum of the classes. -/
def AddClassBlockDiagonal : Prop :=
  ∀ {R : Type u} [Ring R] {n m : ℕ} (g : FiniteGL R n) (h : FiniteGL R m),
    addClass (ofFinite (n + m) (blockDiagonal g h)) =
      addClass (ofFinite n g) + addClass (ofFinite m h)

end KTheoryFoundations.Specs.WhiteheadLemma
