import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ElementaryBlockFactorization
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.RingTheory.TwoSidedIdeal.Kernel

/-! The relative Whitehead lemma for an arbitrary two-sided ideal of a unital ring. -/

noncomputable section

universe u

namespace KTheoryFoundations.Specs.RelativeWhitehead

open StableLinear ElementaryGroups ElementaryBlockFactorization

variable {R : Type u} [Ring R]

/-- The kernel of entrywise reduction in the stable general linear group. -/
def congruenceSubgroup (I : TwoSidedIdeal R) : Subgroup (StableGL R) :=
  (map I.ringCon.mk').ker

/-- The normal closure of the ideal transvections inside the stable elementary group. -/
def relativeElementaryInElementary (I : TwoSidedIdeal R) : Subgroup (Elementary R) :=
  Subgroup.normalClosure {e | ∃ g : ElementaryGenerator R, g.coeff ∈ I ∧ elementary g = e}

/-- The relative elementary subgroup viewed inside the stable general linear group. -/
def relativeElementarySubgroup (I : TwoSidedIdeal R) : Subgroup (StableGL R) :=
  (relativeElementaryInElementary I).map (ElementarySubgroup R).subtype

/-- The relative K₁ quotient by the relative elementary subgroup. -/
def relativeKOne (I : TwoSidedIdeal R) : Type u :=
  (congruenceSubgroup I) ⧸ ((relativeElementarySubgroup I).subgroupOf (congruenceSubgroup I))

abbrev StableSubgroupType := ∀ {R : Type u} [Ring R], TwoSidedIdeal R → Subgroup (StableGL R)
abbrev RelativeElementaryInElementaryType :=
  ∀ {R : Type u} [Ring R], TwoSidedIdeal R → Subgroup (Elementary R)
abbrev RelativeKOneType := ∀ {R : Type u} [Ring R], TwoSidedIdeal R → Type u

def RelativeElementaryLeElementary : Prop :=
  ∀ {R : Type u} [Ring R] (I : TwoSidedIdeal R),
    relativeElementarySubgroup I ≤ ElementarySubgroup R

def RelativeElementaryLeCongruence : Prop :=
  ∀ {R : Type u} [Ring R] (I : TwoSidedIdeal R),
    relativeElementarySubgroup I ≤ congruenceSubgroup I

def BlockDiagonalInvMemRelative : Prop :=
  ∀ {R : Type u} [Ring R] (I : TwoSidedIdeal R) {n : ℕ} (g : FiniteGL R n),
    ofFinite n g ∈ congruenceSubgroup I →
      ofFinite (n + n) (blockDiagonal g g⁻¹) ∈ relativeElementarySubgroup I

def RelativeElementaryNormal : Prop :=
  ∀ {R : Type u} [Ring R] (I : TwoSidedIdeal R),
    ((relativeElementarySubgroup I).subgroupOf (congruenceSubgroup I)).Normal

/-- The products in either order have equal classes in the relative quotient. -/
def RelativeKOneAbelian : Prop :=
  ∀ {R : Type u} [Ring R] (I : TwoSidedIdeal R) (g h : congruenceSubgroup I),
    (QuotientGroup.mk (g * h) : relativeKOne I) = QuotientGroup.mk (h * g)

end KTheoryFoundations.Specs.RelativeWhitehead
