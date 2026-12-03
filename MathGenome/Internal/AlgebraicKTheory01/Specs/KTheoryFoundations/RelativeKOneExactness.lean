import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.AbsoluteKOne
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.RelativeWhitehead

/-! The relative-to-absolute map and exactness at absolute K₁ in B09. -/

universe u

namespace KTheoryFoundations.Specs.RelativeKOneExactness

open AbsoluteKOne RelativeWhitehead

/-- The homomorphism induced by inclusion of congruence matrices has image equal to
the kernel of the homomorphism induced by entrywise reduction. -/
def Exactness : Prop :=
  ∀ {R : Type u} [Ring R] (I : TwoSidedIdeal R),
    ∃ h : ((relativeElementarySubgroup I).subgroupOf (congruenceSubgroup I)).Normal,
      letI := h
      letI : Group (relativeKOne I) := by
        unfold relativeKOne
        infer_instance
      ∃ incl : relativeKOne I →* KOne R,
        (∀ g : congruenceSubgroup I, incl (QuotientGroup.mk g) = of g.val) ∧
        incl.range = (map I.ringCon.mk').ker

end KTheoryFoundations.Specs.RelativeKOneExactness
