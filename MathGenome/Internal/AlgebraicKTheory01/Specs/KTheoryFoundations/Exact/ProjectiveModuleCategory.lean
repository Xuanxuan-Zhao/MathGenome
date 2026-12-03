import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.ExactStructure
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.FiniteProjective
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

open CategoryTheory CategoryTheory.Limits

universe u v

namespace KTheoryFoundations.Specs.C02

/-- Finite projective right modules carry the split exact structure. Its conflations
are exactly the short exact sequences in the ambient category of right modules
whose terms belong to the full subcategory of finite projectives. -/
def ProjectiveExactStructureExists : Prop :=
  ∀ (R : Type u) [Ring R],
    ∃ h : HasFiniteBiproducts (FiniteProjective.{u,v} R),
      letI := h
      ∃ A : ExactStructureData (FiniteProjective.{u,v} R),
        ∀ S : ShortComplex (FiniteProjective.{u,v} R),
          (A.IsConflation S ↔ Nonempty S.Splitting) ∧
          (A.IsConflation S ↔ (S.map (inclusion R)).ShortExact)

end KTheoryFoundations.Specs.C02
