import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvSize
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Grids

namespace LocalUniformity.InvHeavyTightenedModelSpec

universe u v

/-- Refiltration keeps the group and lattice fixed. The metric comparison is
stated on representatives of the very same right cosets in the two models. -/
def refiltrationStatement : Prop :=
  ∀ s k C : ℕ, ∃ D : ℕ, ∀ A : ℝ, 2 ≤ A →
    ∀ (P : NilpotentLieGroup.{u,v}) (d : ℕ) (Y : FilteredNilmanifold P k)
      (E : AdaptedIntegralBasis Y d) (F : FilteredLieGroup P k),
      P.lowerCentral (s + 1) = ⊥ →
      InvSizeSpec.ControlledCount A C d →
      E.structureConstantsHeightAtMost (InvSizeSpec.Q A C) →
      (∀ i ≤ k, ∃ W : Submodule ℝ (Fin d → ℝ), InvSizeSpec.ControlledSubspace A C W ∧
        ∀ z, z ∈ F.lieLayer i ↔ E.basis.equivFun z ∈ W) →
      ∃ (Y' : FilteredNilmanifold P k) (E' : AdaptedIntegralBasis Y' d),
        Y'.lattice = Y.lattice ∧ (∀ i, Y'.layer i = F.layer i) ∧
        E'.structureConstantsHeightAtMost (InvSizeSpec.Q A D) ∧
        (∀ i j, RationalEntryHeightAtMost (E.basis.repr (E'.basis i) j)
          (InvSizeSpec.Q A D)) ∧
        (∀ i j, RationalEntryHeightAtMost (E'.basis.repr (E.basis i) j)
          (InvSizeSpec.Q A D)) ∧
        ∀ x y : P.G,
          E.quotientDistance (QuotientGroup.mk x) (QuotientGroup.mk y) ≤
            InvSizeSpec.Q A D * E'.quotientDistance (QuotientGroup.mk x) (QuotientGroup.mk y)

end LocalUniformity.InvHeavyTightenedModelSpec
