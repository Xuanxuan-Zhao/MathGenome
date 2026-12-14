import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Diam

namespace LocalUniformity.SpecifiedRootSpec

open GridDSpec SpRelationSpec

universe u v w

/-- Appendix D, Lemma D.4. The two exponents are uniform for fixed degree
and dimension, and the output diameter is linear in the input diameter. -/
def specifiedRootStatement : Prop :=
  ∀ k d : ℕ, ∃ C₀ K : ℕ, ∀ C : ℕ, C₀ ≤ C →
    ∀ {N : NilpotentLieGroup.{u,v}} {V : Type w}
      (X : FilteredNilmanifold N k) (Λ : Subgroup N.G)
      (b : Module.Basis (Fin d) ℝ N.Algebra)
      (W : WindowFamily X.toFilteredLieGroup V)
      (H T D : ℝ) (S : Finset (V × ℕ)) (J : ℕ),
      ControlledModel X Λ b H → IsCluster W b Λ T D S →
      (∀ p, labelMultiplicity S p ≤ J) →
      (J : ℝ) * (H * D) ^ C ≤ (S.card : ℝ) →
      (H * D) ^ C * T ^ 4 ≤ W.length →
      (∀ a ∈ S, ¬ UnitGridObstruction X b (W.trajectory a.1)
        (window W a.1) ((H * D) ^ C)) →
      ∀ anchor : ↥S, ∃ β : ℝ → N.G, IsRootAt W b Λ (H ^ K * D) S anchor β

end LocalUniformity.SpecifiedRootSpec
