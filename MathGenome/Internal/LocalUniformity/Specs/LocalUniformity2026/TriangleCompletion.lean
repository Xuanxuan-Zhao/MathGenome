import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Diam

namespace LocalUniformity.TriangleCompletionSpec

open SpRelationSpec

universe u v w

/-- A finite set of distinct labels of common neighbours suffices for the
comparison of the two endpoints. Both structural exponents are uniform in
the model, the band, and the input diameter. -/
def triangleCompletionStatement : Prop :=
  ∀ k d : ℕ, ∃ C₀ c : ℕ, 0 < C₀ ∧
    ∀ C : ℕ, C₀ ≤ C →
    ∀ {N : NilpotentLieGroup.{u,v}} (X : FilteredNilmanifold N k)
      {V : Type w} (W : WindowFamily X.toFilteredLieGroup V)
      (Λ : Subgroup N.G) (b : Module.Basis (Fin d) ℝ N.Algebra)
      (H D T : ℝ) (a z : V × ℕ) (S : Finset ℕ),
      GridDSpec.ControlledModel X Λ b H → 2 ≤ D → 0 < T →
      (H * D) ^ C < (S.card : ℝ) →
      (H * D) ^ C * T ^ 3 ≤ W.length →
      (∀ q ∈ S, ∃ y : V,
        Related W b Λ T D a (y, q) ∧ Related W b Λ T D (y, q) z) →
      Related W b Λ T (H ^ c * D) a z

end LocalUniformity.TriangleCompletionSpec
