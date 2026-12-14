import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Geom

namespace LocalUniformity.SpPairErrorBoundsSpec

universe u v

/-- Recombination of the two left and two right errors of a graph comparison.
The smooth coefficients use the cell variable; the rational coefficients use
the original variable and have one common denominator. -/
def recombineStatement : Prop :=
  ∀ d k : ℕ, ∃ A C : ℕ, 1 ≤ A ∧ ∀
    (N : NilpotentLieGroup.{u,v}) (M : FilteredNilmanifold N k)
    (B : AdaptedIntegralBasis M d) (J : ShortInterval)
    (φ : N.G ≃* N.G) (L : N.Algebra ≃ₗ⁅ℝ⁆ N.Algebra)
    (e₁ e₂ r₁ r₂ : ℝ → N.G) (U : ℕ),
    2 ≤ U →
    B.structureConstantsHeightAtMost U →
    (∀ i j, RationalEntryHeightAtMost (B.basis.repr (L (B.basis i)) j) U) →
    (∀ x, φ (N.exp x) = N.exp (L x)) →
    (∀ i x, x ∈ M.layer i → φ x ∈ M.layer i) →
    B.smoothOn e₁ J U → B.smoothOn e₂ J U →
    B.denominatorAtMost r₁ U → B.denominatorAtMost r₂ U →
    B.smoothOn (fun t => e₁ t * (φ (e₂ t))⁻¹) J ((A : ℝ) * (U : ℝ) ^ C) ∧
    B.denominatorAtMost (fun t => (φ (r₂ t))⁻¹ * r₁ t) ((A : ℝ) * (U : ℝ) ^ C)

end LocalUniformity.SpPairErrorBoundsSpec
