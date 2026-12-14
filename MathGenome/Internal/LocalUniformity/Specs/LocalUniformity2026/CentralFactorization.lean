import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvPair
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvVertical

namespace LocalUniformity.CentralFactorizationSpec

open InvPolySpec InvPairSpec InvSizeSpec InvVerticalSpec

universe u v

/-- Central factorization with the ordinary total-degree filtration. The size and
length exponents are chosen before the nilmanifold, inputs and sample length. -/
def factorizationStatement : Prop :=
  ∀ k r C : ℕ, ∃ D L : ℕ,
    ∀ (A : ℝ) (n : ℕ) (N : NilpotentLieGroup.{u,v}) (d e : ℕ)
      (M : FilteredNilmanifold N k) (B : AdaptedIntegralBasis M d)
      (T : Submodule ℝ N.Algebra) (a : Module.Basis (Fin e) ℝ T)
      (ξ : T →ₗ[ℝ] ℝ) (F : M.Quotient → ℂ)
      (g : AdaptedPolynomial M.toFilteredLieGroup r),
      2 ≤ A → LongEnough A L n →
      IsRationalCentralSpace M T → CentralBasisBounds B a A C →
      FrequencyHeight a (Q A C) ξ →
      HasVerticalFrequency M ξ F → ControlledObservable B A C F →
      LargeMean A C (mean (cube 0 n)
        (fun x => F (QuotientGroup.mk (g.eval (realPoint x))))) →
      CentralFactorization B A D n g.eval ξ

end LocalUniformity.CentralFactorizationSpec
