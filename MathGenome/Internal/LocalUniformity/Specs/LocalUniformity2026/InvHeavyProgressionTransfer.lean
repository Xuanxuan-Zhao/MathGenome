import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvOutside
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Bracket

namespace LocalUniformity.InvHeavyProgressionTransferSpec

open InvPolySpec InvSizeSpec

universe u v
noncomputable section

/-- Restriction along the middle Lie homomorphism on the actual lower-central terms. -/
def lowerCentralMap {N P : NilpotentLieGroup.{u,v}} (J : P.Algebra →ₗ⁅ℝ⁆ N.Algebra)
    (s : ℕ) : (P.lowerCentral s).toSubmodule →ₗ[ℝ] (N.lowerCentral s).toSubmodule :=
  J.toLinearMap.restrict fun _ h =>
    LieIdeal.map_lowerCentralSeries_le (s - 1) (f := J) (LieIdeal.mem_map h)

/-- Undo the progression in the horizontal conclusion and restore both outside factors. -/
def transferStatement : Prop :=
  ∀ k r s C : ℕ, ∃ D : ℕ,
    ∀ (N P : NilpotentLieGroup.{u,v}) (M : FilteredNilmanifold N k)
      (Y : FilteredNilmanifold P k) (d e n m : ℕ)
      (B : AdaptedIntegralBasis M d) (E : AdaptedIntegralBasis Y e) (A : ℝ)
      (J : P.Algebra →ₗ⁅ℝ⁆ N.Algebra)
      (p ε u γ : AdaptedPolynomial M.toFilteredLieGroup r)
      (v : AdaptedPolynomial Y.toFilteredLieGroup r)
      (η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ) (q : ℕ) (b : Fin r → ℤ),
      2 ≤ A → 0 < s → N.lowerCentral (s + 1) = ⊥ → P.lowerCentral (s + 1) = ⊥ →
      ControlledCount A C d → ControlledCount A C e →
      B.structureConstantsHeightAtMost (Q A C) →
      E.structureConstantsHeightAtMost (Q A C) →
      (∀ i j, RationalEntryHeightAtMost (B.basis.repr (J (E.basis j)) i) (Q A C)) →
      SmoothAtScale B A C n ε → RationalPolynomial B A C γ →
      (∀ x, p.eval x = ε.eval x * u.eval x * γ.eval x) →
      0 < q → (q : ℝ) ≤ Q A C → (n : ℝ) / Q A C ≤ (m : ℝ) →
      (∀ i, |(b i : ℝ) - (q : ℝ)| ≤ Q A C * n) →
      (∀ x, J (v.logPolynomial x) =
        u.logPolynomial (fun i => (q : ℝ) * x i + (b i : ℝ) - (q : ℝ))) →
      HorizontalConclusion E A C m s v (η.comp (lowerCentralMap J s)) →
      HorizontalConclusion B A D n s p η

end

end LocalUniformity.InvHeavyProgressionTransferSpec
