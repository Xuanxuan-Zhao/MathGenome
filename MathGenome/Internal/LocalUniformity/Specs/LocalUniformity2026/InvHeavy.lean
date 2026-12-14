import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvPair

namespace LocalUniformity.InvHeavySpec

open InvSizeSpec InvPolySpec InvPairSpec

universe u v

/-- The nonzero-frequency instance of the horizontal conclusion at a fixed
class and weight. The induction hypothesis admits an arbitrary initial value. -/
def HorizontalAt (k r s w : ℕ) : Prop :=
  ∀ C : ℕ, ∃ D L : ℕ,
    ∀ (A : ℝ) (n d : ℕ) (N : NilpotentLieGroup.{u,v})
      (M : FilteredNilmanifold N k) (B : AdaptedIntegralBasis M d)
      (p : AdaptedPolynomial M.toFilteredLieGroup r)
      (η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ) (F : M.Quotient → ℂ),
      2 ≤ A → LongEnough A L n → ControlledCount A C d →
      N.lowerCentral (s + 1) = ⊥ → B.structureConstantsHeightAtMost (Q A C) →
      η ≠ 0 → topCharacterWeight M s η = w →
      ControlledFrequency B A C η → HasVerticalFrequency M η F →
      ControlledObservable B A C F →
      LargeMean A C (mean (cube 0 n) (fun x => F (QuotientGroup.mk (p.eval (realPoint x))))) →
      HorizontalConclusion B A D n s p η

/-- The heavy-weight induction step for the normalized trajectory.
The smaller pairs are ordered first by class and then by weight. -/
def heavyStatement : Prop :=
  ∀ k r s w : ℕ, 2 ≤ s → s < w → w ≤ k →
    (∀ s' w' : ℕ, 0 < s' → s' ≤ w' → w' ≤ k →
      (s' < s ∨ s' = s ∧ w' < w) → HorizontalAt.{u,v} k r s' w') →
    ∀ C : ℕ, ∃ D L : ℕ,
      ∀ (A : ℝ) (n d : ℕ) (N : NilpotentLieGroup.{u,v})
        (M : FilteredNilmanifold N k) (B : AdaptedIntegralBasis M d)
        (p : AdaptedPolynomial M.toFilteredLieGroup r)
        (η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ) (F : M.Quotient → ℂ),
        2 ≤ A → LongEnough A L n → ControlledCount A C d →
        N.lowerCentral (s + 1) = ⊥ → B.structureConstantsHeightAtMost (Q A C) →
        p.eval 0 = 1 →
        (∀ β, ‖B.basis.equivFun (p.coefficient β)‖ ≤ Q A C) →
        η ≠ 0 → topCharacterWeight M s η = w →
        ControlledFrequency B A C η → HasVerticalFrequency M η F →
        ControlledObservable B A C F →
        LargeMean A C (mean (cube 0 n) (fun x => F (QuotientGroup.mk (p.eval (realPoint x))))) →
        HorizontalConclusion B A D n s p η

end LocalUniformity.InvHeavySpec
