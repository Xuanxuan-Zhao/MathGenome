import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvPair
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Bch

namespace LocalUniformity.InvMinimalSpec

open InvPairSpec InvPolySpec InvSizeSpec

universe u v

/-- The horizontal lemma on a fixed class, with the constants chosen before the
ambient model and sample length. The input polynomial may have any initial value. -/
def HorizontalAtClass (k r s : ℕ) : Prop :=
  ∀ C : ℕ, ∃ D L : ℕ,
    ∀ (A : ℝ) (n : ℕ) (N : NilpotentLieGroup.{u,v}) (d : ℕ)
      (M : FilteredNilmanifold N k) (B : AdaptedIntegralBasis M d),
      2 ≤ A → LongEnough A L n → ControlledCount A C d →
      N.lowerCentral (s + 1) = ⊥ → N.lowerCentral s ≠ ⊥ →
      B.structureConstantsHeightAtMost (Q A C) →
      ∀ (p : AdaptedPolynomial M.toFilteredLieGroup r)
        (η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ) (F : M.Quotient → ℂ),
        ControlledFrequency B A C η → HasVerticalFrequency M η F →
        ControlledObservable B A C F →
        LargeMean A C (mean (cube 0 n) (fun x => F (QuotientGroup.mk (p.eval (realPoint x))))) →
        HorizontalConclusion B A D n s p η

/-- The minimal-weight branch of the horizontal descent for normalized input. -/
def minimalWeightStatement : Prop :=
  ∀ (k r s : ℕ), 2 ≤ s → (∀ t, 0 < t → t < s → HorizontalAtClass.{u,v} k r t) →
    ∀ C : ℕ, ∃ D L : ℕ,
      ∀ (A : ℝ) (n : ℕ) (N : NilpotentLieGroup.{u,v}) (d : ℕ)
        (M : FilteredNilmanifold N k) (B : AdaptedIntegralBasis M d),
        2 ≤ A → LongEnough A L n → ControlledCount A C d →
        N.lowerCentral (s + 1) = ⊥ →
        B.structureConstantsHeightAtMost (Q A C) →
        ∀ (p : AdaptedPolynomial M.toFilteredLieGroup r)
          (η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ) (F : M.Quotient → ℂ),
          p.eval 0 = 1 → (∀ β, ‖B.basis.equivFun (p.coefficient β)‖ ≤ Q A C) →
          η ≠ 0 → topCharacterWeight M s η = s →
          ControlledFrequency B A C η → HasVerticalFrequency M η F →
          ControlledObservable B A C F →
          LargeMean A C (mean (cube 0 n) (fun x => F (QuotientGroup.mk (p.eval (realPoint x))))) →
          HorizontalConclusion B A D n s p η

/-- For the actual paired quotient in the minimal-weight case, the class drops
by exactly one and the image of both copies of the last term survives there. -/
def pairedClassStatement : Prop :=
  ∀ (k s : ℕ) (N R : NilpotentLieGroup.{u,v}) (M : FilteredNilmanifold N k)
    (S : LieSubalgebra ℝ (N.Algebra × N.Algebra)) (q : S →ₗ⁅ℝ⁆ R.Algebra)
    (η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ),
    2 ≤ s → (S : Set (N.Algebra × N.Algebra)) = pairLayer M 0 →
    Function.Surjective q →
    (∀ z, q z = 0 ↔ z.val ∈ centralKernel N s η) →
    η ≠ 0 → topCharacterWeight M s η = s →
    R.lowerCentral s = ⊥ ∧ R.lowerCentral (s - 1) ≠ ⊥ ∧
    ∀ z : S, z.val.1 ∈ N.lowerCentral s → z.val.2 ∈ N.lowerCentral s →
      q z ∈ R.lowerCentral (s - 1)

/-- The two-step Lie quotient in which the off-diagonal coordinate is computed. -/
noncomputable def offDiagonalIdeal (N : NilpotentLieGroup.{u,v}) (J : LieIdeal ℝ N.Algebra) :
    LieIdeal ℝ N.Algebra := ⁅(⊤ : LieIdeal ℝ N.Algebra), J⁆

/-- The off-diagonal identity in logarithmic coordinates modulo the ideal
[g,g₂]. The bracket lands in g₂/[g,g₂] and depends on the first-layer inputs.
For the trajectory, the hypothesis in g/g₂ is the additivity of its linear part. -/
def offDiagonalStatement : Prop :=
  ∀ (N : NilpotentLieGroup.{u,v}) (s : ℕ) (J : LieIdeal ℝ N.Algebra)
    (a γ gₕ gₙ gₙₕ : N.G),
    N.lowerCentral (s + 1) = ⊥ → N.lowerCentral 2 ≤ J →
    gₕ = a * γ → N.log gₙₕ - (N.log gₕ + N.log gₙ) ∈ J →
    let p := LieSubmodule.Quotient.mk' (offDiagonalIdeal N J)
    p (N.log (a⁻¹ * gₙₕ * γ⁻¹) - N.log gₙ) =
      p (N.log gₙₕ - N.log gₕ - N.log gₙ) +
        ⁅(2 : ℝ)⁻¹ • p (N.log gₕ) - p (N.log a), p (N.log gₙ)⁆

end LocalUniformity.InvMinimalSpec
