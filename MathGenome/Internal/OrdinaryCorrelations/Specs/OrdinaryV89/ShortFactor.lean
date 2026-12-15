import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubeFactors

open Filter
open LocalUniformity (CubeVertex ModelPair modelLog modelCutoff primesUpTo)
open LocalUniformity.CubeDataSpec (CubeTuple)

namespace OrdinaryV89.ShortFactorSpec

noncomputable section

/-- The real twist contributes a factor within the displayed bound of one. -/
def oscillationBoundStatement : Prop :=
  ∀ {j H : ℕ} {X τ x : ℝ} {c : CubeTuple j},
    1 ≤ j → 1 ≤ X → (H : ℝ) ≤ X + 1 →
    c ∈ CubeFactorsSpec.positiveCubes j H → x ∈ Set.Icc X (2 * X) →
    ‖LocalUniformity.CubePhaseSpec.oscillation τ c x - 1‖ ≤
      ((j - 1).factorial : ℝ) * (|τ| * ((H : ℝ) / X) ^ j)

/-- Uniform approximation of the dyadic centre mean by the product of the
prime-local cube integrals in the very short window of Section 30. -/
def shortFactorStatement : Prop :=
  ∀ (A C : ℝ) (j : ℕ), (A + 1 < (j : ℝ)) → 2 ≤ j →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
      ∀ (f : ArithmeticSequence) (a : ModelPair),
        OneBounded f → Multiplicative f →
        (a.xi.character.conductor : ℝ) ≤ modelLog X ^ C → |a.tau| ≤ X ^ A →
        ∀ z : ℕ → ℂ, (∀ p ∈ primesUpTo (modelCutoff X), ‖z p‖ ≤ 1) →
        ∀ (H : ℕ) (c : CubeTuple j), (H : ℝ) ≤ Real.log X →
          c ∈ CubeFactorsSpec.positiveCubes j H →
          ‖(X : ℂ)⁻¹ * (∑ n ∈ LocalUniformity.TruncCubeSpec.centers X,
              ∏ ω : CubeVertex j, LocalUniformity.CubeSpec.conjugateAt ω
                (LocalUniformity.ModelSpec.model f X a
                  (n + (LocalUniformity.CubeSpec.position c.1 c.2 ω).toNat))) -
            (∏ p : LocalUniformity.PadicSpec.cutoffPrimes (modelCutoff X),
                @CubeFactorsSpec.localCubeIntegral j p.val.val ⟨p.val.property⟩
                  (@CubeFactorsSpec.localFactor _ a.xi.character f a.tau
                    p.val.val ⟨p.val.property⟩ (z p.val.val)) c)‖ ≤ ε

end
end OrdinaryV89.ShortFactorSpec
