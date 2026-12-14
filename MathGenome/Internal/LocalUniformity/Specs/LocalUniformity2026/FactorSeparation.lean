import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.TruncCube
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.RealCube

open Filter
open scoped BigOperators Topology

namespace LocalUniformity.FactorSeparationSpec

noncomputable section

open CubeDataSpec (CubeTuple cubes)
open CubePhaseSpec (realFactor)
open PadicSpec (cutoffPrimes localCubeIntegral localFactor)

/-- Uniform separation of the real oscillatory factor and the prime-local factors
of the model, on the original dyadic centre interval. Cube lengths satisfy
(N \le X+1), allowing either integer length from a real window (H\le X). -/
def separationStatement : Prop :=
  ∀ j : ℕ, 2 ≤ j → ∀ A C : ℝ, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ X : ℝ in atTop,
      ∀ {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q), ξ.IsPrimitive →
        (q : ℝ) ≤ (modelLog X) ^ C →
        ∀ (f : ArithmeticSequence), OneBounded f → CoprimeMultiplicative f →
          f 1 = 1 →
          ∀ τ : ℝ, |τ| ≤ 3 * X ^ A →
          ∀ z : ℕ → ℂ, (∀ p ∈ primesUpTo (modelCutoff X), ‖z p‖ ≤ 1) →
          ∀ (N : ℕ) (c : CubeTuple j), (N : ℝ) ≤ X + 1 → c ∈ cubes j N →
          ‖(X : ℂ)⁻¹ * (∑ n ∈ TruncCubeSpec.centers X,
              ∏ ω : CubeVertex j, CubeSpec.conjugateAt ω
                (modelSequence (modelCutoff X) f ξ τ
                  (n + (CubeSpec.position c.1 c.2 ω).toNat))) -
            realFactor X τ c *
              (∏ p : cutoffPrimes (modelCutoff X),
                @localCubeIntegral j p.val.val ⟨p.val.property⟩
                  (@localFactor q ξ f τ p.val.val ⟨p.val.property⟩ (z p.val.val)) c)‖ ≤ ε

end
end LocalUniformity.FactorSeparationSpec
