import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Cubes
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.FactorSeparation

namespace LocalUniformity.MainProdSpec

noncomputable section

/-- The uniform cube average of the absolute real and prime-local factors in the product lower bound. -/
def factorProductMean {j : ℕ} (f : ArithmeticSequence) (X : ℝ) (a : ModelPair)
    (z : ℕ → ℂ) (L : ℕ) : ℝ :=
  finiteAverage (CubeDataSpec.cubes j L) fun c =>
    ‖CubePhaseSpec.realFactor X a.tau c‖ *
      ∏ p : PadicSpec.cutoffPrimes (modelCutoff X),
        ‖@PadicSpec.localCubeIntegral j p.val.val ⟨p.val.property⟩
          (@PadicSpec.localFactor _ a.xi.character f a.tau p.val.val
            ⟨p.val.property⟩ (z p.val.val)) c‖

/-- The selected integer length retains the original cube bias and a positive
mean product of the absolute factors for the same model pair. The polynomial
bounds on the pair are the input from the preceding section. -/
def positiveProductStatement.{u,v} : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k dim : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M dim) (F : M.Quotient → ℂ),
    AtomSpec.IsFixedObservable B F →
    ∀ η : ℝ, 0 < η →
      ∃ δ H₀ : ℝ, 0 < δ ∧ ∀ A C : ℝ, ∃ X₀ : ℝ,
        ∀ (X H : ℝ) (f : ArithmeticSequence) (a : ModelPair),
          X₀ ≤ X → H₀ ≤ H → ShortAdmissible X H →
          OneBounded f → CoprimeMultiplicative f → ModelSpec.IsChoice f X a →
          η * X * H ≤ AtomSpec.localUniformity F f X H →
          (a.xi.character.conductor : ℝ) ≤ modelLog X ^ C → |a.tau| ≤ X ^ A →
          ∃ L : ℕ, (L = ⌊H⌋₊ ∨ (0 < Int.fract H ∧ L = ⌊H⌋₊ + 1)) ∧ |(L : ℝ) - H| ≤ 1 ∧
            δ ≤ CubesSpec.integerCentreMean (k + 1) (ModelSpec.model f X a) X L ∧
            ∀ z : ℕ → ℂ, (∀ p ∈ primesUpTo (modelCutoff X), ‖z p‖ ≤ 1) →
              δ ≤ factorProductMean (j := k + 1) f X a z L

end

end LocalUniformity.MainProdSpec
