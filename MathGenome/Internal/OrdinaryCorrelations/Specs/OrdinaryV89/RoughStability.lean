import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ModelDefs
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Rough

namespace OrdinaryV89.RoughStabilitySpec

open Filter Set
open LocalUniformity (ModelPair modelLog modelCutoff modelHeight modelLower modelUpper
  modelUpperLog roughDirichletSeries)
open LocalUniformity.MaxKernelSpec (abscissa vertical)
open LocalUniformity.RoughSpec (twistedRoughSum)
open LocalUniformity.ModelSpec (IsMaximizer objective)

/-- The complex rough mean is stable throughout the closed window at a centered
maximum, uniformly in the function, primitive character and frequency. -/
def roughStabilityStatement : Prop :=
  ∃ C X₀ : ℝ, 0 < C ∧ 2 ≤ X₀ ∧
    ∀ X : ℝ, X₀ ≤ X →
      ∀ b : ArithmeticSequence, OneBounded b →
        (CompletelyMultiplicative b ∨ ZeroOnPositive b) →
        ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q), ψ.IsPrimitive →
          (ψ.conductor : ℝ) ≤ Real.sqrt (modelCutoff X) →
          ∀ v : ℝ,
            (∀ u : ℝ, |u - v| ≤ modelUpperLog X →
              ‖roughDirichletSeries (modelCutoff X) b ψ
                (vertical (abscissa (modelUpperLog X)) u)‖ ≤
              ‖roughDirichletSeries (modelCutoff X) b ψ
                (vertical (abscissa (modelUpperLog X)) v)‖) →
            ∀ Z ∈ Icc (modelLower X) (modelUpper X),
              ‖twistedRoughSum (modelCutoff X) Z b ψ v / (Z : ℂ) -
                twistedRoughSum (modelCutoff X) (modelUpper X) b ψ v /
                  (modelUpper X : ℂ)‖ ≤ C * modelLog X ^ (-(1 / 5 : ℝ))

/-- For every sufficiently large scale, the entire centered interval about
an interior global maximizer fits in the search interval. -/
def centeredMaximizerStatement : Prop :=
  ∀ᶠ X : ℝ in atTop,
    modelUpperLog X ≤ modelHeight X / 2 ∧
    ∀ (f : ArithmeticSequence) (a : ModelPair),
      IsMaximizer f X a → |a.tau| ≤ modelHeight X / 2 →
        ∀ u : ℝ, |u - a.tau| ≤ modelUpperLog X →
          objective f X a.xi u ≤ objective f X a.xi a.tau

end OrdinaryV89.RoughStabilitySpec
