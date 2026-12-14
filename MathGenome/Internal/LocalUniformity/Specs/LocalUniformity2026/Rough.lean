import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ModelData
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.MaxKernel

namespace LocalUniformity.RoughSpec

open Set

noncomputable section

def twistedRoughSum (R Z : ℝ) (b : ArithmeticSequence)
    {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ) : ℂ :=
  ∑ n ∈ initialSegment ⌊Z⌋₊, roughCoefficients R b ψ n * archimedeanTwist (-v) n

def minimumDistance (X R : ℝ) (b : ArithmeticSequence)
    {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v T : ℝ) : ℝ :=
  sInf ((fun β => roughDistanceSq X R b ψ (v + β)) '' Icc (-T) T)

def roughHalaszStatement : Prop :=
  ∃ C X₀ : ℝ, 0 < C ∧ 2 ≤ X₀ ∧
    ∀ X : ℝ, X₀ ≤ X →
      ∀ (b : ArithmeticSequence), OneBounded b → CompletelyMultiplicative b →
        (b 1 = 1 ∨ ∀ n : ℕ, 0 < n → b n = 0) →
        ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q), ψ.IsPrimitive →
          (ψ.conductor : ℝ) ≤ (modelCutoff X) ^ (1 / 2 : ℝ) →
          ∀ Z v T : ℝ, Z ∈ Icc (modelLower X) (modelUpper X) →
            1 ≤ T → T ≤ modelLog X / 2 →
            ‖twistedRoughSum (modelCutoff X) Z b ψ v‖ / Z ≤
              C * (roughDensity (modelCutoff X) *
                Real.exp (-minimumDistance X (modelCutoff X) b ψ v T / 2) +
                1 / T + (Real.log (modelCutoff X) + Real.log (modelLog X)) / modelLog X)

def roughLogStatement : Prop :=
  ∃ C X₀ : ℝ, 0 < C ∧ 2 ≤ X₀ ∧
    ∀ X : ℝ, X₀ ≤ X →
      ∀ (b : ArithmeticSequence), OneBounded b → CompletelyMultiplicative b → b 1 = 1 →
        ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q), ψ.IsPrimitive →
          (ψ.conductor : ℝ) ≤ (modelCutoff X) ^ (1 / 2 : ℝ) →
          ∀ v : ℝ,
            let F := roughDirichletSeries (modelCutoff X) b ψ
              (MaxKernelSpec.vertical (MaxKernelSpec.abscissa (modelUpperLog X)) v)
            F ≠ 0 ∧
              |Real.log ‖F‖ -
                (Real.log (modelUpperLog X * roughDensity (modelCutoff X)) -
                  roughDistanceSq X (modelCutoff X) b ψ v)| ≤ C

def roughStabilityStatement : Prop :=
  ∃ C X₀ : ℝ, 0 < C ∧ 2 ≤ X₀ ∧
    ∀ X : ℝ, X₀ ≤ X →
      ∀ (b : ArithmeticSequence), OneBounded b → CompletelyMultiplicative b →
        (b 1 = 1 ∨ ∀ n : ℕ, 0 < n → b n = 0) →
        ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q), ψ.IsPrimitive →
          (ψ.conductor : ℝ) ≤ (modelCutoff X) ^ (1 / 2 : ℝ) →
          ∀ v : ℝ,
            (∀ u : ℝ, |u - v| ≤ modelUpperLog X →
              ‖roughDirichletSeries (modelCutoff X) b ψ
                (MaxKernelSpec.vertical (MaxKernelSpec.abscissa (modelUpperLog X)) u)‖ ≤
              ‖roughDirichletSeries (modelCutoff X) b ψ
                (MaxKernelSpec.vertical (MaxKernelSpec.abscissa (modelUpperLog X)) v)‖) →
            ∀ Z ∈ Icc (modelLower X) (modelUpper X),
              ‖twistedRoughSum (modelCutoff X) Z b ψ v / (Z : ℂ) -
                twistedRoughSum (modelCutoff X) (modelUpper X) b ψ v /
                  (modelUpper X : ℂ)‖ ≤ C * modelLog X ^ (-(1 / 5 : ℝ))

end

end LocalUniformity.RoughSpec
