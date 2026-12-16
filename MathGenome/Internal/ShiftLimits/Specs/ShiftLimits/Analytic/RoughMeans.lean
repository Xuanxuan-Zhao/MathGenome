import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Rough
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Tail
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ArithDefs
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Model

namespace ShiftLimits.RoughMeansSpec

open Filter Set
open LocalUniformity
open LocalUniformity.MaxKernelSpec (abscissa vertical)
open LocalUniformity.ModelSpec (IsChoice IsMaximizer coefficient objective)
open LocalUniformity.RoughSpec (minimumDistance twistedRoughSum)
open LocalUniformity.TailSpec (roughCount smoothTailTerm)

noncomputable section

/-- The squared distance attains its minimum on the closed frequency window. -/
def minimumDistanceAttainedStatement : Prop :=
  ∀ (X R : ℝ) (b : ArithmeticSequence) {q : ℕ} [NeZero q]
    (ψ : DirichletCharacter ℂ q) (v T : ℝ), 0 ≤ T →
    ∃ β ∈ Icc (-T) T,
      minimumDistance X R b ψ v T = roughDistanceSq X R b ψ (v + β) ∧
        ∀ t ∈ Icc (-T) T,
          roughDistanceSq X R b ψ (v + β) ≤ roughDistanceSq X R b ψ (v + t)

/-- The rough Halász estimate, with the endpoint and frequency window of §37.3. -/
def roughHalaszStatement : Prop :=
  ∃ C X₀ : ℝ, 0 < C ∧ 2 ≤ X₀ ∧
    ∀ X ≥ X₀, ∀ b : ArithmeticSequence, OneBounded b →
      (OrdinaryV89.CompletelyMultiplicative b ∨ OrdinaryV89.ZeroOnPositive b) →
      ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q), ψ.IsPrimitive →
        (ψ.conductor : ℝ) ≤ Real.sqrt (modelCutoff X) →
        ∀ Z v T : ℝ, Z ∈ Icc (modelLower X) (modelUpper X) →
          1 ≤ T → T ≤ modelLog X / 2 →
          ‖twistedRoughSum (modelCutoff X) Z b ψ v‖ / Z ≤
            C * (roughDensity (modelCutoff X) *
              Real.exp (-minimumDistance X (modelCutoff X) b ψ v T / 2) +
              1 / T + (Real.log (modelCutoff X) + Real.log (modelLog X)) / modelLog X)

/-- Nonvanishing and the uniform logarithmic evaluation at the model abscissa. -/
def roughLogStatement : Prop :=
  ∃ C X₀ : ℝ, 0 < C ∧ 2 ≤ X₀ ∧
    ∀ X ≥ X₀, ∀ b : ArithmeticSequence, OneBounded b →
      OrdinaryV89.CompletelyMultiplicative b →
      ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q), ψ.IsPrimitive →
        (ψ.conductor : ℝ) ≤ Real.sqrt (modelCutoff X) →
        ∀ v : ℝ,
          let F := roughDirichletSeries (modelCutoff X) b ψ
            (vertical (abscissa (modelUpperLog X)) v)
          F ≠ 0 ∧
            |Real.log ‖F‖ -
              (Real.log (modelUpperLog X * roughDensity (modelCutoff X)) -
                roughDistanceSq X (modelCutoff X) b ψ v)| ≤ C

/-- Stability of the complex rough mean at the centre of a maximizing interval. -/
def roughStabilityStatement : Prop :=
  ∃ C X₀ : ℝ, 0 < C ∧ 2 ≤ X₀ ∧
    ∀ X ≥ X₀, ∀ b : ArithmeticSequence, OneBounded b →
      (OrdinaryV89.CompletelyMultiplicative b ∨ OrdinaryV89.ZeroOnPositive b) →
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

/-- In the central branch, the interval of radius L₊ fits inside the search. -/
def centeredMaximizerStatement : Prop :=
  ∀ᶠ X : ℝ in atTop,
    modelUpperLog X ≤ modelHeight X / 2 ∧
      ∀ (f : ArithmeticSequence) (a : ModelPair),
        IsMaximizer f X a → |a.tau| ≤ modelHeight X / 2 →
          ∀ u : ℝ, |u - a.tau| ≤ modelUpperLog X →
            objective f X a.xi u ≤ objective f X a.xi a.tau

/-- Apply stability to the completed input at any admissible central maximizing pair. -/
def selectedFrequencyStabilityStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
    ∀ (f : ArithmeticSequence) (a : ModelPair),
      OneBounded f → IsMaximizer f X a → |a.tau| ≤ modelHeight X / 2 →
        ∀ Z ∈ Icc (modelLower X) (modelUpper X),
          ‖twistedRoughSum (modelCutoff X) Z (completeExtension f) a.xi.character a.tau /
              (Z : ℂ) -
            twistedRoughSum (modelCutoff X) (modelUpper X) (completeExtension f)
              a.xi.character a.tau / (modelUpper X : ℂ)‖ ≤ C * modelLog X ^ (-(1 / 5 : ℝ))

/-- Uniform error for the inclusive rough count on the model window. -/
def roughCountAsymptoticStatement : Prop :=
  ∀ J : ℝ, 0 < J → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
    ∀ Z ∈ Icc (modelLower X) (modelUpper X),
      |(roughCount (modelCutoff X) Z : ℝ) - roughDensity (modelCutoff X) * Z| ≤
        C * Z * modelLog X ^ (-J)

/-- The smooth tail with weight 2^ω(d)/d above exp((log(log X))^4). -/
def smoothTailStatement : Prop :=
  ∀ J : ℝ, 0 < J → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
    Summable (smoothTailTerm X) ∧
      (∑' d : ℕ, smoothTailTerm X d) ≤ C * modelLog X ^ (-J)

/-- Two-sided Mertens comparison at the model cutoff. -/
def densityScaleStatement : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ X : ℝ in atTop,
    c / Real.log (modelCutoff X) ≤ roughDensity (modelCutoff X) ∧
      roughDensity (modelCutoff X) ≤ C / Real.log (modelCutoff X)

/-- At a central choice, moving the frequency by at most L^(1/50)
can improve the squared distance by only a bounded amount. -/
def minimumDistanceLowerBoundStatement : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop,
    ∀ (f : ArithmeticSequence) (a : ModelPair),
      OneBounded f → OrdinaryV89.Multiplicative f → IsChoice f X a →
      |a.tau| ≤ modelHeight X / 2 →
      roughDistanceSq X (modelCutoff X) f a.xi.character a.tau - K ≤
        minimumDistance X (modelCutoff X) (completeExtension f) a.xi.character a.tau
          (modelLog X ^ (1 / 50 : ℝ))

/-- The uniform bound |c_X| ≤ 1 + o(1) for every model choice. -/
def coefficientSizeStatement : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
    ∀ (f : ArithmeticSequence) (a : ModelPair),
      OneBounded f → (OrdinaryV89.Multiplicative f ∨ OrdinaryV89.ZeroOnPositive f) →
      IsChoice f X a → ‖coefficient f X a‖ ≤ 1 + ε

/-- The coefficient estimate with a uniform vanishing additive error. -/
def coefficientBoundStatement : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
    ∀ (f : ArithmeticSequence) (a : ModelPair),
      OneBounded f → (OrdinaryV89.Multiplicative f ∨ OrdinaryV89.ZeroOnPositive f) →
      IsChoice f X a →
      ‖coefficient f X a‖ ≤
        K * Real.exp (-roughDistanceSq X (modelCutoff X) f a.xi.character a.tau / 2) + ε

/-- A fixed positive coefficient lower bound gives a uniform squared-distance bound. -/
def distanceBoundOfCoefficientStatement : Prop :=
  ∀ η : ℝ, 0 < η → ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop,
    ∀ (f : ArithmeticSequence) (a : ModelPair),
      OneBounded f → (OrdinaryV89.Multiplicative f ∨ OrdinaryV89.ZeroOnPositive f) →
      IsChoice f X a → η ≤ ‖coefficient f X a‖ →
      roughDistanceSq X (modelCutoff X) f a.xi.character a.tau ≤ K

end
end ShiftLimits.RoughMeansSpec
