import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApVariation
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApGroupFlow
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApExpVariation
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApAdjoint

open Set Metric
open scoped Manifold ContDiff Topology
open OrdinaryV89

universe u v w u' v' w'

namespace ShiftLimits.Classical.LieSpec

set_option linter.checkUnivs false

abbrev directionalDerivativeType := ApVectorFieldsSpec.directionalDerivativeExpected
noncomputable abbrev directionalDerivativeValue : directionalDerivativeType.{u, v} :=
  ApVectorFieldsSpec.directionalDerivative

abbrev bracketInCoordinates := ApVectorFieldsSpec.bracketInCoordinatesExpected.{u, v}
abbrev commutator := ApVectorFieldsSpec.commutatorExpected.{u, v}
abbrev bracketNaturality := ApVectorFieldsSpec.bracketNaturalityExpected.{u, v, w, u', v', w'}
abbrev jacobi := ApVectorFieldsSpec.jacobiExpected.{u, v, w}

abbrev leftTrivializationType := ApVectorFieldsSpec.leftTrivializationExpected
noncomputable abbrev leftTrivializationValue : leftTrivializationType.{u, v, w} :=
  ApVectorFieldsSpec.leftTrivialization

abbrev invariantBracket := ApVectorFieldsSpec.invariantBracketExpected.{u, v, w}

abbrev leftVelocityType := ApMaurerCartanSpec.leftVelocityExpected
noncomputable abbrev leftVelocityValue : leftVelocityType.{u, v} :=
  ApMaurerCartanSpec.leftVelocity

/-- The tangent vector of a surface is reconstructed in the left-translated basis. -/
def velocityInFrame : Prop :=
  ∀ {E G ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [Fintype ι] (e : Module.Basis ι ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    (z : ℝ × ℝ → G) (p v : ℝ × ℝ),
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) z p v =
      ∑ i, e.repr (ApMaurerCartanSpec.leftVelocity z v p) i •
        mulInvariantVectorField (e i) (z p)

/-- The derivatives of left-trivialized velocities exist in every parameter direction. -/
def surfaceVelocityDifferentiable : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (z : ℝ × ℝ → G) (p v : ℝ × ℝ), ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ z p →
    DifferentiableAt ℝ (ApMaurerCartanSpec.leftVelocity (E := E) z v) p

abbrev surfaceIdentity := ApMaurerCartanSpec.surfaceIdentityExpected.{u, v, w}
abbrev picardIteration := ApPicard.statement
abbrev smoothIntegralSolution := ApVariation.statement

/-- A common time interval for the local differential equation and its parameter
variation. The two partial derivatives appear as the restrictions of the total derivative. -/
def smoothLocalODE : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Set (E × ℝ)) (W : Set ℝ) (f : E × ℝ → E) (x₀ : ℝ → E) (u₀ : ℝ) (K : Set E),
    IsOpen V → (x₀ u₀, u₀) ∈ V → ContDiffOn ℝ ∞ f V →
    IsOpen W → u₀ ∈ W → ContDiffOn ℝ ∞ x₀ W → x₀ u₀ ∈ interior K →
    ∃ r ρ T : ℝ, 0 < r ∧ 0 < ρ ∧ 0 < T ∧
      let B := closedBall (x₀ u₀) r
      let U := ball u₀ ρ
      let I := Icc (-T) T
      let J := Ioo (-T) T
      B ⊆ K ∧ B ×ˢ U ⊆ V ∧ U ⊆ W ∧
      ∃ x : ℝ → ℝ → E,
        ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ x p.1 p.2) (U ×ˢ I) ∧
        (∃ L : NNReal, ∀ u ∈ U, ∀ v ∈ U, ∀ t ∈ I,
          dist (x u t) (x v t) ≤ (L : ℝ) * dist u v) ∧
        ∀ u ∈ U, MapsTo (x u) I B ∧ x u 0 = x₀ u ∧
          (∀ t ∈ I, x u t = x₀ u + ∫ v in (0 : ℝ)..t, f (x u v, u)) ∧
          (∀ t ∈ J, HasDerivAt (x u) (f (x u t, u)) t) ∧
          (∀ y : ℝ → E, ContinuousOn y I → MapsTo y I B → y 0 = x₀ u →
            (∀ t ∈ J, HasDerivAt y (f (y t, u)) t) → EqOn y (x u) I) ∧
          (∀ y : ℝ → E, ContinuousOn y I → MapsTo y I B →
            (∀ t ∈ I, y t = x₀ u + ∫ v in (0 : ℝ)..t, f (y v, u)) → EqOn y (x u) I) ∧
          (∀ y : ℝ → E, y 0 = x₀ u →
            (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt y (f (y t, u)) t) → y =ᶠ[𝓝 (0 : ℝ)] x u) ∧
          let w : ℝ → E := fun t ↦ deriv (fun a ↦ x a t) u
          w 0 = deriv x₀ u ∧
          ∀ t ∈ J, HasDerivAt w
            (fderiv ℝ (fun y ↦ f (y, u)) (x u t) (w t) +
              deriv (fun a ↦ f (x u t, a)) u) t

abbrev globalFlow := ApGroupFlowSpec.globalFlowExpected.{u, v}
abbrev nilpotentFlow := ApGroupFlowSpec.nilpotentFlowExpected.{u, v}
abbrev timeVelocity := ApExpVariationSpec.timeVelocityExpected.{u, v}
abbrev initialParameterVelocity := ApExpVariationSpec.initialParameterVelocityExpected.{u, v}
abbrev exponentialVariationODE := ApExpVariationSpec.variationODEExpected.{u, v}
abbrev exponentialVariationSeries := ApExpVariationSpec.variationSeriesExpected.{u, v}
abbrev exponentialVariationIntegral := ApExpVariationSpec.variationIntegralExpected.{u, v}

abbrev exponentialVariationAtOne := ApExpVariationSpec.timeOneExpected.{u, v}
abbrev logarithmicDerivative := ApExpVariationSpec.logarithmicDerivativeExpected.{u, v}

abbrev adjointCurveType := ApAdjointSpec.adjointCurveExpected
noncomputable abbrev adjointCurveValue : adjointCurveType.{u, v} := ApAdjointSpec.adjointCurve

abbrev adjointCurveAdd := ApAdjointSpec.addExpected.{u, v}
abbrev adjointCurveDerivative := ApAdjointSpec.derivativeExpected.{u, v}
abbrev adjointCurveExponential := ApAdjointSpec.exponentialExpected.{u, v}
abbrev adjointCurveFiniteExponential := ApAdjointSpec.finiteExponentialExpected.{u, v}
abbrev exponentialConjugation := ApAdjointSpec.conjugationExpected.{u, v}

end ShiftLimits.Classical.LieSpec
