import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApMaurerCartan
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ExpDerivative
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open scoped Manifold ContDiff
open LocalUniformity

namespace OrdinaryV89.ApExpVariationSpec

noncomputable section

universe u v

/-- The surface obtained by varying the initial velocity of the exponential flow. -/
def surface (N : NilpotentLieGroup) (X V : N.Algebra) (p : ℝ × ℝ) : N.G :=
  N.exp (p.1 • (X + p.2 • V))

def timeVelocity (N : NilpotentLieGroup) (X V : N.Algebra) (p : ℝ × ℝ) : N.Algebra :=
  ApMaurerCartanSpec.leftVelocity (surface N X V) (1, 0) p

def parameterVelocity (N : NilpotentLieGroup) (X V : N.Algebra) (p : ℝ × ℝ) : N.Algebra :=
  ApMaurerCartanSpec.leftVelocity (surface N X V) (0, 1) p

/-- The adjoint as an element of the normed algebra of continuous endomorphisms. -/
def adjointOperator (N : NilpotentLieGroup) (X : N.Algebra) : N.Model →L[ℝ] N.Model :=
  LinearMap.toContinuousLinearMap
    (show N.Model →ₗ[ℝ] N.Model from LieAlgebra.ad ℝ N.Algebra X)

def timeVelocityExpected : Prop :=
  ∀ (N : NilpotentLieGroup.{u, v}) (X V : N.Algebra) (t w : ℝ),
    timeVelocity N X V (t, w) = X + w • V

def initialParameterVelocityExpected : Prop :=
  ∀ (N : NilpotentLieGroup.{u, v}) (X V : N.Algebra) (w : ℝ),
    parameterVelocity N X V (0, w) = 0

def variationODEExpected : Prop :=
  ∀ (N : NilpotentLieGroup.{u, v}) (X V : N.Algebra) (t : ℝ),
    HasDerivAt (fun r : ℝ ↦ parameterVelocity N X V (r, 0))
      (V - ⁅X, parameterVelocity N X V (t, 0)⁆) t

def variationSeriesExpected : Prop :=
  ∀ (N : NilpotentLieGroup.{u, v}) (s : ℕ), N.lowerCentral (s + 1) = ⊥ →
    ∀ (X V : N.Algebra) (t : ℝ), parameterVelocity N X V (t, 0) =
      ∑ j ∈ Finset.range s,
        ((-1 : ℝ) ^ j * t ^ (j + 1) / ((j + 1).factorial : ℝ)) •
          ((LieAlgebra.ad ℝ N.Algebra X) ^ j) V

def variationIntegralExpected : Prop :=
  ∀ (N : NilpotentLieGroup.{u, v}) (X V : N.Algebra) (t : ℝ),
    parameterVelocity N X V (t, 0) =
      ∫ r in (0 : ℝ)..t, (NormedSpace.exp ((-(t - r)) • adjointOperator N X)) V

def timeOneExpected : Prop :=
  ∀ (N : NilpotentLieGroup.{u, v}) (X V : N.Algebra),
    parameterVelocity N X V (1, 0) =
      ApVectorFieldsSpec.leftTrivialization (N.exp X)
        (mfderiv 𝓘(ℝ, N.Model) 𝓘(ℝ, N.Model) (fun Y : N.Model ↦ N.exp Y) (X : N.Model) V)

/-- The time-one formula for the left-trivialized derivative of the selected exponential. -/
def logarithmicDerivativeExpected : Prop :=
  ∀ (N : NilpotentLieGroup.{u, v}) (s : ℕ), N.lowerCentral (s + 1) = ⊥ →
    ∀ X V : N.Algebra,
      ApVectorFieldsSpec.leftTrivialization (N.exp X)
        (mfderiv 𝓘(ℝ, N.Model) 𝓘(ℝ, N.Model) (fun Y : N.Model ↦ N.exp Y) (X : N.Model) V) =
        ∑ j ∈ Finset.range s,
          ((-1 : ℝ) ^ j / ((j + 1).factorial : ℝ)) •
            ((LieAlgebra.ad ℝ N.Algebra X) ^ j) V

end

end OrdinaryV89.ApExpVariationSpec
