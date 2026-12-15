import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ExpDerivative
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Operator.Banach

open scoped Manifold ContDiff

namespace OrdinaryV89.ApAdjointSpec

open LocalUniformity

universe u v

variable (N : NilpotentLieGroup.{u, v})

/-- The derivative at the identity of conjugation by the radial exponential. -/
noncomputable def adjointCurve (X : N.Algebra) (t : ℝ) : N.Model →L[ℝ] N.Model :=
  mfderiv 𝓘(ℝ, N.Model) 𝓘(ℝ, N.Model)
    (fun g : N.G ↦ N.exp (t • X) * g * (N.exp (t • X))⁻¹) 1

def adjointCurveExpected := type_of% @adjointCurve.{u, v}

/-- The continuous endomorphism corresponding to the Lie algebra adjoint. -/
noncomputable def infinitesimalAdjoint (X : N.Algebra) : N.Model →L[ℝ] N.Model :=
  LinearMap.toContinuousLinearMap (show N.Model →ₗ[ℝ] N.Model from LieAlgebra.ad ℝ N.Algebra X)

def addExpected : Prop :=
  ∀ (N : NilpotentLieGroup.{u, v}) (X : N.Algebra) (t h : ℝ),
    adjointCurve N X (t + h) = (adjointCurve N X t).comp (adjointCurve N X h)

def derivativeExpected : Prop :=
  ∀ (N : NilpotentLieGroup.{u, v}) (X : N.Algebra),
    HasDerivAt (adjointCurve N X) (infinitesimalAdjoint N X) 0

def finiteExponentialExpected : Prop :=
  ∀ (N : NilpotentLieGroup.{u, v}) (s : ℕ), N.lowerCentral (s + 1) = ⊥ →
    ∀ (X : N.Algebra) (t : ℝ), adjointCurve N X t =
      ∑ j ∈ Finset.range s, (1 / (j.factorial : ℝ)) •
        (t • infinitesimalAdjoint N X) ^ j

def exponentialExpected : Prop :=
  ∀ (N : NilpotentLieGroup.{u, v}) (X : N.Algebra) (t : ℝ),
    adjointCurve N X t = NormedSpace.exp (t • infinitesimalAdjoint N X)

def conjugationExpected : Prop :=
  ∀ (N : NilpotentLieGroup.{u, v}) (X Y : N.Algebra) (t : ℝ),
    N.exp (t • X) * N.exp Y * N.exp ((-t) • X) = N.exp (adjointCurve N X t Y)

end OrdinaryV89.ApAdjointSpec
