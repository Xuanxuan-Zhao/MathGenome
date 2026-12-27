import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.Radon
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C03_03
import Mathlib.Analysis.Normed.Operator.Basic

open MeasureTheory Set
open scoped ZeroAtInfty
open D11.Ch18
universe u
namespace Specs.JointAnalysis.AN03.FiniteRadonDual
open Specs.JointAnalysis.AN03.C03_03

local instance {X : Type u} [TopologicalSpace X] : MeasurableSpace X := borel X

def real_duality : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X],
    ∃ T : SignedMeasure X →ₗ[ℝ] (C₀(X, ℝ) →L[ℝ] ℝ),
      (∀ (ν : SignedMeasure X) (f : C₀(X, ℝ)),
        ∃ hf : signedIntegrable_value ν (f : X → ℝ),
          T ν f = signedIntegral_value ν f hf) ∧
      (∀ ν, isRadon ν.variation → ‖T ν‖ = (ν.variation univ).toReal) ∧
      (∀ L : C₀(X, ℝ) →L[ℝ] ℝ,
        ∃! ν : SignedMeasure X, isRadon ν.variation ∧ T ν = L)

def complex_duality : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X],
    ∃ T : ComplexMeasure X →ₗ[ℂ] (C₀(X, ℂ) →L[ℂ] ℂ),
      (∀ (ν : ComplexMeasure X) (f : C₀(X, ℂ)),
        ∃ hf : complexIntegrable_value ν (f : X → ℂ),
          T ν f = complexIntegral_value ν f hf) ∧
      (∀ ν, isRadon ν.variation → ‖T ν‖ = (ν.variation univ).toReal) ∧
      (∀ L : C₀(X, ℂ) →L[ℂ] ℂ,
        ∃! ν : ComplexMeasure X, isRadon ν.variation ∧ T ν = L)

end Specs.JointAnalysis.AN03.FiniteRadonDual
