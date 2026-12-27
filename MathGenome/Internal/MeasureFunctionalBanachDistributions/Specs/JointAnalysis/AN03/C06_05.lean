import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.FiniteRadonDual
import MathGenome.Internal.RealAnalysis.Specs.D11.Ch19.PositiveRieszMarkov
import MathGenome.Internal.RealAnalysis.Specs.D11.Ch19.FinitePositiveCzero

open MeasureTheory Set D11.Ch18
open scoped CompactlySupported ZeroAtInfty
open Specs.D11.Ch19.PositiveRieszMarkov (Represents)
open Specs.JointAnalysis.AN03.C03_03

universe u
namespace Specs.JointAnalysis.AN03.C06_05

local instance {X : Type u} [TopologicalSpace X] : MeasurableSpace X := borel X

def representation : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    (I : C_c(X, ℝ) →ₗ[ℝ] ℝ), (∀ f : C_c(X, ℝ), (∀ x, 0 ≤ f x) → 0 ≤ I f) →
    ∃! μ : Measure X, Represents I μ

def extension : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    (I : C_c(X, ℝ) →ₗ[ℝ] ℝ) (μ : Measure X), Represents I μ →
    let extendsI := fun L : C₀(X, ℝ) →L[ℝ] ℝ => ∀ f : C_c(X, ℝ), L (f : C₀(X, ℝ)) = I f
    ((∃ L, extendsI L) ↔ μ univ < ⊤) ∧
    (∀ L M, extendsI L → extendsI M → L = M) ∧
    (∀ L, extendsI L → ‖L‖ = (μ univ).toReal ∧
      (∀ f : C₀(X, ℝ), (∀ x, 0 ≤ f x) → 0 ≤ L f) ∧
      ∀ f : C₀(X, ℝ), Integrable f μ ∧ L f = ∫ x, f x ∂μ)

def signed_pairing : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X],
    ∃ T : {ν : SignedMeasure X // isRadon ν.variation} → (C₀(X, ℝ) →L[ℝ] ℝ),
      Function.Bijective T ∧
      (∀ ν, ‖T ν‖ = (ν.val.variation univ).toReal) ∧
      ∀ (ν : SignedMeasure X) (h : isRadon ν.variation)
        (f : C₀(X, ℝ)), ∃ hf : signedIntegrable_value ν (f : X → ℝ),
        T ⟨ν, h⟩ f = signedIntegral_value ν (f : X → ℝ) hf

def complex_pairing : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X],
    ∃ T : {ν : ComplexMeasure X // isRadon ν.variation} → (C₀(X, ℂ) →L[ℂ] ℂ),
      Function.Bijective T ∧
      (∀ ν, ‖T ν‖ = (ν.val.variation univ).toReal) ∧
      ∀ (ν : ComplexMeasure X) (h : isRadon ν.variation)
        (f : C₀(X, ℂ)), ∃ hf : complexIntegrable_value ν (f : X → ℂ),
        T ⟨ν, h⟩ f = complexIntegral_value ν (f : X → ℂ) hf

end Specs.JointAnalysis.AN03.C06_05
