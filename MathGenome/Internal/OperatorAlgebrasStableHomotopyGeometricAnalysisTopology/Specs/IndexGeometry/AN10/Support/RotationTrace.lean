import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.RotationPresentation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C03.States
import Mathlib.MeasureTheory.Measure.Haar.Basic

noncomputable section
namespace IndexGeometry.AN10.Rotation.Spec
open MeasureTheory Covariance.Spec FullNorm.Spec C03.States.Spec
universe u
local instance : MeasurableSpace Circle := borel Circle
local instance : BorelSpace Circle := ⟨rfl⟩

def rotationTrace : Prop :=
  ∀ θ : ℝ, Irrational θ →
    ∀ (α : System A G) (h : Haar.Spec.LeftHaar counting), Rotates (phase θ) α →
    ∀ {B : Type u} [CStarAlgebra B] (j : D →ₗ[ℂ] B), IsFull α counting h j →
    ∃ (μ : Measure Circle) (_ : μ.IsHaarMeasure) (_ : IsProbabilityMeasure μ)
      (E : B →L[ℂ] A) (τ : B →L[ℂ] ℂ),
      (∀ f, E (j f) = f 1) ∧ (∀ x, τ x = ∫ z, E x z ∂μ) ∧
      IsState B τ ∧ IsFaithful B τ ∧ (∀ x y, τ (x*y) = τ (y*x)) ∧
      ∀ σ : B →L[ℂ] ℂ, IsState B σ → (∀ x y, σ (x*y) = σ (y*x)) → σ = τ
end IndexGeometry.AN10.Rotation.Spec
