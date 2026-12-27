import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.Tests
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
open TopologicalSpace MeasureTheory P102.U4
open scoped ContDiff RealInnerProductSpace
namespace JointAnalysis.AN11.Expected

def phaseDecay : Prop :=
  ∀ {d m : ℕ} (U : Opens (Space d)) (F : Space d → Space m),
  ContDiffOn ℝ ∞ F U → ∀ (K : Compacts (Space d)), (K : Set (Space d)) ⊆ U →
  ∀ c : ℝ, 0 < c → ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
  ∀ (b : FixedSupport d ℂ K) (η : Space m) (ξ : Space d),
  (∀ x ∈ K, c * (‖η‖ + ‖ξ‖) ≤ ‖(fderiv ℝ F x).adjoint η - ξ‖) →
  ‖∫ x, Complex.exp (2 * Real.pi * Complex.I * ↑(⟪F x, η⟫ - ⟪x, ξ⟫ : ℝ)) * b x‖ ≤
    C * coordinateSupSeminorm ℂ K N b * ((1 + ‖η‖ + ‖ξ‖) ^ N)⁻¹

end JointAnalysis.AN11.Expected
