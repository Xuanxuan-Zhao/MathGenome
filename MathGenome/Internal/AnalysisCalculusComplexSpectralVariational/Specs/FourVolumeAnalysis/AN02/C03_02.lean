import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.D01_02
import Mathlib.Analysis.InnerProductSpace.PiL2

open Set
open scoped ContDiff

namespace Specs.FourVolumeAnalysis.AN02

local notation "E" n:max => EuclideanSpace ℝ (Fin n)

/-- Uniqueness on A holds even among arbitrary B-valued solutions. -/
def implicit_function_finite_dimensional : Prop :=
  ∀ {p q : ℕ} {r : WithTop ℕ∞}, 1 ≤ r →
    ∀ (G : E p × E q → E q) (W : Set (E p × E q)) (a : E p) (b c : E q),
    IsOpen W → (a, b) ∈ W → ContDiffOn ℝ r G W → G (a, b) = c →
    Function.Bijective ((fderiv ℝ G (a, b)).comp (ContinuousLinearMap.inr ℝ (E p) (E q))) →
    ∃ (A : Set (E p)) (B : Set (E q)) (φ : E p → E q),
      IsOpen A ∧ IsOpen B ∧ a ∈ A ∧ b ∈ B ∧ A ×ˢ B ⊆ W ∧
      φ a = b ∧ MapsTo φ A B ∧ ContDiffOn ℝ r φ A ∧
      (∀ x ∈ A, ∀ y ∈ B, G (x, y) = c ↔ y = φ x) ∧
      (∀ ψ : E p → E q, MapsTo ψ A B → (∀ x ∈ A, G (x, ψ x) = c) → EqOn ψ φ A) ∧
      (∀ x ∈ A,
        ((fderiv ℝ G (x, φ x)).comp (ContinuousLinearMap.inr ℝ (E p) (E q))).IsInvertible ∧
        fderiv ℝ φ x =
          (-((fderiv ℝ G (x, φ x)).comp (ContinuousLinearMap.inr ℝ (E p) (E q))).inverse).comp
            ((fderiv ℝ G (x, φ x)).comp (ContinuousLinearMap.inl ℝ (E p) (E q))))

end Specs.FourVolumeAnalysis.AN02
