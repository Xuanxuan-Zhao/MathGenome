import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

open Set
open scoped Topology ContDiff

namespace Specs.FourVolumeAnalysis.AN02

/-- AN02-D01-02. The higher regularity hypothesis only needs to hold
on the selected product, for the same solution at every order. -/
def implicit_function : Prop :=
  ∀ {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (H : P × X → Y) (p₀ : P) (b : X) (Ω : Set (P × X)),
    Ω ∈ 𝓝 (p₀, b) → ContDiffOn ℝ 1 H Ω → H (p₀, b) = 0 →
    ((fderiv ℝ H (p₀, b)).comp (ContinuousLinearMap.inr ℝ P X)).IsInvertible →
    ∃ (W : Set P) (V : Set X) (φ : P → X),
      IsOpen W ∧ IsOpen V ∧ p₀ ∈ W ∧ b ∈ V ∧ W ×ˢ V ⊆ Ω ∧
      φ p₀ = b ∧ MapsTo φ W V ∧ ContDiffOn ℝ 1 φ W ∧
      (∀ p ∈ W, ∀ x ∈ V, H (p, x) = 0 ↔ x = φ p) ∧
      (∀ p ∈ W,
        ((fderiv ℝ H (p, φ p)).comp (ContinuousLinearMap.inr ℝ P X)).IsInvertible ∧
        fderiv ℝ φ p =
          (-((fderiv ℝ H (p, φ p)).comp (ContinuousLinearMap.inr ℝ P X)).inverse).comp
            ((fderiv ℝ H (p, φ p)).comp (ContinuousLinearMap.inl ℝ P X))) ∧
      (∀ k : WithTop ℕ∞, ContDiffOn ℝ k H (W ×ˢ V) → ContDiffOn ℝ k φ W)

end Specs.FourVolumeAnalysis.AN02
