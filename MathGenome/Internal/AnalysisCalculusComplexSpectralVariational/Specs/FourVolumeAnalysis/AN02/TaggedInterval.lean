import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Set Finset

namespace Specs.FourVolumeAnalysis.AN02

/-- Only the first n+1 nodes and n tags matter. Bounding every cell width
is the mesh condition. Repeated nodes are harmless. -/
def taggedIntervalLimit : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {a b : ℝ} (_hab : a < b) (v : ℝ → F) (_hv : ContinuousOn v (Icc a b))
    (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (n : ℕ) (p tag : ℕ → ℝ), p 0 = a → p n = b → MonotoneOn p (Set.Iic n) →
      (∀ i < n, p (i+1) - p i < δ) →
      (∀ i < n, tag i ∈ Icc (p i) (p (i+1))) →
      ‖(∑ i ∈ range n, (p (i+1) - p i) • v (tag i)) - (∫ x in a..b, v x)‖ < ε ∧
      (∑ i ∈ range n, ‖∫ x in p i..p (i+1), v (tag i) - v x‖) < ε

end Specs.FourVolumeAnalysis.AN02
