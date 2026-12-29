import Mathlib.Analysis.Calculus.ContDiff.Basic

/-- A normalized first integral. The tangent equation makes the label constant
along solution graphs and the vertical-line condition fixes its initial value. -/
def Specs.FourVolumes.EQ01.curveLabels : Prop :=
  ∀ (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ), ContDiffAt ℝ 2 f p →
    ∃ r : ℝ × ℝ → ℝ, ∀ᶠ q in nhds p,
      ContDiffAt ℝ 2 r q ∧
      (q.1 = p.1 → r q = q.2) ∧
      0 < fderiv ℝ r q (0, 1) ∧
      fderiv ℝ r q (1, f q) = 0
