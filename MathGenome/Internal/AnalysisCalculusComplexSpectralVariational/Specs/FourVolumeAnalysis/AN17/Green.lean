import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Order.ProjIcc

noncomputable section
open Set MeasureTheory
namespace FourVolumeAnalysis.AN17

def green (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, min t s * (1 - max t s) * h s

def GreenRegularity : Prop :=
  ∀ h : ℝ → ℝ, ContinuousOn h (Icc 0 1) →
    ContDiffOn ℝ 2 (green h) (Icc 0 1) ∧ green h 0 = 0 ∧ green h 1 = 0 ∧
    ∀ t ∈ Icc (0 : ℝ) 1, -derivWithin (derivWithin (green h) (Icc 0 1)) (Icc 0 1) t = h t

/-- Uniform estimates with any upper bound, in particular the attained maximum of |h|. -/
def GreenEstimates : Prop :=
  ∀ h : ℝ → ℝ, ContinuousOn h (Icc 0 1) →
    ∀ M : ℝ, (∀ s ∈ Icc (0 : ℝ) 1, |h s| ≤ M) →
    (∀ t ∈ Icc (0 : ℝ) 1, |green h t| ≤ M / 8) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, |green h t - green h u| ≤ M * |t - u|

def GreenWeak : Prop :=
  ∀ h : ℝ → ℝ, ContinuousOn h (Icc 0 1) →
    ∀ v : ℝ → ℝ, AbsolutelyContinuousOnInterval v 0 1 → v 0 = 0 → v 1 = 0 →
    (∫ t in (0 : ℝ)..1, h t * v t) =
      ∫ t in (0 : ℝ)..1, derivWithin (green h) (Icc 0 1) t * deriv v t

end FourVolumeAnalysis.AN17
