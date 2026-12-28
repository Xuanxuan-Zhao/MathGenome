import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Real.Sqrt

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Specs.FourVolumeAnalysis.AN02.D02_10

def psi (t : ℝ) : ℝ :=
  if t ∈ Icc (1 : ℝ) 2 then 30 * (t - 1)^2 * (2 - t)^2 else 0

def fiber (p s : ℝ) : ℝ :=
  if p = 0 then 0 else p⁻¹ * psi (s / p^2)

def increment (p s : ℝ) : ℝ := (fiber p s - fiber 0 s) / p

def psi_properties : Prop :=
  ContDiff ℝ 1 psi ∧ (∀ t, 0 ≤ psi t) ∧ (∫ t, psi t) = 1

def fiber_limit : Prop :=
  ∀ s : ℝ, 0 < s →
    (∀ᶠ p in 𝓝 0, fiber p s = 0) ∧
    HasDerivAt (fun p => fiber p s) 0 0 ∧
    Tendsto (fun p => increment p s) (𝓝[≠] 0) (𝓝 0)

def integral_formula : Prop :=
  ∀ p : ℝ, |p| < 1 / Real.sqrt 2 →
    IntegrableOn (fiber p) (Ioo 0 1) ∧ (∫ s in Ioo 0 1, fiber p s) = p ∧
    (p ≠ 0 → (∫ s in Ioo 0 1, |increment p s|) = 1)

def integral_derivative : Prop :=
  HasDerivAt (fun p => ∫ s in Ioo 0 1, fiber p s) 1 0

def no_majorant : Prop :=
  ¬ ∃ b : ℝ → ℝ, IntegrableOn b (Ioo 0 1) ∧
    ∀ᶠ p in 𝓝[≠] 0, ∀ᵐ s ∂volume.restrict (Ioo 0 1), |increment p s| ≤ b s

end Specs.FourVolumeAnalysis.AN02.D02_10
