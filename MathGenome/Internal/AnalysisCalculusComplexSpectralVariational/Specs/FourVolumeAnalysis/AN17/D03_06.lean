import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory Filter Topology
universe u

/-- AN17-D03-06. The L¹ norm is written as the integral of the absolute error. -/
def Specs.FourVolumeAnalysis.AN17.brezisLieb : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) (q : ℝ), 1 < q →
  ∀ (f : ℕ → X → ℝ) (z : X → ℝ),
    (∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (z x))) →
    (∀ n, MemLp (f n) (ENNReal.ofReal q) μ) →
    (∃ B : ℝ, ∀ n, eLpNorm (f n) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal B) →
    let g := fun n x => abs (|f n x| ^ q - |f n x - z x| ^ q - |z x| ^ q)
    (∀ n, Integrable (g n) μ) ∧ Tendsto (fun n => ∫ x, g n x ∂μ) atTop (𝓝 0)
