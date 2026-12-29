import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.SpatialCompact

noncomputable section
namespace FourVolumes.EQ01.PotentialMinimum.Spec
open Spatial.Spec MeasureTheory
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 1024

def Problem {V X Y : Type}
    [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (f : V → ℝ) (g : V → MeasureTheory.Lp Y 2 μ)
    (i : V → MeasureTheory.Lp ℝ 2 μ) (G : ℝ → ℝ) : Prop :=
    let J := fun v => ‖g v‖^2 / 2 + (∫ x, G (i v x) ∂μ) - f v
    (∀ v, Integrable (fun x => G (i v x)) μ) ∧
    (∃ u, ∀ v, J u ≤ J v) ∧
    ∀ u, (∀ v, J u ≤ J v) →
      ∀ z, (∫ x, inner ℝ (g u x) (g z x) + deriv G (i u x) * i z x ∂μ) = f z

def Minimum : Prop :=
  ∀ (m : ℕ) (Ω : Domain (m+1)), P201.IsBoundedLipschitzOpen Ω →
  ∀ (f : H10 ℝ Ω →L[ℝ] ℝ) (G : ℝ → ℝ), ContDiff ℝ 1 G →
    (∃ b : ℝ, ∀ s, b ≤ G s) →
    (∃ C : ℝ, ∀ s, |deriv G s| ≤ C * (1 + |s|)) →
    Problem (V := H10 ℝ Ω) (μ := domainMeasure Ω) f (fun v => P201.hGradient v.val) (P201.hZeroUnderlying (𝕜 := ℝ) Ω) G
end FourVolumes.EQ01.PotentialMinimum.Spec
