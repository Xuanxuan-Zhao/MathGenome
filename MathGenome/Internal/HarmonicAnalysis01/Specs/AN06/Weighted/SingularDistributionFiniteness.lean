import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Geometry.Dyadic
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.SingularIntegrals.Kernels
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Weighted.OpenProperty
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

open MeasureTheory Set Filter
open scoped ContDiff ENNReal NNReal Topology

namespace Specs.AN06.Weighted

open Specs.AN06.Geometry Specs.AN06.SingularIntegrals

/-- The power of the initial operator output is locally integrable and has
vanishing dyadic ancestor averages. Its tail, ball masses, and dyadic maximal
function have the decay or growth dictated by the kernel size estimate. -/
def SingularPowerEstimates : Prop :=
  ∀ {d : ℕ}, 0 < d →
    ∀ (T : Operator d) (K : Kernel d) (α : ℝ) (A : ℝ≥0),
    StandardKernel T K α A →
    ∀ (G : DyadicGridData d), IsDyadicGridValue G →
    ∀ (f : Point d → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
      (δ : ℝ), 0 < δ → δ < 1 →
    let h2 : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hc
    let g : Point d → ℝ := fun x => ‖T (h2.toLp f) x‖ ^ δ
    MemLp g (ENNReal.ofReal (2 / δ)) volume ∧
    LocallyIntegrable g volume ∧
    (∀ q : G.Index, Tendsto
      (fun n : ℕ => dyadicAverageValue g (G.cube (dyadicAncestorValue G q n)))
      atTop (𝓝 0)) ∧
    ∃ (R C : ℝ), 1 ≤ R ∧ 0 < C ∧
      (∀ᵐ x ∂volume, R ≤ ‖x‖ → g x ≤ C * ‖x‖ ^ (-(d : ℝ) * δ)) ∧
      (∀ r ≥ R, (∫ x in Metric.closedBall (0 : Point d) r, g x) ≤
        C * r ^ ((d : ℝ) * (1 - δ))) ∧
      (∀ x : Point d, R ≤ ‖x‖ → dyadicMaximalValue G g x ≤
        ENNReal.ofReal (C * ‖x‖ ^ (-(d : ℝ) * δ)))

/-- The weighted strict levels are finite at all positive thresholds. The
open-property exponent controls the small thresholds and gives the truncated
distribution integral required at exponent (p/delta). -/
def SingularWeightedDistributionFiniteness : Prop :=
  ∀ {d : ℕ}, 0 < d →
    ∀ (T : Operator d) (K : Kernel d) (α : ℝ) (A : ℝ≥0),
    StandardKernel T K α A →
    ∀ (G : DyadicGridData d), IsDyadicGridValue G →
    ∀ (f : Point d → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
      (δ : ℝ), 0 < δ → δ < 1 →
    ∀ (p : ℝ) (w : Point d → ℝ), 1 < p → isApValue p w →
    let h2 : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hc
    let g : Point d → ℝ := fun x => ‖T (h2.toLp f) x‖ ^ δ
    let D : ℝ → ℝ≥0∞ := fun t =>
      weightMeasureValue w {x | ENNReal.ofReal t < dyadicMaximalValue G g x}
    (∀ t > 0, D t < ⊤) ∧
    (∀ L > 0, (∫⁻ t in Ioo 0 L, ENNReal.ofReal (t ^ (p / δ - 1)) * D t) < ⊤) ∧
    ∃ (q R C t₀ B : ℝ), 1 < q ∧ q < p ∧ isApValue q w ∧
      1 ≤ R ∧ 0 < C ∧ 0 < t₀ ∧ 0 < B ∧
      (∀ r ≥ R, weightMeasureValue w (Metric.closedBall (0 : Point d) r) ≤
        ENNReal.ofReal (C * r ^ ((d : ℝ) * q))) ∧
      (∀ t > 0, t ≤ t₀ → D t ≤ ENNReal.ofReal (B * t ^ (-(q / δ))))

end Specs.AN06.Weighted
