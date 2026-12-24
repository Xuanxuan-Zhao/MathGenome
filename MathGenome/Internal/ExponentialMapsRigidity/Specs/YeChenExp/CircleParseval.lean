import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Base
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Fourier.AddCircle

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Specs.YeChenExp.CircleParseval

/-- The Taylor coefficients of a holomorphic function at the center of the disk. -/
def coeff (g : ℂ → ℂ) (n : ℕ) : ℂ :=
  (n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0

/-- The trace at radius `r`, in the angular parameter of period `2π`. -/
def trace (g : ℂ → ℂ) (r : ℝ) (t : ℝ) : ℂ :=
  g ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))

theorem two_pi_pos : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos

def taylorSeries_type : Prop :=
  ∀ (g : ℂ → ℂ), D12Complex.HolomorphicOn Base.unitDisk g →
    ∀ (r : ℝ), 0 ≤ r → r < 1 →
      TendstoUniformlyOn
        (fun N z => ∑ n ∈ Finset.range N, coeff g n * z ^ n)
        g atTop (Metric.closedBall (0 : ℂ) r) ∧
      TendstoUniformlyOn
        (fun N z => ∑ n ∈ Finset.range N, (n + 1 : ℂ) * coeff g (n + 1) * z ^ n)
        (deriv g) atTop (Metric.closedBall (0 : ℂ) r)

def circleFourierCoeff_type : Prop :=
  ∀ (g : ℂ → ℂ), D12Complex.HolomorphicOn Base.unitDisk g →
    ∀ (r : ℝ), 0 ≤ r → r < 1 → ∀ k : ℤ,
      fourierCoeffOn two_pi_pos (trace g r) k =
        if 0 ≤ k then coeff g k.toNat * (r : ℂ) ^ k.toNat else 0

def circleParseval_type : Prop :=
  ∀ (g : ℂ → ℂ), D12Complex.HolomorphicOn Base.unitDisk g →
    ∀ (r : ℝ), 0 ≤ r → r < 1 →
      HasSum (fun n : ℕ => ‖coeff g n‖ ^ 2 * r ^ (2 * n))
        ((2 * Real.pi)⁻¹ * ∫ t in 0..2 * Real.pi, ‖trace g r t‖ ^ 2)

end Specs.YeChenExp.CircleParseval
