import MathGenome.SingleVariableAnalysis.NumericalSeries
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

open Filter SingleVariableAnalysis
open scoped Topology ENNReal

namespace Specs.FourVolumes.AN01

-- At n = 0 the formal derivative term is zero.
def positiveEndpointDerivative : Prop :=
  ∀ (a : ℕ → ℝ) (R : ℝ), 0 < R → (∀ n, 0 ≤ a n) →
    RealSeriesConverges (fun n => a n * R ^ n) →
    let F := fun x : ℝ => ∑' n, a n * x ^ n
    let d := fun n : ℕ => n * a n * R ^ (n - 1)
    let q := fun x : ℝ => (F R - F x) / (R - x)
    Tendsto (fun x => ENNReal.ofReal (q x)) (𝓝[<] R) (𝓝 (∑' n, ENNReal.ofReal (d n))) ∧
    ((∃ L, HasDerivWithinAt F L (Set.Iic R) R) ↔ RealSeriesConverges d) ∧
    (∀ L, RealSeriesHasSum d L → HasDerivWithinAt F L (Set.Iic R) R) ∧
    (¬ RealSeriesConverges d → Tendsto q (𝓝[<] R) atTop)

end Specs.FourVolumes.AN01
