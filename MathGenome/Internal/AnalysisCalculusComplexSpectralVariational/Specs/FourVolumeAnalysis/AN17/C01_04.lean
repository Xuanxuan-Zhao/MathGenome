import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.PenalizedMinimum
import Mathlib.Topology.Algebra.Order.Field

universe u
namespace FourVolumeAnalysis.AN17.Specs
open Filter
open scoped Topology

/-- AN17-C01-04. Values of the minimizer family outside positive parameters
are unrestricted and do not affect the right-hand limit. -/
def quadraticPenaltySelection : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : H → WithTop ℝ), Proper J → IsConvex J → IsLowerSemicontinuous J →
    let S := {x : H | ∀ y, J x ≤ J y}
    S.Nonempty → ∀ z : H,
    let F := fun (ε : ℝ) (x : H) => J x + ((ε / 2 * ‖x - z‖ ^ 2 : ℝ) : WithTop ℝ)
    let nearest := fun p : H => p ∈ S ∧ ∀ v ∈ S, ‖p - z‖ ≤ ‖v - z‖
    (∀ ε : ℝ, 0 < ε → ∃! x : H, ∀ y, F ε x ≤ F ε y) ∧
    (∃! p : H, nearest p) ∧
    ∀ p : H, nearest p → ∀ a : ℝ → H, (∀ ε : ℝ, 0 < ε → ∀ y, F ε (a ε) ≤ F ε y) →
      Tendsto a (𝓝[>] (0 : ℝ)) (𝓝 p)

end FourVolumeAnalysis.AN17.Specs
