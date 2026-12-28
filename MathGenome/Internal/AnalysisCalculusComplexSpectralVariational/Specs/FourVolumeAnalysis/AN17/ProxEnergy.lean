import Mathlib.Topology.Order.WithTop
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D04_01

open Filter Topology
namespace FourVolumeAnalysis.AN17
universe u

/-- Proposition 9.2, estimates at an arbitrary minimizer, allowing infinite initial energy. -/
def Specs.proximal_energy : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → WithTop ℝ), Proper f → IsConvex f → IsLowerSemicontinuous f →
    ∀ μ : ℝ, 0 < μ → ∀ x : ℕ → H, (∀ n, x (n+1) = proximalMap f μ (x n)) →
    ∀ s : H, (∀ y, f s ≤ f y) →
      proximalMap f μ s = s ∧
      (∀ n, ‖x (n+1) - s‖ ^ 2 + ‖x n - x (n+1)‖ ^ 2 ≤ ‖x n - s‖ ^ 2) ∧
      Bornology.IsBounded (Set.range x) ∧
      (∃ d : ℝ, Tendsto (fun n => ‖x n - s‖) atTop (𝓝 d)) ∧
      Tendsto (fun n => ‖x n - x (n+1)‖) atTop (𝓝 0) ∧
      (∀ n, f (x (n+1)) < ⊤) ∧
      Antitone (fun n : ℕ => f (x (n+1))) ∧
      Tendsto (fun n => f (x n)) atTop (𝓝 (f s))

end FourVolumeAnalysis.AN17
