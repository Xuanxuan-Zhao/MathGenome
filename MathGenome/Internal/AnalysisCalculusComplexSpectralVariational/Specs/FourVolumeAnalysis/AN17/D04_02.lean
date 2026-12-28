import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.ProxEnergy

open Filter Topology
namespace FourVolumeAnalysis.AN17
universe u

/-- Fixed-step convergence for arbitrary initial data, with the strong convexity rate. -/
def Specs.fixed_step_proximal_convergence : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → WithTop ℝ), Proper f → IsConvex f → IsLowerSemicontinuous f →
    (∃ s, ∀ y, f s ≤ f y) →
    ∀ h : ℝ, 0 < h → ∀ x : ℕ → H, (∀ n, x (n+1) = proximalMap f h (x n)) →
    ∃ s : H, (∀ y, f s ≤ f y) ∧
      (∀ L : H →L[ℝ] ℝ, Tendsto (fun n => L (x n)) atTop (𝓝 (L s))) ∧
      Antitone (fun n : ℕ => f (x (n+1))) ∧
      Tendsto (fun n => f (x n)) atTop (𝓝 (f s)) ∧
      ∀ μ : ℝ, 0 < μ →
        IsConvex (fun z => f z + ((-(μ / 2 * ‖z‖ ^ 2) : ℝ) : WithTop ℝ)) →
        (∀ t, (∀ y, f t ≤ f y) → t = s) ∧
        ∀ n, ‖x n - s‖ ≤ ((1 + h * μ)⁻¹) ^ n * ‖x 0 - s‖

end FourVolumeAnalysis.AN17
