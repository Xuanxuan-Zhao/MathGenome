import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Disk

noncomputable section

namespace YeChenII.AreaExteriorSpec

/-- The coefficients indexed by `n` multiply `w⁻¹ ^ (n + 1)`. -/
def areaExterior_type : Prop :=
  ∀ (G : ℂ → ℂ) (b₀ : ℂ) (b : ℕ → ℂ),
    DiskSpec.UnivalentOn {w : ℂ | 1 < ‖w‖} G →
    (∀ w : ℂ, 1 < ‖w‖ →
      HasSum (fun n : ℕ => b n * w⁻¹ ^ (n + 1)) (G w - w - b₀)) →
    Summable (fun n : ℕ => ((n : ℝ) + 1) * ‖b n‖ ^ 2) ∧
      (∑' n : ℕ, ((n : ℝ) + 1) * ‖b n‖ ^ 2) ≤ 1

end YeChenII.AreaExteriorSpec
