import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Julia
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Petals

open Filter Set Metric
open scoped Topology BigOperators

namespace YeChenII.RtPetalExitSpec

open DiskSpec (sphereFinite UnivalentOn)
open PetalSpec (coordinate TangentReturn step)
open RatdefsSpec (Rat ratIterate)
open DynSpec (juliaSet IsPeriodic)

def DiskBranch (m : ℕ) (c w : ℂ) (Z : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ Z (ball w 2) ∧ ∀ v ∈ ball w 2, coordinate m c (Z v) = v

/-- Estimates with constants independent of the center's direction and the sheet. -/
def disk_steps_type : Prop :=
  ∀ (T : ℂ → ℂ) (m : ℕ) (c : ℂ), 0 < m → c ≠ 0 → TangentReturn T m c →
    ∃ R C : ℝ, 4 < R ∧ 0 < C ∧ ∀ w : ℂ, R ≤ ‖w‖ →
      (∀ z : ℂ, coordinate m c z = w → ∃ Z, DiskBranch m c w Z ∧ Z w = z) ∧
      ∀ Z, DiskBranch m c w Z →
        UnivalentOn (ball w 2) (step T m c Z) ∧
        ∀ v ∈ ball w 2,
          T (Z v) ≠ 0 ∧
          ‖step T m c Z v - v - 1‖ ≤ C * ‖v‖ ^ (-(1 / (m : ℝ))) ∧
          ‖deriv (step T m c Z) v - 1‖ ≤ C * ‖v‖ ^ (-1 - 1 / (m : ℝ))

/-- The planar germ is written in the affine chart translated by the finite center. -/
def first_exit_type : Prop :=
  ∀ {d : ℕ} (f : Rat d), 2 ≤ d → ∀ (a : ℂ) (l : ℕ),
    0 < l → ratIterate f l (sphereFinite a) = sphereFinite a →
    CyclesSpec.returnMultiplier f (sphereFinite a) l = 1 →
    (∀ k, 0 < k → k < l → ratIterate f k (sphereFinite a) = sphereFinite a →
      CyclesSpec.returnMultiplier f (sphereFinite a) k ≠ 1) →
    ∀ (T : ℂ → ℂ) (m : ℕ) (c : ℂ), 0 < m → c ≠ 0 → TangentReturn T m c →
    (∀ᶠ z : ℂ in 𝓝 0, ratIterate f l (sphereFinite (a + z)) = sphereFinite (a + T z)) →
    ∃ M₀ C : ℝ, 4 < M₀ ∧ 0 < C ∧
      ∀ M : ℝ, M₀ ≤ M →
        ∃ δ b B r : ℝ, 0 < δ ∧ 0 < b ∧ 0 < B ∧ 0 < r ∧
          ∀ y : ℂ, ‖y - a‖ < δ → sphereFinite y ∈ juliaSet f →
            ¬ IsPeriodic f (sphereFinite y) →
            let w : ℕ → ℂ := fun j => coordinate m c ((T^[j]) (y - a))
            ∃ (n : ℕ) (Z W : ℕ → ℂ → ℂ), 0 < n ∧
              (∀ j < n, M < ‖w j‖) ∧ M - 2 ≤ ‖w n‖ ∧ ‖w n‖ ≤ M ∧
              (∑ j ∈ Finset.range n, ‖w j‖ ^ (-1 - 1 / (m : ℝ))) ≤
                C * M ^ (-(1 / (m : ℝ))) ∧
              (∀ j ≤ n, DiskBranch m c (w j) (Z j) ∧ Z j (w j) = (T^[j]) (y - a) ∧
                W j (w 0) = w j ∧ UnivalentOn (ball (w 0) 1) (W j) ∧
                MapsTo (W j) (ball (w 0) 1) (ball (w j) 2) ∧
                ∀ v ∈ ball (w 0) 1, ‖deriv (W j) v - 1‖ ≤ C * M ^ (-(1 / (m : ℝ)))) ∧
              (∀ v ∈ ball (w 0) 1, W 0 v = v ∧
                ‖y - a‖ ^ (m + 1) / C ≤ ‖deriv (Z 0) v‖ ∧
                ‖deriv (Z 0) v‖ ≤ C * ‖y - a‖ ^ (m + 1)) ∧
              (∀ j < n, ∀ v ∈ ball (w 0) 1,
                W (j + 1) v = step T m c (Z j) (W j v) ∧
                Z (j + 1) (W (j + 1) v) = T (Z j (W j v))) ∧
              let P : ℂ → ℂ := fun u => a + (T^[n]) (Z 0 (w 0 + u))
              UnivalentOn (ball 0 1) P ∧ b ≤ ‖deriv P 0‖ ∧ ‖deriv P 0‖ ≤ B ∧
                ball (P 0) r ⊆ P '' ball 0 (1 / 2) ∧
                ∀ u ∈ ball 0 1,
                  sphereFinite (P u) = ratIterate f (l * n) (sphereFinite (a + Z 0 (w 0 + u)))

end YeChenII.RtPetalExitSpec
