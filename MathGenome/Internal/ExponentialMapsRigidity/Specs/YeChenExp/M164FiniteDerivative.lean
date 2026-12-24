import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MImages

open Set Function

namespace Specs.YeChenExp.M164FiniteDerivative

open Base CPuzzleDef CHeightDef Geometry MImages
open Exp (f)

/-- The finite-history derivative estimate of Appendix F.1. The small-radius
threshold is chosen from the disk factor before the history and mark. -/
def source_derivative_ge_half_of_finite_disks_type : Prop :=
  ∀ (κ : ℝ), 0 < κ →
    ∃ θ > 0, ∀ (c : ℂ) (Γ : Set ℂ) (r : ℕ → ℝ) (D : SourceDiskData)
        (n m a l : ℕ) (cStar : ℝ) (z : ℂ) (A : Set ℂ),
      PuzzleBoundary c Γ → Specs.YeChenExp.Exp.Recurs c →
      PuzzleAdmissible c Γ (D.x n) (D.q n) m →
      (∀ i ≤ D.q n, IsLagRiemannPair c Γ (D.x n) (D.q n) m i
        (D.chart n i) (D.invChart n i)) →
      z ∈ unitDisk → 0 < r n → 0 < cStar → 1 ≤ a → a ≤ l → l ≤ D.q n →
      centralRadius c Γ (m + a) / (cStar * r n) ≤ θ →
      (∀ i ≤ l, cStar ≤ ‖sourceImage c r D n i z‖) →
      (∀ i ≤ l, ∀ j ≤ l, i < j →
        Disjoint (sourceImage c r D n i '' A) (sourceImage c r D n j '' A)) →
      (∀ i ≤ l, 1 ≤ i → 1 / 2 ≤ sourceHyperbolicDeriv c D n i z →
        let F := (f c)^[D.q n - i] ∘ D.chart n (D.q n)
        let V := lagPiece c Γ (D.x n) (D.q n) m i
        disk (F z) (κ * conformalRadius V (F z)) ⊆ F '' A) →
      3 / 4 < sourceHyperbolicDeriv c D n l z →
      1 / 2 ≤ sourceHyperbolicDeriv c D n a z

end Specs.YeChenExp.M164FiniteDerivative
