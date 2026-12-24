import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CEnergyDef
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CInverse
import Mathlib.Topology.UniformSpace.UniformConvergence

open Filter
open scoped ENNReal Topology

namespace Specs.YeChenExp.CShift

open Base CPuzzleDef CHeightDef CWidthDef CEnergyDef CInverse

/-- Lemma 10.1. The relative chart is used when the terminal height tends to
infinity; otherwise the additive chart is used. The filter covers ordinary
limits and limits along a fixed free ultrafilter. -/
def shortShift_type : Prop :=
  ∀ (relative : Bool) (M c₁ c₂ c₃ C₀ : ℝ),
    0 ≤ M → 0 < c₁ → 0 < c₂ → 0 < c₃ → 0 < C₀ →
    ∃ d : ℝ, 0 < d ∧
      ∀ (l : Filter ℕ), l ≤ atTop →
      ∀ (c : ℂ) (Γ : Set ℂ) (x : ℕ → ℂ) (q m a b : ℕ → ℕ)
        (e rStar : ℕ → ℝ),
      let y := fun n => lagPoint c (x n) (q n)
      let u := fun n => lagHeight c Γ (x n) (q n) (m n)
      let W := fun n => if relative then relativeWidth c Γ (x n) (q n) (m n)
        else additiveWidth c Γ (x n) (q n) (m n)
      let τ := fun n => if relative then relativeTerminal (y n 0) else additiveTerminal (y n 0)
      let τinv := fun n =>
        if relative then relativeTerminalInv (y n 0) else additiveTerminalInv (y n 0)
      (∀ᶠ n in l, EnergyInterval c Γ (x n) (q n) (m n) (a n) (b n) (rStar n) ∧
        PuzzlePieceDefined c Γ (m n + a n) 0 ∧
        (∀ j ∈ Finset.Ico 1 (q n), u n j ≤ ENNReal.ofReal M) ∧
        0 < e n ∧ e n ≤ C₀ ∧
        (∀ i ∈ Finset.Icc (a n) (b n), c₁ * e n ≤ W n i ∧ W n i ≤ c₂ * e n) ∧
        c₃ ≤ intervalEnergy c Γ (x n) (q n) (m n) (a n) (b n)) →
      (if relative then Tendsto (fun n => (u n 0).toReal) l atTop
        else ∀ᶠ n in l, u n 0 ≤ ENNReal.ofReal M) →
      Tendsto (fun n => centralRadius c Γ (m n + a n) / rStar n) l (𝓝 0) →
      ∃ (h : ℕ → ℕ → ℂ → ℂ) (I D : ℕ → ℕ),
        (∀ᶠ n in l,
          h n 0 = τ n ∧
          (∀ j ≤ b n, IsLagInverse c (lagPiece c Γ (x n) (q n) (m n) j)
            j (y n j) (τ n) ((2 * d) * e n) (h n j)) ∧
          (∀ j ≤ b n, ∀ k ≤ j, Set.EqOn ((Exp.f c)^[j - k] ∘ h n j) (h n k)
            (disk 0 ((2 * d) * e n))) ∧
          I n ∈ Finset.Icc (a n) (b n) ∧ I n + D n ∈ Finset.Icc (a n) (b n) ∧
          PuzzleActive c Γ (x n) (q n) (m n) (I n) ∧
          PuzzleActive c Γ (x n) (q n) (m n) (I n + D n) ∧
          0 < D n ∧ leastPeriod c Γ (m n + I n + D n) ≤ D n ∧
          Set.MapsTo (affineInverseBranch (τinv n) (h n (D n)))
            (disk 0 (d * e n)) (disk 0 ((2 * d) * e n)) ∧
          ∀ k ≤ I n, ∀ v ∈ disk 0 (d * e n),
            h n (k + D n) v = h n k (affineInverseBranch (τinv n) (h n (D n)) v)) ∧
        Tendsto (fun n => (D n : ℝ) / (I n : ℝ)) l (𝓝 0) ∧
        TendstoUniformlyOn
          (fun n z => affineInverseBranch (τinv n) (h n (D n)) ((e n : ℂ) * z) / (e n : ℂ))
          id l (Metric.closedBall (0 : ℂ) d) ∧
        TendstoUniformlyOn
          (fun n z => affineForwardIterate c (D n) (τ n) (τinv n) ((e n : ℂ) * z) / (e n : ℂ))
          id l (Metric.closedBall (0 : ℂ) d)

end Specs.YeChenExp.CShift
