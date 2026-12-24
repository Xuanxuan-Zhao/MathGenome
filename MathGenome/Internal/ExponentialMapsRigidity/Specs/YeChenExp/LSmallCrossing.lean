import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LEntrySupport
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CCrossing
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CShift
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegime
import Mathlib.Data.Nat.Pairing

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace Specs.YeChenExp.LSmallCrossing

open Base CPuzzleDef CHeightDef CWidthDef CEnergyDef CInverse
open LEntries Limits Scales

/-- The inner limit and the iterated limit share the same scale sequence.
In the iterated limit, a pair of indices is represented by `Nat.pair`. -/
def historyFilter (U : FreeUltrafilter) : Option FreeUltrafilter → Filter ℕ
  | none => freeFilter U
  | some V => map Nat.pairEquiv (jointFilter (freeFilter V) (freeFilter U))

def innerIndex : Option FreeUltrafilter → ℕ → ℕ
  | none => id
  | some _ => fun n => (Nat.unpair n).2

/-- Uniform small-width estimates and the short shift on the factor-two
crossing of §23.2. The last lag above the band is included in the control
of the entering step. -/
def smallCrossing_type : Prop :=
  ∀ {c : ℂ} {μ : ℂ → ℂ} {Γ E : Set ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {α : ℝ} {ν : ProbabilityMeasure ℂ},
    MRegime.MRegime c μ → PuzzleBoundary c Γ → IsScale U r →
    FirstEntrySource c Γ μ E → IsEntryRadius c U r α →
    IsEntryDistributionLimit c U r α E ν →
    ∀ w ∈ entrySupport ν, ∀ (outer : Option FreeUltrafilter)
      (m : ℕ) (k : ℝ) (x : ℕ → ℂ) (q : ℕ → ℕ) (v : ℕ → ℝ), 0 < k →
    let F := historyFilter U outer
    let R := fun n => r (innerIndex outer n)
    let y := fun n => lagPoint c (x n) (q n)
    let u := fun n j => (lagHeight c Γ (x n) (q n) m j).toReal
    let W := fun n => relativeWidth c Γ (x n) (q n) m
    let τ := fun n => relativeTerminal (y n 0)
    let τinv := fun n => relativeTerminalInv (y n 0)
    (∀ᶠ n in F, 1 ≤ q n ∧ PuzzleAdmissible c Γ (x n) (q n) m ∧
      0 < v n ∧ W n (q n) < v n ∧
      ∀ j, 1 ≤ j → j ≤ q n → k * R n ≤ ‖y n j‖) →
    Tendsto (fun n => y n 0 / (R n : ℂ)) F (𝓝 w) →
    Tendsto v F (𝓝 0) →
    Tendsto (fun n => W n 1) F atTop ∧
    (∀ K ε : ℝ, 0 < K → 0 < ε → ∀ᶠ n in F,
      ∀ j, 1 ≤ j → j ≤ q n → W n j ≤ K * v n →
        (Exp.b c j).toReal / R n < ε ∧
        centralRadius c Γ (m + j) / R n < ε ∧ u n j < ε) ∧
    ∃ (p a l : ℕ → ℕ) (K d : ℝ), 0 < K ∧ 0 < d ∧
      (∀ᶠ n in F, 1 ≤ p n ∧ a n = p n + 1 ∧ a n ≤ l n ∧ l n < q n ∧
        2 * v n < W n (p n) ∧ W n (p n) ≤ K * v n ∧
        (∀ j, p n < j → j ≤ q n → W n j ≤ 2 * v n) ∧
        ∀ j, (1 ≤ j ∧ j < q n ∧ v n ≤ W n j ∧ W n j ≤ 2 * v n) ↔
          j ∈ Finset.Icc (a n) (l n)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in F, ∀ j ∈ Finset.Ico (p n) (q n),
        |W n (j + 1) / W n j - 1| < ε) ∧
      Tendsto (fun n => W n (a n) / v n) F (𝓝 2) ∧
      Tendsto (fun n => W n (l n + 1) / v n) F (𝓝 1) ∧
      Tendsto (fun n => intervalEnergy c Γ (x n) (q n) m (a n) (l n))
        F (𝓝 (6 * Real.log 2)) ∧
      (∀ᶠ n in F, EnergyInterval c Γ (x n) (q n) m (a n) (l n) (k * R n)) ∧
      Tendsto (fun n => centralRadius c Γ (m + a n) / (k * R n)) F (𝓝 0) ∧
      ∃ (h : ℕ → ℕ → ℂ → ℂ) (I D : ℕ → ℕ),
        let H := fun n => affineInverseBranch (τinv n) (h n (D n))
        let A := fun n => affineForwardIterate c (D n) (τ n) (τinv n)
        (∀ᶠ n in F, h n 0 = τ n ∧
          (∀ j ≤ l n, IsLagInverse c (lagPiece c Γ (x n) (q n) m j)
            j (y n j) (τ n) ((2 * d) * v n) (h n j)) ∧
          (∀ j ≤ l n, ∀ t ≤ j, EqOn ((Exp.f c)^[j - t] ∘ h n j) (h n t)
            (disk 0 ((2 * d) * v n))) ∧
          I n ∈ Finset.Icc (a n) (l n) ∧ I n + D n ∈ Finset.Icc (a n) (l n) ∧
          PuzzleActive c Γ (x n) (q n) m (I n) ∧
          PuzzleActive c Γ (x n) (q n) m (I n + D n) ∧
          0 < D n ∧ leastPeriod c Γ (m + I n + D n) ≤ D n ∧
          MapsTo (H n) (disk 0 (d * v n)) (disk 0 ((2 * d) * v n)) ∧
          ∀ j ≤ I n, ∀ z ∈ disk 0 (d * v n),
            h n (j + D n) z = h n j (H n z)) ∧
        Tendsto (fun n => (D n : ℝ) / (I n : ℝ)) F (𝓝 0) ∧
        ∀ κ : ℝ, 0 < κ →
          TendstoUniformlyOn
            (fun n z => H n (((κ * v n : ℝ) : ℂ) * z) / ((κ * v n : ℝ) : ℂ))
            id F (Metric.closedBall (0 : ℂ) (d / max 1 κ)) ∧
          TendstoUniformlyOn
            (fun n z => A n (((κ * v n : ℝ) : ℂ) * z) / ((κ * v n : ℝ) : ℂ))
            id F (Metric.closedBall (0 : ℂ) (d / max 1 κ))

end Specs.YeChenExp.LSmallCrossing
