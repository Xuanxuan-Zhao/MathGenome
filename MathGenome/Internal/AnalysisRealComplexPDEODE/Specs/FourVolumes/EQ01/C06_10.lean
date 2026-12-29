import Mathlib.MeasureTheory.Function.LpSpace.Basic

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Specs.FourVolumes.EQ01

def continuousReaction : Prop :=
  ∀ {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (_ : 1 < q) (_ : q ≠ ∞)
    {v : ℕ → Lp ℝ 2 μ} {u : Lp ℝ 2 μ} (_ : Tendsto v atTop (𝓝 u))
    {F : ℝ → ℝ} (_ : Continuous F)
    (hv : ∀ n, MemLp (F ∘ v n) q μ)
    {M : ℝ} (_ : ∀ n, ‖(hv n).toLp (F ∘ v n)‖ ≤ M),
    ∃ hu : MemLp (F ∘ u) q μ, ‖hu.toLp (F ∘ u)‖ ≤ M ∧
      ∀ L : Lp ℝ q μ →L[ℝ] ℝ,
        Tendsto (fun n => L ((hv n).toLp (F ∘ v n))) atTop (𝓝 (L (hu.toLp (F ∘ u))))

def reactionGrowth : Prop :=
  ∀ {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {p : ℕ} (_ : 1 ≤ p) {F : ℝ → ℝ} (_ : Continuous F)
    {C : ℝ} (_ : ∀ s : ℝ, |F s| ≤ C * (1 + |s| ^ (2*p-1)))
    {v : ℕ → α → ℝ} (_ : ∀ n, MemLp (v n) (↑(2*p : ℕ)) μ)
    {B : ℝ≥0∞} (_ : B ≠ ∞) (_ : ∀ n, eLpNorm (v n) (↑(2*p : ℕ)) μ ≤ B),
    let q : ℝ≥0∞ := ↑(2*p : ℕ) / ↑(2*p-1 : ℕ)
    1 < q ∧ q ≠ ∞ ∧
      ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ n, MemLp (F ∘ v n) q μ ∧ eLpNorm (F ∘ v n) q μ ≤ K

end Specs.FourVolumes.EQ01
