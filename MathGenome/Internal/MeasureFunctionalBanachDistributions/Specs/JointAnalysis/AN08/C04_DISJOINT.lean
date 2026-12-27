import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory
open scoped ENNReal
noncomputable section
universe u v
namespace JointAnalysis.AN08.DisjointCopies.Spec

def Copy (K : Type u) [RCLike K] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω} (f : ℕ → Lp K p μ) : Prop :=
  ∃ T : lp (fun _ : ℕ => K) p →ₗᵢ[K] Lp K p μ,
    T.range = (Submodule.span K (Set.range f)).topologicalClosure ∧
    ∃ P : Lp K p μ →L[K] Lp K p μ, ‖P‖ = 1 ∧ P.comp P = P ∧
      P.range = T.range

def disjoint : Prop :=
  ∀ (K : Type u) [RCLike K] (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
  ∀ {Ω : Type v} [MeasurableSpace Ω] (μ : Measure Ω) (f : ℕ → Lp K p μ),
    (∀ i, ‖f i‖ = 1) →
    (∀ i j, i ≠ j → ∀ᵐ x ∂μ, f i x = 0 ∨ f j x = 0) → Copy K p f

def indicators : Prop :=
  ∀ (K : Type u) [RCLike K] (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
  ∀ {Ω : Type v} [MeasurableSpace Ω] (μ : Measure Ω) (s : ℕ → Set Ω)
    (hs : ∀ i, MeasurableSet (s i)) (_ : ∀ i, 0 < μ (s i))
    (hf : ∀ i, μ (s i) < ∞), (∀ i j, i ≠ j → μ (s i ∩ s j) = 0) →
    Copy K p (fun i => ‖indicatorConstLp p (hs i) (hf i).ne (1 : K)‖⁻¹ •
      indicatorConstLp p (hs i) (hf i).ne (1 : K))

def interval : Prop :=
  ∀ (K : Type u) [RCLike K] (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
    ∃ f : ℕ → Lp K p (volume.restrict (Set.Icc (0 : ℝ) 1)), Copy K p f

end JointAnalysis.AN08.DisjointCopies.Spec
