import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.D01_TYPE_DEF
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace Specs.JointAnalysis.AN08.TypeOptimal
open Rademacher
universe u

def disjointLists {α : Type u} [MeasurableSpace α] (μ : Measure α)
    (r : ℝ≥0∞) [Fact (1 ≤ r)] : Prop :=
  ∀ m : ℕ, ∃ x : Fin m → Lp ℝ r μ, (∀ i, ‖x i‖ = 1) ∧
    ∀ᵐ a ∂μ, ∀ i j, i ≠ j → x i a = 0 ∨ x j a = 0

def optimal : Prop := ∀ {α : Type u} [MeasurableSpace α] (μ : Measure α)
    (r : ℝ≥0∞) [Fact (1 ≤ r)], r ≠ ⊤ → disjointLists μ r →
    (∀ p T, hasType (Lp ℝ r μ) p T → p ≤ min 2 r.toReal) ∧
    (∀ q C, hasCotype (Lp ℝ r μ) q C → max 2 r ≤ q)

def examples : Prop := ∀ (r : ℝ≥0∞) [Fact (1 ≤ r)], r ≠ ⊤ →
  disjointLists (Measure.count : Measure ℕ) r ∧
  disjointLists (volume.restrict (Set.Icc (0 : ℝ) 1)) r

def nullSequences : Submodule ℝ (BoundedContinuousFunction ℕ ℝ) where
  carrier := {f | Tendsto f atTop (𝓝 0)}
  zero_mem' := tendsto_const_nhds
  add_mem' := by
    intro f g hf hg
    change Tendsto f atTop (𝓝 0) at hf
    change Tendsto g atTop (𝓝 0) at hg
    change Tendsto (fun n => f n + g n) atTop (𝓝 0)
    simpa only [add_zero] using hf.add hg
  smul_mem' := by
    intro c f hf
    change Tendsto f atTop (𝓝 0) at hf
    simpa using hf.const_smul c

def exclusions (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  (∀ p T, 1 < p → ¬ hasType X p T) ∧
  (∀ q C, q ≠ ⊤ → ¬ hasCotype X q C)

def endpoints : Prop := exclusions nullSequences ∧ exclusions (BoundedContinuousFunction ℕ ℝ)
end Specs.JointAnalysis.AN08.TypeOptimal
