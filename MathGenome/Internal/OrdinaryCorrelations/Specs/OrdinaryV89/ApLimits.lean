import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApPartitions
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology ENNReal
open Specs.OrdinaryV89.ApPartitions

namespace Specs.OrdinaryV89.ApLimits

universe u v

def ContinuousTests {K : Type u} [TopologicalSpace K] [MeasurableSpace K]
    (μ : ℕ → ProbabilityMeasure K) (ρ : ProbabilityMeasure K) : Prop :=
  ∀ f : K → ℝ, Continuous f →
    Tendsto (fun n => ∫ x, f x ∂(μ n : Measure K)) atTop (𝓝 (∫ x, f x ∂(ρ : Measure K)))

def partitionSubsequenceType : Prop :=
  ∀ (K : Type u) [MetricSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
    (μ : ℕ → ProbabilityMeasure K) (P : Partitions K),
    ∃ (φ : ℕ → ℕ) (m : CellLaw P) (r : (n : ℕ) → Fin (P.size n) → K)
      (S : Sampling P (fun _ : Unit => m) r) (ρ : ProbabilityMeasure K),
      StrictMono φ ∧ P.HasRepresentatives r ∧
      (∀ n i, Tendsto (fun k => (μ (φ k) : Measure K).real (P.cell n i))
        atTop (𝓝 (m.mass n i))) ∧
      (ρ : Measure K) = Measure.map (fun t => S.sample ((), t)) uniform ∧
      ContinuousTests (μ ∘ φ) ρ

def weakSubsequenceType : Prop :=
  ∀ (K : Type u) [MetricSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
    (μ : ℕ → ProbabilityMeasure K),
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃! ρ, ContinuousTests (μ ∘ φ) ρ

def continuousIntegralUniqueType : Prop :=
  ∀ (K : Type u) [MetricSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
    (μ ρ : ProbabilityMeasure K),
    (∀ f : K → ℝ, Continuous f → (∫ x, f x ∂(μ : Measure K)) =
      ∫ x, f x ∂(ρ : Measure K)) → μ = ρ

def portmanteauType : Prop :=
  ∀ (K : Type u) [MetricSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
    (μ : ℕ → ProbabilityMeasure K) (ρ : ProbabilityMeasure K), ContinuousTests μ ρ →
    (∀ F : Set K, IsClosed F →
      (atTop.limsup fun n => (μ n : Measure K) F) ≤ (ρ : Measure K) F) ∧
    (∀ G : Set K, IsOpen G →
      (ρ : Measure K) G ≤ atTop.liminf (fun n => (μ n : Measure K) G)) ∧
    (∀ E : Set K, (ρ : Measure K) (frontier E) = 0 →
      Tendsto (fun n => (μ n : Measure K) E) atTop (𝓝 ((ρ : Measure K) E)))

def compactMetrizableType : Prop :=
  ∀ (K : Type u) [MetricSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K],
    CompactSpace (ProbabilityMeasure K) ∧ MetrizableSpace (ProbabilityMeasure K)

abbrev UnitInterval := Set.Icc (0 : ℝ) 1

def dyadicCell (m : ℕ) (i : Fin (2 ^ m)) : Set UnitInterval :=
  {x | (i.val : ℝ) / (2 : ℝ) ^ m ≤ x.val ∧
    (x.val < ((i.val : ℝ) + 1) / (2 : ℝ) ^ m ∨ i.val + 1 = 2 ^ m)}

def dyadicPartitionsType : Prop :=
  ∀ m : ℕ, (∀ x : UnitInterval, ∃! i, x ∈ dyadicCell m i) ∧
    (∀ i, MeasurableSet (dyadicCell m i) ∧ Metric.diam (dyadicCell m i) = ((2 : ℝ) ^ m)⁻¹) ∧
    (∀ i : Fin (2 ^ (m + 1)), ∃ j : Fin (2 ^ m), dyadicCell (m + 1) i ⊆ dyadicCell m j)

noncomputable def approachingPoint (n : ℕ) : UnitInterval :=
  ⟨1 / 2 - ((2 : ℝ) ^ (n + 2))⁻¹, by
    have h : (4 : ℝ) ≤ (2 : ℝ) ^ (n + 2) := by
      rw [pow_add]
      have : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      linarith
    have hp : (0 : ℝ) < (2 : ℝ) ^ (n + 2) := by positivity
    have hb : ((2 : ℝ) ^ (n + 2))⁻¹ ≤ 1 / 4 := by
      rw [inv_eq_one_div, div_le_div_iff₀ hp (by norm_num : (0 : ℝ) < 4)]
      linarith
    exact ⟨by linarith, by have := inv_pos.mpr hp; linarith⟩⟩

noncomputable def midpoint : UnitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

def halfCellFailureType : Prop :=
  let μ := fun n => diracProba (approachingPoint n)
  let ρ := diracProba midpoint
  let A := dyadicCell 1 (0 : Fin 2)
  (∀ m : ℕ, ∀ i : Fin (2 ^ m), ∃ c : ℝ≥0∞,
    ∀ᶠ n in atTop, (μ n : Measure UnitInterval) (dyadicCell m i) = c) ∧
  (∀ m : ℕ, 1 ≤ m → ∀ᶠ n in atTop,
    (approachingPoint n).val ∈ Ico (1 / 2 - ((2 : ℝ) ^ m)⁻¹) (1 / 2)) ∧
  Tendsto μ atTop (𝓝 ρ) ∧ ContinuousTests μ ρ ∧
  (∀ n, (μ n : Measure UnitInterval) A = 1) ∧
  (ρ : Measure UnitInterval) A = 0 ∧
  (ρ : Measure UnitInterval) (frontier A) = 1

end Specs.OrdinaryV89.ApLimits
