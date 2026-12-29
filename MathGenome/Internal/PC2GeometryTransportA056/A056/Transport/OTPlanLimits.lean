import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTPlanLimits
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

open MeasureTheory Filter Topology Set
namespace A056.OT

theorem tightCouplings :
  ∀ {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompleteSpace X] [CompleteSpace Y]
    [TopologicalSpace.SeparableSpace X] [TopologicalSpace.SeparableSpace Y]
    [Nonempty X] [Nonempty Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y]
    {μ : ℕ → ProbabilityMeasure X} {ν : ℕ → ProbabilityMeasure Y}
    {a : ProbabilityMeasure X} {b : ProbabilityMeasure Y},
    Tendsto μ atTop (𝓝 a) → Tendsto ν atTop (𝓝 b) →
    IsTightMeasureSet {((π : ProbabilityMeasure (X × Y)) : Measure (X × Y)) |
      π ∈ ⋃ n, couplings (μ n) (ν n)} := by
  intro X Y _ _ _ _ _ _ _ _ _ _ _ _ μ ν a b hμ hν
  have ha := isTightMeasureSet_of_isCompact_closure
    (S := insert a (range μ)) (by
      rw [hμ.isCompact_insert_range.isClosed.closure_eq]
      exact hμ.isCompact_insert_range)
  have hb := isTightMeasureSet_of_isCompact_closure
    (S := insert b (range ν)) (by
      rw [hν.isCompact_insert_range.isClosed.closure_eq]
      exact hν.isCompact_insert_range)
  -- prodMk uses compact rectangles and bounds the complement by the two tails.
  apply IsTightMeasureSet.prodMk
  · apply ha.subset
    rintro _ ⟨_, ⟨π, hπ, rfl⟩, rfl⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp hπ
    exact ⟨π.map Prod.fst, Or.inr ⟨n, hn.1.symm⟩, rfl⟩
  · apply hb.subset
    rintro _ ⟨_, ⟨π, hπ, rfl⟩, rfl⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp hπ
    exact ⟨π.map Prod.snd, Or.inr ⟨n, hn.2.symm⟩, rfl⟩

theorem couplingLimit :
  ∀ {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompleteSpace X] [CompleteSpace Y]
    [TopologicalSpace.SeparableSpace X] [TopologicalSpace.SeparableSpace Y]
    [Nonempty X] [Nonempty Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y]
    {μ : ℕ → ProbabilityMeasure X} {ν : ℕ → ProbabilityMeasure Y}
    {a : ProbabilityMeasure X} {b : ProbabilityMeasure Y},
    Tendsto μ atTop (𝓝 a) → Tendsto ν atTop (𝓝 b) →
    ∀ p : ℕ → ProbabilityMeasure (X × Y), (∀ n, p n ∈ couplings (μ n) (ν n)) →
    ∀ {φ : ℕ → ℕ}, StrictMono φ → ∀ {π : ProbabilityMeasure (X × Y)},
      Tendsto (p ∘ φ) atTop (𝓝 π) → π ∈ couplings a b := by
  intro X Y _ _ _ _ _ _ _ _ _ _ _ _ μ ν a b hμ hν p hp φ hφ π hπ
  constructor
  · apply tendsto_nhds_unique
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hπ continuous_fst)
    exact (hμ.comp hφ.tendsto_atTop).congr (fun n => (hp (φ n)).1.symm)
  · apply tendsto_nhds_unique
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hπ continuous_snd)
    exact (hν.comp hφ.tendsto_atTop).congr (fun n => (hp (φ n)).2.symm)

theorem couplingSubseq :
  ∀ {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompleteSpace X] [CompleteSpace Y]
    [TopologicalSpace.SeparableSpace X] [TopologicalSpace.SeparableSpace Y]
    [Nonempty X] [Nonempty Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y]
    {μ : ℕ → ProbabilityMeasure X} {ν : ℕ → ProbabilityMeasure Y}
    {a : ProbabilityMeasure X} {b : ProbabilityMeasure Y},
    Tendsto μ atTop (𝓝 a) → Tendsto ν atTop (𝓝 b) →
    ∀ p : ℕ → ProbabilityMeasure (X × Y), (∀ n, p n ∈ couplings (μ n) (ν n)) →
    ∃ π ∈ couplings a b, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (p ∘ φ) atTop (𝓝 π) := by
  intro X Y _ _ _ _ _ _ _ _ _ _ _ _ μ ν a b hμ hν p hp
  have hc := isCompact_closure_of_isTightMeasureSet (tightCouplings hμ hν)
  obtain ⟨π, _, φ, hφ, hπ⟩ := hc.tendsto_subseq (x := p)
    (fun n => subset_closure (mem_iUnion.mpr ⟨n, hp n⟩))
  exact ⟨π, couplingLimit hμ hν p hp hφ hπ, φ, hφ, hπ⟩

theorem compactCouplings :
  ∀ {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompleteSpace X] [CompleteSpace Y]
    [TopologicalSpace.SeparableSpace X] [TopologicalSpace.SeparableSpace Y]
    [Nonempty X] [Nonempty Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y]
    (a : ProbabilityMeasure X) (b : ProbabilityMeasure Y), IsCompact (couplings a b) := by
  intro X Y _ _ _ _ _ _ _ _ _ _ _ _ a b
  have hc := isCompact_closure_of_isTightMeasureSet
    (tightCouplings (μ := fun _ => a) (ν := fun _ => b) tendsto_const_nhds tendsto_const_nhds)
  have hclosed : IsClosed (couplings a b) :=
    (isClosed_eq (ProbabilityMeasure.continuous_map continuous_fst) continuous_const).inter
      (isClosed_eq (ProbabilityMeasure.continuous_map continuous_snd) continuous_const)
  rwa [iUnion_const, hclosed.closure_eq] at hc

theorem seqCompactCouplings :
  ∀ {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompleteSpace X] [CompleteSpace Y]
    [TopologicalSpace.SeparableSpace X] [TopologicalSpace.SeparableSpace Y]
    [Nonempty X] [Nonempty Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y]
    (a : ProbabilityMeasure X) (b : ProbabilityMeasure Y), IsSeqCompact (couplings a b) := by
  intro X Y _ _ _ _ _ _ _ _ _ _ _ _ a b
  exact (compactCouplings a b).isSeqCompact

end A056.OT
