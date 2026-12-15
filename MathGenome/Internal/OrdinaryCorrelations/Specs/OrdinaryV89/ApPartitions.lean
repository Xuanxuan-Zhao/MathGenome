import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.Bounded

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace Specs.OrdinaryV89.ApPartitions

universe u v w

/-- The cells are the nonempty fibers of a Borel finite-valued coding. -/
structure Partitions (K : Type u) [MetricSpace K] [MeasurableSpace K] where
  size : ℕ → ℕ
  root : size 0 = 1
  code : (n : ℕ) → K → Fin (size n)
  surjective : ∀ n, Function.Surjective (code n)
  measurableCell : ∀ n i, MeasurableSet (code n ⁻¹' {i})
  parent : (n : ℕ) → Fin (size (n + 1)) → Fin (size n)
  parent_code : ∀ n x, parent n (code (n + 1) x) = code n x
  vanishing : Tendsto (fun n => ⨆ i : Fin (size n), Metric.diam (code n ⁻¹' {i}))
    atTop (𝓝 0)

variable {K : Type u} [MetricSpace K] [MeasurableSpace K]

def Partitions.cell (P : Partitions K) (n : ℕ) (i : Fin (P.size n)) : Set K :=
  P.code n ⁻¹' {i}

noncomputable def Partitions.mesh (P : Partitions K) (n : ℕ) : ℝ :=
  ⨆ i : Fin (P.size n), Metric.diam (P.cell n i)

def Partitions.HasRepresentatives (P : Partitions K)
    (r : (n : ℕ) → Fin (P.size n) → K) : Prop :=
  ∀ n i, r n i ∈ P.cell n i

/-- The law assigns a nonnegative real mass to each cell. Child masses add to
the parent mass, and each level has total mass one. -/
structure CellLaw (P : Partitions K) where
  mass : (n : ℕ) → Fin (P.size n) → ℝ
  nonneg : ∀ n i, 0 ≤ mass n i
  total : ∀ n, ∑ i, mass n i = 1
  consistent : ∀ n i,
    (∑ j, if P.parent n j = i then mass (n + 1) j else 0) = mass n i

open Classical in
/-- Mass of the children of `p` that precede the given index. -/
noncomputable def CellLaw.prefix {P : Partitions K} (m : CellLaw P)
    (n : ℕ) (p : Fin (P.size n)) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k,
    if h : j < P.size (n + 1) then
      if P.parent n ⟨j, h⟩ = p then m.mass (n + 1) ⟨j, h⟩ else 0
    else 0

noncomputable def uniform : Measure ℝ := volume.restrict (Ico 0 1)

noncomputable def modulus {E : Type w} [NormedAddCommGroup E] (f : K → E) (δ : ℝ) : ℝ :=
  sSup { a | ∃ x y, dist x y ≤ δ ∧ a = ‖f x - f y‖ }

section Sampling

variable {B : Type v} [MeasurableSpace B] (P : Partitions K) (m : B → CellLaw P)
  (r : (n : ℕ) → Fin (P.size n) → K)

/-- All subdivision and sampling properties hold on the entire half-open unit
interval. Real inputs outside that interval provide a measurable extension. -/
structure Sampling where
  left : (n : ℕ) → Fin (P.size n) → B → ℝ
  left_zero : ∀ i b, left 0 i b = 0
  left_succ : ∀ n i b,
    left (n + 1) i b =
      left n (P.parent n i) b + (m b).prefix n (P.parent n i) i.val
  measurable_left : ∀ n i, Measurable (left n i)
  index : (n : ℕ) → B × ℝ → Fin (P.size n)
  index_mem : ∀ n b t, t ∈ Ico (0 : ℝ) 1 → ∀ i,
    index n (b, t) = i ↔ t ∈ Ico (left n i b) (left n i b + (m b).mass n i)
  interval_subset : ∀ n b i,
    Ico (left n i b) (left n i b + (m b).mass n i) ⊆ Ico (0 : ℝ) 1
  interval_parent : ∀ n b i,
    Ico (left (n + 1) i b) (left (n + 1) i b + (m b).mass (n + 1) i) ⊆
      Ico (left n (P.parent n i) b)
        (left n (P.parent n i) b + (m b).mass n (P.parent n i))
  measurable_index : ∀ n i, MeasurableSet (index n ⁻¹' {i})
  sample : B × ℝ → K
  measurable_sample : Measurable sample
  measurable_representative : ∀ n, Measurable (fun z => r n (index n z))
  convergence : ∀ z, Tendsto (fun n => r n (index n z)) atTop (𝓝 (sample z))
  closure_point : ∀ b t, t ∈ Ico (0 : ℝ) 1 →
    ∀ n, sample (b, t) ∈ closure (P.cell n (index n (b, t)))
  unique_closure_point : ∀ b t, t ∈ Ico (0 : ℝ) 1 →
    ∀ x, (∀ n, x ∈ closure (P.cell n (index n (b, t)))) → x = sample (b, t)

variable {P m r} in
/-- The set of subdivision endpoints for a fixed value of the data. -/
def Sampling.endpoints (S : Sampling P m r) (b : B) : Set ℝ :=
  ⋃ n, ⋃ i, ({S.left n i b} ∪ {S.left n i b + (m b).mass n i})

end Sampling

def existsPartitionsType : Prop :=
  ∀ (K : Type u) [MetricSpace K] [MeasurableSpace K] [BorelSpace K]
    [CompactSpace K] [Nonempty K], Nonempty (Partitions K)

def existsRepresentativesType : Prop :=
  ∀ (K : Type u) [MetricSpace K] [MeasurableSpace K] (P : Partitions K),
    ∃ r, P.HasRepresentatives r

def existsSamplingType : Prop :=
  ∀ (K : Type u) [MetricSpace K] [MeasurableSpace K] [BorelSpace K]
    [CompactSpace K] [Nonempty K] (B : Type v) [MeasurableSpace B]
    (P : Partitions K) (m : B → CellLaw P) (r : (n : ℕ) → Fin (P.size n) → K),
    (∀ n i, Measurable (fun b => (m b).mass n i)) →
    P.HasRepresentatives r → Nonempty (Sampling P m r)

def sampleLawProbabilityType : Prop :=
  ∀ (K : Type u) [MetricSpace K] [MeasurableSpace K] (B : Type v) [MeasurableSpace B]
    (P : Partitions K) (m : B → CellLaw P) (r : (n : ℕ) → Fin (P.size n) → K)
    (S : Sampling P m r) b,
    IsProbabilityMeasure (Measure.map (fun t => S.sample (b, t)) uniform)

def sampleIndexMassType : Prop :=
  ∀ (K : Type u) [MetricSpace K] [MeasurableSpace K] (B : Type v) [MeasurableSpace B]
    (P : Partitions K) (m : B → CellLaw P) (r : (n : ℕ) → Fin (P.size n) → K)
    (S : Sampling P m r) b n i,
    uniform.real ((fun t => S.index n (b, t)) ⁻¹' {i}) = (m b).mass n i

def sampleEndpointsNullType : Prop :=
  ∀ (K : Type u) [MetricSpace K] [MeasurableSpace K] (B : Type v) [MeasurableSpace B]
    (P : Partitions K) (m : B → CellLaw P) (r : (n : ℕ) → Fin (P.size n) → K)
    (S : Sampling P m r) b,
    (S.endpoints b).Countable ∧ uniform (S.endpoints b) = 0

def sampleEstimateType : Prop :=
  ∀ (K : Type u) [MetricSpace K] [MeasurableSpace K] [BorelSpace K]
    [CompactSpace K] [Nonempty K] (B : Type v) [MeasurableSpace B]
    (P : Partitions K) (m : B → CellLaw P) (r : (n : ℕ) → Fin (P.size n) → K),
    P.HasRepresentatives r → ∀ (S : Sampling P m r) b n
    (E : Type w) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : K → E), Continuous f →
    ‖(∫ x, f x ∂(Measure.map (fun t => S.sample (b, t)) uniform)) -
      ∑ i, (m b).mass n i • f (r n i)‖ ≤ modulus f (P.mesh n)

def measureEstimateType : Prop :=
  ∀ (K : Type u) [MetricSpace K] [MeasurableSpace K] [BorelSpace K]
    [CompactSpace K] [Nonempty K] (P : Partitions K)
    (r : (n : ℕ) → Fin (P.size n) → K), P.HasRepresentatives r →
    ∀ (μ : Measure K) [IsProbabilityMeasure μ] n
    (E : Type w) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : K → E), Continuous f →
    ‖(∫ x, f x ∂μ) - ∑ i, μ.real (P.cell n i) • f (r n i)‖ ≤ modulus f (P.mesh n)

end Specs.OrdinaryV89.ApPartitions
