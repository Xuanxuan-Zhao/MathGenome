import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApCompact
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApLimits

open Filter MeasureTheory Set
open scoped Topology

namespace Specs.ShiftLimits.Classical.CompactLaws

universe u v w

open Specs.OrdinaryV89.ApPartitions (CellLaw Partitions Sampling modulus)

/-- Give the coordinates distinct positive numbers, using zero-based indices in Lean.
Unused positions in the numbering contribute zero. -/
noncomputable def countableDistanceValue {I : Type v} {X : I → Type u}
    [∀ i, MetricSpace (X i)] (number : I ↪ ℕ) (x y : ∀ i, X i) : ℝ :=
  ∑' i : I, (2 : ℝ)⁻¹ ^ (number i + 1) * min 1 (dist (x i) (y i))

set_option linter.checkUnivs false in
def countableDistanceType :=
  ∀ {I : Type v} {X : I → Type u} [∀ i, MetricSpace (X i)],
    (I ↪ ℕ) → (∀ i, X i) → (∀ i, X i) → ℝ

def compactCountableProductType : Prop :=
  ∀ {I : Type v} (number : I ↪ ℕ) (X : I → Type u)
    [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)],
    ∃ m : MetricSpace (∀ i, X i),
      (∀ x y, @dist _ m.toDist x y = countableDistanceValue number x y) ∧
      m.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace (∀ i, X i)) ∧
      @CompactSpace (∀ i, X i) m.toUniformSpace.toTopologicalSpace

def countableProductType : Prop :=
  ∀ (I : Type v) [Countable I] (X : I → Type u)
    [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)],
    ∃ (number : I ↪ ℕ) (m : MetricSpace (∀ i, X i)),
      (∀ x y, @dist _ m.toDist x y = countableDistanceValue number x y) ∧
      m.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace (∀ i, X i)) ∧
      @CompactSpace (∀ i, X i) m.toUniformSpace.toTopologicalSpace

/-- The finite cells are the fibers of each surjective coding. The empty space
has the empty partition at every level. -/
def finiteBorelPartitionsType : Prop :=
  ∀ (K : Type u) [MetricSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K],
    ∃ (size : ℕ → ℕ) (code : (n : ℕ) → K → Fin (size n))
      (parent : (n : ℕ) → Fin (size (n + 1)) → Fin (size n)),
      (∀ n, Function.Surjective (code n)) ∧
      (∀ n i, MeasurableSet (code n ⁻¹' {i})) ∧
      (∀ n x, parent n (code (n + 1) x) = code n x) ∧
      Tendsto (fun n => ⨆ i : Fin (size n), Metric.diam (code n ⁻¹' {i})) atTop (𝓝 0)

def nestedSampleClosuresType : Prop :=
  ∀ {K : Type u} [MetricSpace K] [MeasurableSpace K]
    {B : Type v} [MeasurableSpace B] {P : Partitions K} {m : B → CellLaw P}
    {r : (n : ℕ) → Fin (P.size n) → K} (S : Sampling P m r)
    (b : B) (t : ℝ), t ∈ Ico 0 1 →
    ∀ n k, n ≤ k →
      closure (P.cell k (S.index k (b, t))) ⊆ closure (P.cell n (S.index n (b, t)))

def samplePointwiseEstimateType : Prop :=
  ∀ {K : Type u} [MetricSpace K] [MeasurableSpace K] [CompactSpace K]
    {B : Type v} [MeasurableSpace B] {P : Partitions K} {m : B → CellLaw P}
    {r : (n : ℕ) → Fin (P.size n) → K}, P.HasRepresentatives r →
    ∀ (S : Sampling P m r) (f : K → ℝ), Continuous f →
    ∀ (b : B) (t : ℝ), t ∈ Ico 0 1 → ∀ n,
      ‖f (S.sample (b, t)) - f (r n (S.index n (b, t)))‖ ≤ modulus f (P.mesh n)


def continuousTestsIffTendstoType : Prop :=
  ∀ {K : Type u} [MetricSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
    {μ : ℕ → ProbabilityMeasure K} {ρ : ProbabilityMeasure K},
    Specs.OrdinaryV89.ApLimits.ContinuousTests μ ρ ↔ Tendsto μ atTop (𝓝 ρ)

def continuousTestsRCLikeType : Prop :=
  ∀ {K : Type u} [MetricSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
    {μ : ℕ → ProbabilityMeasure K} {ρ : ProbabilityMeasure K}, Specs.OrdinaryV89.ApLimits.ContinuousTests μ ρ →
    ∀ (𝕜 : Type v) [RCLike 𝕜] (f : K → 𝕜), Continuous f →
      Tendsto (fun n => ∫ x, f x ∂(μ n : Measure K)) atTop (𝓝 (∫ x, f x ∂(ρ : Measure K)))

abbrev compactIffSeqCompactType := OrdinaryV89.ApCompact.compactIffSeqCompactType.{u}
abbrev finiteNetType := OrdinaryV89.ApCompact.finiteNetType.{u}
abbrev lebesgueNumberType := OrdinaryV89.ApCompact.lebesgueNumberType.{u}
abbrev productDistanceType := OrdinaryV89.ApCompact.productDistanceType.{u}
abbrev productDistanceSummableType := OrdinaryV89.ApCompact.productDistanceSummableType.{u}
abbrev compactProductType := OrdinaryV89.ApCompact.compactProductType.{u}
abbrev uniformContinuousType := OrdinaryV89.ApCompact.uniformContinuousType.{u,v}

noncomputable abbrev productDistanceValue : productDistanceType.{u} :=
  @OrdinaryV89.ApCompact.productDistanceValue

abbrev existsPartitionsType := OrdinaryV89.ApPartitions.existsPartitionsType.{u}
abbrev existsRepresentativesType := OrdinaryV89.ApPartitions.existsRepresentativesType.{u}
abbrev existsSamplingType := OrdinaryV89.ApPartitions.existsSamplingType.{u,v}
abbrev sampleLawProbabilityType := OrdinaryV89.ApPartitions.sampleLawProbabilityType.{u,v}
abbrev sampleIndexMassType := OrdinaryV89.ApPartitions.sampleIndexMassType.{u,v}
abbrev sampleEndpointsNullType := OrdinaryV89.ApPartitions.sampleEndpointsNullType.{u,v}
abbrev sampleEstimateType := OrdinaryV89.ApPartitions.sampleEstimateType.{u,v,w}
abbrev measureEstimateType := OrdinaryV89.ApPartitions.measureEstimateType.{u,w}

abbrev partitionSubsequenceType := OrdinaryV89.ApLimits.partitionSubsequenceType.{u}
abbrev weakSubsequenceType := OrdinaryV89.ApLimits.weakSubsequenceType.{u}
abbrev continuousIntegralUniqueType := OrdinaryV89.ApLimits.continuousIntegralUniqueType.{u}
abbrev portmanteauType := OrdinaryV89.ApLimits.portmanteauType.{u}
abbrev dyadicPartitionsType := OrdinaryV89.ApLimits.dyadicPartitionsType
abbrev halfCellFailureType := OrdinaryV89.ApLimits.halfCellFailureType

end Specs.ShiftLimits.Classical.CompactLaws
