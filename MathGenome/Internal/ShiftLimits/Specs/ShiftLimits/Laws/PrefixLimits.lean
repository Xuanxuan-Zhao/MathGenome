import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.ProductConvergence
import Mathlib.MeasureTheory.Measure.Prokhorov

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology ENNReal

namespace ShiftLimits.PrefixLimitsSpec

open ProcessSpec

/-- Translating the integers sampled by the uniform prefix changes a bounded mean
by at most the contribution of the two endpoints for each unit of translation. -/
def translationStatement : Prop :=
  ∀ (N : ℕ+) (b : ℤ) (f : ℤ → ℝ) (M : ℝ), (∀ i, ‖f i‖ ≤ M) →
    ‖(∫ n : ℕ, f ((n : ℤ) + b) ∂(uniformPrefix N : Measure ℕ)) -
      (∫ n : ℕ, f (n : ℤ) ∂(uniformPrefix N : Measure ℕ))‖ ≤
      2 * (b.natAbs : ℝ) * M / (N : ℕ)

/-- Two rows agreeing throughout the prefix can disagree on a finite observation
only when some sampled site is outside that prefix. -/
def boundaryStatement : Prop :=
  ∀ {E : Type*} (a a' : Path E) (N : ℕ+) (H : Finset ℤ),
    (∀ i ∈ Icc (1 : ℤ) ((N : ℕ) : ℤ), a i = a' i) →
    (uniformPrefix N : Measure ℕ)
      {n | finiteProjection H (shiftedRow a n) ≠ finiteProjection H (shiftedRow a' n)} ≤
      (2 * (∑ h ∈ H, h.natAbs) : ℕ) / ((N : ℕ) : ℝ≥0∞)

/-- Any weak limit of rows sampled on growing prefixes is stationary. -/
def stationaryStatement : Prop :=
  ∀ {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (rows : ℕ → Path E) (N : ℕ → ℕ+) (μ : ProcessLaw E),
    IsShiftLimitAlong rows N μ → Stationary μ

/-- Changes outside the prefix preserve the limit, including changes solely
at nonpositive sites. The alphabet may itself be a countable joint alphabet. -/
def conventionStatement : Prop :=
  ∀ {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (rows rows' : ℕ → Path E) (N : ℕ → ℕ+) (μ : ProcessLaw E),
    (∀ j i, i ∈ Icc (1 : ℤ) (((N j : ℕ) : ℤ)) → rows j i = rows' j i) →
    (IsShiftLimitAlong rows N μ ↔ IsShiftLimitAlong rows' N μ)

/-- From any growing sequence of cutoffs on a compact metrizable alphabet one
can extract a subsequence whose laws converge to a stationary process. -/
def subsequenceStatement : Prop :=
  ∀ {E : Type*} [TopologicalSpace E] [MetrizableSpace E] [CompactSpace E]
    [MeasurableSpace E] [BorelSpace E] (rows : ℕ → Path E) (N : ℕ → ℕ+),
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    ∃ (φ : ℕ → ℕ) (μ : ProcessLaw E), StrictMono φ ∧
      IsShiftLimitAlong (rows ∘ φ) (N ∘ φ) μ ∧ Stationary μ

/-- Simultaneous sampling gives a stationary joint limit on a further subsequence
and retains each component law that already converges along the input cutoffs. -/
def jointSubsequenceStatement : Prop :=
  ∀ {ι : Type*} [Countable ι] {E : ι → Type*}
    [∀ a, TopologicalSpace (E a)] [∀ a, MetrizableSpace (E a)] [∀ a, CompactSpace (E a)]
    [∀ a, MeasurableSpace (E a)] [∀ a, BorelSpace (E a)]
    (rows : ℕ → ∀ a, Path (E a)) (N : ℕ → ℕ+),
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    ∃ (φ : ℕ → ℕ) (μ : JointLaw E), StrictMono φ ∧
      IsShiftLimitAlong (fun j => jointPath (rows (φ j))) (N ∘ φ) μ ∧ Stationary μ ∧
      ∀ (a : ι) (ν : ProcessLaw (E a)),
        IsShiftLimitAlong (fun j => rows j a) N ν → processMarginal a μ = ν

end ShiftLimits.PrefixLimitsSpec
