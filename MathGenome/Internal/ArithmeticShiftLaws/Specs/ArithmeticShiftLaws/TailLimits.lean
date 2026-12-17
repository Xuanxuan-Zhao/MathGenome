import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.TailCriteria
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ScaleReadings
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Notation
import Mathlib.MeasureTheory.Constructions.Polish.Basic

open Filter MeasureTheory TopologicalSpace
open scoped Topology ENNReal MeasureTheory ProbabilityTheory

namespace ArithmeticShiftLaws.TailLimitsSpec

noncomputable section

/-- The successive tail bound, with eventual probability bounds at each fixed truncation level. -/
def VanishingErrors {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
    (ρ : ∀ j, ProbabilityMeasure (Ω j)) {E : Type*} [PseudoMetricSpace E]
    (Y : ∀ j, Ω j → E) (T : ℕ → ∀ j, Ω j → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ η : ℝ≥0∞, 0 < η →
    ∀ᶠ D in atTop, ∀ᶠ j in atTop,
      (ρ j : Measure (Ω j)) {x | ε < dist (Y j x) (T D j x)} ≤ η

/-- One lower cutoff works for every larger fixed upper endpoint. -/
def VanishingSubtails {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
    (ρ : ∀ j, ProbabilityMeasure (Ω j)) {E : Type*} [PseudoMetricSpace E]
    (T : ℕ → ∀ j, Ω j → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ η : ℝ≥0∞, 0 < η →
    ∀ᶠ D in atTop, ∀ K ≥ D, ∀ᶠ j in atTop,
      (ρ j : Measure (Ω j)) {x | ε < dist (T K j x) (T D j x)} ≤ η

def CauchyInProbability {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    (μ : Measure Ω) (T : ℕ → Ω → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ η : ℝ≥0∞, 0 < η →
    ∃ D : ℕ, ∀ K ≥ D, ∀ L ≥ D, μ {x | ε < dist (T K x) (T L x)} ≤ η

/-- The sum includes precisely the lifts with positive divisor at most the cutoff. -/
def liftSum (J : ℕ → ℂ) (D : ℕ) (x : ℕ+ → ℂ) : ℂ :=
  ∑ d ∈ Finset.range (D + 1), if h : 0 < d then J d * x ⟨d, h⟩ else 0

set_option linter.checkUnivs false

abbrev VanishingErrorsType := type_of% @VanishingErrors
abbrev VanishingSubtailsType := type_of% @VanishingSubtails
abbrev CauchyInProbabilityType := type_of% @CauchyInProbability
abbrev liftSumType := type_of% @liftSum

def continuous_liftSumStatement : Prop :=
  ∀ (J : ℕ → ℂ) (D : ℕ), Continuous (liftSum J D)

def liftSum_divisibilityStatement : Prop :=
  ∀ (J f : ℕ → ℂ) (m : ℕ+) (D n : ℕ), 0 < n →
    liftSum J D (fun d => ShiftLawSpec.divisibilityLift (m * d) f n) =
      ShiftLawSpec.divisibilityLift m (TailCriteriaSpec.truncatedConvolution J f D) n

def tailEvents_iffStatement : Prop :=
  ∀ (N : ℕ → ℕ) (hN : ∀ j, 0 < N j) (E : ℕ → ℕ → Set ℕ),
    TailCriteriaSpec.TailEventsNegligible N E ↔
      ∀ η : ℝ≥0∞, 0 < η → ∀ᶠ D in atTop, ∀ᶠ j in atTop,
        (CoreSpec.uniformPrefix (N j) (hN j) : Measure ℕ) (E j D) ≤ η

def cauchy_of_subtailsStatement : Prop :=
  ∀ {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (ρ : ∀ j, ProbabilityMeasure (Ω j)) (μ : ProbabilityMeasure X)
    (B : ∀ j, Ω j → X) (T : ℕ → X → ℂ),
    (∀ j, Measurable (B j)) → (∀ D, Continuous (T D)) →
    Tendsto (fun j => (ρ j).map (B j)) atTop (𝓝 μ) →
    VanishingSubtails ρ (fun D j x => T D (B j x)) →
    CauchyInProbability (μ : Measure X) T

def exists_probabilityLimitStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : ProbabilityMeasure Ω) (T : ℕ → Ω → ℂ),
    (∀ D, Measurable (T D)) → CauchyInProbability (μ : Measure Ω) T →
    ∃ L : Ω → ℂ, Measurable L ∧ TendstoInMeasure (μ : Measure Ω) T atTop L

/-- Convergence of the entire countable family follows from convergence with
the same marks of each finite projection. -/
def tendsto_of_finiteProjectionsStatement : Prop :=
  ∀ {M I E : Type*} [TopologicalSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    [SecondCountableTopology M] [PseudoMetrizableSpace M] [Countable I] [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [SecondCountableTopology E] [PseudoMetrizableSpace E]
    (ρ : ℕ → ProbabilityMeasure (M × (I → E))) (μ : ProbabilityMeasure (M × (I → E))),
    (∀ K : Finset I,
      let p : M × (I → E) → M × (K → E) := fun x => (x.1, fun i => x.2 i)
      Tendsto (fun j => (ρ j).map p) atTop (𝓝 (μ.map p))) →
    Tendsto ρ atTop (𝓝 μ)

/-- Finite families can test individual lifts, including when each position
has infinitely many lifts. Regrouping retains every lift and the same marks. -/
def tendsto_of_finiteLiftProjectionsStatement : Prop :=
  ∀ {M S A : Type*} [TopologicalSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    [SecondCountableTopology M] [PseudoMetrizableSpace M] [Countable S] [Countable A]
    (ρ : ℕ → ProbabilityMeasure (M × (S × A → ℂ)))
    (μ : ProbabilityMeasure (M × (S × A → ℂ))),
    (∀ K : Finset (S × A),
      let p : M × (S × A → ℂ) → M × (K → ℂ) := fun x => (x.1, fun i => x.2 i)
      Tendsto (fun j => (ρ j).map p) atTop (𝓝 (μ.map p))) →
    let group : M × (S × A → ℂ) → M × (S → A → ℂ) :=
      fun x => (x.1, fun s a => x.2 (s, a))
    Tendsto (fun j => (ρ j).map group) atTop (𝓝 (μ.map group))

/-- The retained data include the marks and all lift families. Each convolution
limit is a measurable function of the lift family at its own site. -/
def extendLiftLimitsStatement : Prop :=
  ∀ {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
    {M S V I : Type*} [TopologicalSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    [SecondCountableTopology M] [PseudoMetrizableSpace M]
    [Countable S] [TopologicalSpace V] [MeasurableSpace V] [OpensMeasurableSpace V]
    [SecondCountableTopology V] [PseudoMetrizableSpace V] [Countable I]
    (ρ : ∀ j, ProbabilityMeasure (Ω j)) (μ : ProbabilityMeasure (M × (S → V)))
    (B : ∀ j, Ω j → M × (S → V)) (site : I → S)
    (T : I → ℕ → V → ℂ) (Y : I → ∀ j, Ω j → ℂ),
    (∀ j, Measurable (B j)) → (∀ i D, Continuous (T i D)) →
    (∀ i j, Measurable (Y i j)) →
    Tendsto (fun j => (ρ j).map (B j)) atTop (𝓝 μ) →
    (∀ i, VanishingSubtails ρ (fun D j x => T i D ((B j x).2 (site i)))) →
    (∀ i, VanishingErrors ρ (Y i) (fun D j x => T i D ((B j x).2 (site i)))) →
    ∃ L : I → V → ℂ, (∀ i, Measurable (L i)) ∧
      (∀ i, TendstoInMeasure (μ : Measure (M × (S → V)))
        (fun D x => T i D (x.2 (site i))) atTop (fun x => L i (x.2 (site i)))) ∧
      Tendsto (fun j => (ρ j).map (fun x => (B j x, fun i => Y i j x))) atTop
        (𝓝 (μ.map (fun x => (x, fun i => L i (x.2 (site i))))))

/-- Conditional probabilities of finite intersections factor over the given background. -/
def ConditionalProduct {Ω S : Type*} {V : S → Type*}
    [MeasurableSpace Ω] [∀ s, MeasurableSpace (V s)]
    (m : MeasurableSpace Ω) (μ : Measure Ω) (X : ∀ s, Ω → V s) : Prop :=
  ∀ (K : Finset S) (A : ∀ s, Set (V s)), (∀ s ∈ K, MeasurableSet (A s)) →
    μ⟦⋂ s ∈ K, (X s) ⁻¹' A s | m⟧ =ᵐ[μ]
      ∏ s ∈ K, μ⟦(X s) ⁻¹' A s | m⟧

abbrev ConditionalProductType := type_of% @ConditionalProduct

/-- The finite conditional product rule persists under measurable processing
of each site's family, including countable output families at a site. -/
def localMaps_condIndepStatement : Prop :=
  ∀ {Ω S : Type*} {V W : S → Type*} [mΩ : MeasurableSpace Ω]
    [∀ s, MeasurableSpace (V s)] [∀ s, MeasurableSpace (W s)]
    (m : MeasurableSpace Ω) (_hm : m ≤ mΩ) (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : ∀ s, Ω → V s) (L : ∀ s, V s → W s),
    (∀ s, Measurable (X s)) → (∀ s, Measurable (L s)) →
    ConditionalProduct m μ X → ConditionalProduct m μ (fun s => L s ∘ X s)

end
end ArithmeticShiftLaws.TailLimitsSpec
