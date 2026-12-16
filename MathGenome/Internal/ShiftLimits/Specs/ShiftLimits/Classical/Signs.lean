import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SignExamples

open Filter MeasureTheory ProbabilityTheory OrdinaryV89
open scoped Topology BigOperators ENNReal

namespace ShiftLimits.Classical.SignsSpec

open SingleSignSpec SignSymmetrySpec
open SignExamplesSpec (ClassicalTargets noObservations parityForms parityLiouville
  parityMagnitudeLaw unitEvent)
open SignLawSpec (reciprocal)
open ApDisintegration.Specs (Disintegrates)

universe u

noncomputable section

/-- The source's prefix law on samples indexed by (1,ldots,N).
At the unused cutoff zero this takes the law at cutoff one. -/
def prefixLaw {Ω : Type*} [MeasurableSpace Ω] (sample : ℕ → Ω) (N : ℕ) :
    ProbabilityMeasure Ω :=
  empiricalLaw sample (N - 1)

def prefixLawFormulaStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (sample : ℕ → Ω) (N : ℕ), 0 < N →
    (prefixLaw sample N : Measure Ω) =
      (N : ℝ≥0∞)⁻¹ • ∑ n ∈ LocalUniformity.initialSegment N, Measure.dirac (sample n)

/-- The finite sign symmetrization in the piecewise test of Corollary 7.6. -/
def independentSignsStatement : Prop :=
  ∀ (r : ℕ) (B : AffineObservations r), RealTargets B →
    Function.Injective (fun i => (B.forms i).ratio) → (∀ i, E (B.factors i)) →
    SignTest.{u} B

def singleTargetConverseStatement : Prop :=
  ∀ B : AffineObservations 1, RealTargets B →
    (∀ L : AffineForm, SignTest.{u} { B with forms := fun _ => L }) →
    E (B.factors 0)

/-- Symmetrizing any fixed-orbit joint limit preserves that limit. -/
def empiricalSignLawStatement : Prop :=
  ∀ (r : ℕ) (B : AffineObservations r), RealTargets B →
    Function.Injective (fun i => (B.forms i).ratio) → (∀ i, E (B.factors i)) →
    ∀ (k : ℕ) (Z : AffineObservations k),
      (∀ i j, (B.forms i).ratio ≠ (Z.forms j).ratio) →
      ∀ (Y : Type u) [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
        [MeasurableSpace Y] [BorelSpace Y]
        (T : Y → Y), Continuous T → LocalUniformity.HasZeroOrbitBallEntropy T →
        ∀ (y : Y) (μ : ProbabilityMeasure (SignVector r × ((Fin k → ↥K) × Y)))
          (l : Filter ℕ) [l.NeBot], l ≤ atTop →
          Tendsto (prefixLaw (fun n => (targetPoint B n, Z.point n, (T^[n]) y))) l (𝓝 μ) →
          (μ : Measure _) = ((2 : ℝ≥0∞) ^ r)⁻¹ •
            ∑ s ∈ (Finset.univ : Finset (Fin r)).powerset,
              Measure.map (fun z : SignVector r × ((Fin k → ↥K) × Y) =>
                (assignSigns s (magnitude z.1), z.2)) (μ : Measure _)

/-- The conditional law of the targets for any fixed-orbit joint limit. -/
def ConditionalSigns {r : ℕ} (B : AffineObservations r) : Prop :=
  ∀ (k : ℕ) (Z : AffineObservations k),
    (∀ i j, (B.forms i).ratio ≠ (Z.forms j).ratio) →
    ∀ (Y : Type u) [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
      [MeasurableSpace Y] [BorelSpace Y]
      (T : Y → Y), Continuous T → LocalUniformity.HasZeroOrbitBallEntropy T →
      ∀ (y : Y) (μ : ProbabilityMeasure (SignVector r × ((Fin k → ↥K) × Y)))
        (l : Filter ℕ) [l.NeBot], l ≤ atTop →
        Tendsto (prefixLaw (fun n => (targetPoint B n, Z.point n, (T^[n]) y))) l (𝓝 μ) →
        ∃ κ : Kernel ((Fin r → Magnitude) × ((Fin k → ↥K) × Y)) (SignVector r),
          IsMarkovKernel κ ∧
          Disintegrates (μ : Measure _) (fun p => (magnitude p.1, p.2)) Prod.fst κ ∧
          ∀ p, κ p = Measure.pi (fun i : Fin r =>
            (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (positivePoint (p.1 i)) +
              Measure.dirac (negative (positivePoint (p.1 i)))))

def conditionalSignLawStatement : Prop :=
  ∀ (r : ℕ) (B : AffineObservations r), RealTargets B →
    Function.Injective (fun i => (B.forms i).ratio) → (∀ i, E (B.factors i)) →
    ConditionalSigns.{u} B

def MagnitudeLaw {r : ℕ} (B : AffineObservations r) : Prop :=
  ∃ μ : ProbabilityMeasure (Fin r → Magnitude),
    Tendsto (prefixLaw (fun n => magnitude (targetPoint B n))) atTop (𝓝 μ)

def TargetLaw {r : ℕ} (B : AffineObservations r) : Prop :=
  ∃ μ : ProbabilityMeasure (SignVector r),
    Tendsto (prefixLaw (fun n => targetPoint B n)) atTop (𝓝 μ)

def unobservedLawsStatement : Prop :=
  (∀ (r : ℕ) (B : AffineObservations r), RealTargets B → MagnitudeLaw B) ∧
  (∀ (r : ℕ) (B : AffineObservations r), RealTargets B →
    Function.Injective (fun i => (B.forms i).ratio) → (∀ i, E (B.factors i)) → TargetLaw B)

/-- The unobserved target law is the mixture of the independent sign laws over
the limiting distribution of the magnitudes. -/
def unobservedSignMixtureStatement : Prop :=
  ∀ (r : ℕ) (B : AffineObservations r), RealTargets B →
    Function.Injective (fun i => (B.forms i).ratio) → (∀ i, E (B.factors i)) →
    ∃ (μ : ProbabilityMeasure (Fin r → Magnitude)) (ν : ProbabilityMeasure (SignVector r)),
      Tendsto (prefixLaw (fun n => magnitude (targetPoint B n))) atTop (𝓝 μ) ∧
      Tendsto (prefixLaw (fun n => targetPoint B n)) atTop (𝓝 ν) ∧
      (ν : Measure _) = ((2 : ℝ≥0∞) ^ r)⁻¹ •
        ∑ s ∈ (Finset.univ : Finset (Fin r)).powerset, Measure.map (assignSigns s) (μ : Measure _)

def classicalSignsStatement : Prop :=
  ∀ (r : ℕ) (B : AffineObservations r), ClassicalTargets B →
    Function.Injective (fun i => (B.forms i).ratio) →
    SignTest.{u} B ∧ ConditionalSigns.{u} B ∧ MagnitudeLaw B ∧ TargetLaw B

def parityLiouvillePropertiesStatement : Prop :=
  OneBounded parityLiouville ∧ Multiplicative parityLiouville ∧
    (∀ n : ℕ, 0 < n → (parityLiouville n).im = 0) ∧ E parityLiouville

def parityMagnitudeDependenceStatement : Prop :=
  ∃ B : AffineObservations 2, B.forms = parityForms ∧ B.factors = (fun _ => parityLiouville) ∧
    Tendsto (prefixLaw (fun n => magnitude (targetPoint B n))) atTop (𝓝 parityMagnitudeLaw) ∧
    (∀ n : ℕ, 0 < n → ∀ i, 0 < (magnitude (targetPoint B n) i).val) ∧
    (∀ i, (parityMagnitudeLaw : Measure _) (unitEvent i) = (2 : ℝ≥0∞)⁻¹) ∧
    (parityMagnitudeLaw : Measure _) (unitEvent 0 ∩ unitEvent 1) = 0 ∧
    (parityMagnitudeLaw : Measure _) (unitEvent 0 ∩ unitEvent 1) ≠
      (parityMagnitudeLaw : Measure _) (unitEvent 0) * (parityMagnitudeLaw : Measure _) (unitEvent 1) ∧
    (∀ᵐ m ∂(parityMagnitudeLaw : Measure (Fin 2 → Magnitude)), ∀ i, 0 < (m i).val)

def parityConditionalSignsStatement : Prop :=
  ∃ B : AffineObservations 2, B.forms = parityForms ∧ B.factors = (fun _ => parityLiouville) ∧
    ∃ μ : ProbabilityMeasure (SignVector 2 × ((Fin 0 → ↥K) × PUnit.{1})),
      Tendsto (prefixLaw (fun n => (targetPoint B n, noObservations.point n, PUnit.unit)))
        atTop (𝓝 μ) ∧
      μ.map (fun p => magnitude p.1) = parityMagnitudeLaw ∧
      ∃ κ : Kernel ((Fin 2 → Magnitude) × ((Fin 0 → ↥K) × PUnit.{1})) (SignVector 2),
        IsMarkovKernel κ ∧
        Disintegrates (μ : Measure _) (fun p => (magnitude p.1, p.2)) Prod.fst κ ∧
        ∀ p, κ p = Measure.pi (fun i : Fin 2 =>
          (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (positivePoint (p.1 i)) +
            Measure.dirac (negative (positivePoint (p.1 i)))))

def positiveTargetZeroLimitStatement : Prop :=
  CompletelyMultiplicative reciprocal ∧ E reciprocal ∧
    (∀ n : ℕ, 0 < n → 0 < (reciprocal n).re ∧ (reciprocal n).im = 0) ∧
    ∃ hb : OneBounded reciprocal,
      Tendsto (prefixLaw (fun n => signedPoint reciprocal hb (n : ℤ))) atTop
        (𝓝 (⟨Measure.dirac (⟨0, by norm_num⟩ : SignedUnit), inferInstance⟩ :
          ProbabilityMeasure SignedUnit))

/-- The fair law on the two unit phases (1,-1) has zero conditional first
moment given the trivial observation and fails rotation invariance. -/
def zeroMomentNonuniformPhaseStatement : Prop :=
  SignLawSpec.zeroMomentNonuniformPhaseStatement

end

end ShiftLimits.Classical.SignsSpec
