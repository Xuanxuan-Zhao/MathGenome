import MathGenome.Internal.FourierSobolev.Specs.P102.U2.WeakNorms
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Shared data for the real interpolation and Lorentz space results in
AN06 (paper.tex, Sections 1.4 and 8.3). The sizes take values in `ℝ≥0∞`. -/

open MeasureTheory Set
open scoped ENNReal

namespace AN06.Interpolation.RearrangementSpec

-- The domain and scalar types can be in independent universes.
set_option linter.checkUnivs false

abbrev DistributionType := ∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E],
  Measure X → (X → E) → ℝ → ℝ≥0∞

/-- The measure of the strict superlevel set of the norm. -/
noncomputable def distributionValue : DistributionType := @P102.U2.distribution

abbrev WeakSizeType := ∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E],
  Measure X → ℝ → (X → E) → ℝ≥0∞

/-- The distribution formula for the finite-exponent weak size, used for `1 ≤ p`. -/
noncomputable def weakSizeValue : WeakSizeType := @P102.U2.weakSize

abbrev RearrangementType := ∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E],
  Measure X → (X → E) → ℝ → ℝ≥0∞

/-- The decreasing rearrangement at a positive real scale `s`. The infimum
is taken in the extended nonnegative reals, with value `∞` on the empty set. -/
noncomputable def rearrangementValue {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] (μ : Measure X) (f : X → E) (s : ℝ) : ℝ≥0∞ :=
  sInf (ENNReal.ofReal '' {a : ℝ | 0 ≤ a ∧ distributionValue μ f a ≤ ENNReal.ofReal s})

abbrev LebesgueDecompositionType := ∀ {X E : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E], Measure X → ℝ≥0∞ → ℝ≥0∞ → (X → E) → (X → E) → (X → E) → Prop

/-- An endpoint decomposition of a representative of `f`. -/
def lebesgueDecompositionValue {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) (p₀ p₁ : ℝ≥0∞) (f g h : X → E) : Prop :=
  MemLp g p₀ μ ∧ MemLp h p₁ μ ∧ (fun x => g x + h x) =ᵐ[μ] f

abbrev MemLebesgueSumType := ∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E],
  Measure X → ℝ≥0∞ → ℝ≥0∞ → (X → E) → Prop

/-- Membership in the algebraic sum of the two spaces of a.e. classes. -/
def memLebesgueSumValue {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) (p₀ p₁ : ℝ≥0∞) (f : X → E) : Prop :=
  ∃ g h, lebesgueDecompositionValue μ p₀ p₁ f g h

abbrev LebesgueKType := ∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E],
  Measure X → ℝ≥0∞ → ℝ≥0∞ → (X → E) → ℝ → ℝ≥0∞

/-- The Lebesgue `K`-functional, used for `0 < t` and exponents in `[1, ∞]`.
An infinite exponent uses the essential-supremum branch of `eLpNorm`. -/
noncomputable def lebesgueKValue {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) (p₀ p₁ : ℝ≥0∞) (f : X → E) (t : ℝ) : ℝ≥0∞ :=
  sInf {cost | ∃ g h, lebesgueDecompositionValue μ p₀ p₁ f g h ∧
    cost = eLpNorm g p₀ μ + ENNReal.ofReal t * eLpNorm h p₁ μ}

abbrev DtOverTType := Measure ℝ

/-- The measure `dt/t` on the positive real half-line, viewed as a measure on `ℝ`. -/
noncomputable def dtOverTValue : DtOverTType :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity (fun t => ENNReal.ofReal (t⁻¹))

abbrev HalfLineNormType := ℝ≥0∞ → (ℝ → ℝ≥0∞) → ℝ≥0∞

/-- The extended `Lʳ(dt/t)` expression for a nonnegative profile, for `1 ≤ r`. -/
noncomputable def halfLineNormValue (r : ℝ≥0∞) (F : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  if r = ∞ then essSup F dtOverTValue
  else (∫⁻ t, F t ^ r.toReal ∂dtOverTValue) ^ (1 / r.toReal)

abbrev LorentzSizeType := ∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E],
  Measure X → ℝ → ℝ≥0∞ → (X → E) → ℝ≥0∞

/-- The Lorentz expression for finite `1 ≤ p` and `1 ≤ r ≤ ∞`. -/
noncomputable def lorentzSizeValue {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) (p : ℝ) (r : ℝ≥0∞) (f : X → E) : ℝ≥0∞ :=
  halfLineNormValue r (fun t => ENNReal.ofReal t ^ (1 / p) * rearrangementValue μ f t)

abbrev LorentzEndpointSizeType := ∀ {X E : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E], Measure X → (X → E) → ℝ≥0∞

/-- Ordinary essential-supremum size for the stated `p = ∞` endpoints. -/
noncomputable def lorentzEndpointSizeValue : LorentzEndpointSizeType :=
  @P102.U2.weakSizeInfinity

section Properties

def DistributionCongrAe : Prop :=
  ∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E],
    ∀ {μ : Measure X} {f g : X → E}, f =ᵐ[μ] g →
    distributionValue μ f = distributionValue μ g

def WeakSizeCongrAe : Prop :=
  ∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E],
    ∀ {μ : Measure X} {f g : X → E}, f =ᵐ[μ] g → ∀ p : ℝ,
    weakSizeValue μ p f = weakSizeValue μ p g

def RearrangementCongrAe : Prop :=
  ∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E],
    ∀ {μ : Measure X} {f g : X → E}, f =ᵐ[μ] g →
    rearrangementValue μ f = rearrangementValue μ g

def RearrangementAntitone : Prop :=
  ∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E],
    ∀ (μ : Measure X) (f : X → E), Antitone (rearrangementValue μ f)

def RearrangementMeasurable : Prop :=
  ∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E],
    ∀ (μ : Measure X) (f : X → E), Measurable (rearrangementValue μ f)

def MemLebesgueSumCongrAe : Prop :=
  ∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E],
    ∀ {μ : Measure X} {f g : X → E}, f =ᵐ[μ] g → ∀ p₀ p₁ : ℝ≥0∞,
    memLebesgueSumValue μ p₀ p₁ f ↔ memLebesgueSumValue μ p₀ p₁ g

def LebesgueKCongrAe : Prop :=
  ∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E],
    ∀ {μ : Measure X} {f g : X → E}, f =ᵐ[μ] g → ∀ p₀ p₁ : ℝ≥0∞,
    lebesgueKValue μ p₀ p₁ f = lebesgueKValue μ p₀ p₁ g

def LebesgueKFinite : Prop :=
  ∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E],
    ∀ (μ : Measure X) (p₀ p₁ : ℝ≥0∞) (f : X → E) (t : ℝ),
    lebesgueKValue μ p₀ p₁ f t < ∞ ↔ memLebesgueSumValue μ p₀ p₁ f

def LorentzSizeCongrAe : Prop :=
  ∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E],
    ∀ {μ : Measure X} {f g : X → E}, f =ᵐ[μ] g → ∀ (p : ℝ) (r : ℝ≥0∞),
    lorentzSizeValue μ p r f = lorentzSizeValue μ p r g

def LorentzEndpointSizeCongrAe : Prop :=
  ∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E],
    ∀ {μ : Measure X} {f g : X → E}, f =ᵐ[μ] g →
    lorentzEndpointSizeValue μ f = lorentzEndpointSizeValue μ g

def LorentzEndpointSizeEqELpNorm : Prop :=
  ∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E],
    ∀ {μ : Measure X} {f : X → E}, AEStronglyMeasurable f μ →
    lorentzEndpointSizeValue μ f = eLpNorm f ∞ μ

end Properties

end AN06.Interpolation.RearrangementSpec
