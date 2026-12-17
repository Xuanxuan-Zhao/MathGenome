import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JumpLaw
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.FactorialIntensity
import Mathlib.Topology.UniformSpace.UniformConvergence

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace ComplexShiftLimits.SmallPartMomentsSpec

open NoiseDataSpec (Angle JumpMeasure principalAngle sizeIntensity stepMarkMeasure angleCentre)
open NoiseSpec (PartSize IsIntervalStepMark poissonDirichletOne)
open ShiftLimits.ListsSpec (LengthSequence)

noncomputable section

def smallMark (K : PartSize → Circle) (δ : ℝ) (x : PartSize) : Circle :=
  if (x : ℝ) ≤ δ then K x else 1

def smallSum (K : PartSize → Circle) (δ s : ℝ) (a : LengthSequence) : ℝ :=
  ∑ᶠ i : ℕ, (principalAngle (NoiseSpec.extendMark (smallMark K δ) (s * a i)) : ℝ)

def smallIntensity (K : PartSize → Circle) (δ : ℝ) : Measure NoiseDataSpec.MarkedPart :=
  (stepMarkMeasure K).restrict {u | (u.1 : ℝ) ≤ δ}

/-- The nonzero values of the truncated angle step. Equal angles are grouped
into one cell, since their disjoint Poisson counts add. -/
def smallAngles (K : PartSize → Circle) (δ : ℝ) : Finset Angle := by
  classical
  exact if h : (Set.range (principalAngle ∘ smallMark K δ) ∩ {u | (u : ℝ) ≠ 0}).Finite
    then h.toFinset else ∅

/-- The intensity of the cell belonging to a nonzero jump. -/
def smallRate (K : PartSize → Circle) (δ : ℝ) (u : Angle) : ℝ≥0 :=
  (sizeIntensity {x | principalAngle (smallMark K δ x) = u}).toNNReal

def smallPoisson (K : PartSize → Circle) (δ : ℝ) : Measure (smallAngles K δ → ℕ) :=
  Measure.pi (fun u => poissonMeasure (smallRate K δ u))

def smallPoissonSum (K : PartSize → Circle) (δ : ℝ)
    (c : smallAngles K δ → ℕ) : ℝ :=
  ∑ u : smallAngles K δ, ((u : Angle) : ℝ) *
    ((c u : ℝ) - (smallRate K δ u : ℝ))

def smallEnergy (K : PartSize → Circle) (δ : ℝ) : JumpMeasure :=
  ∑ u : smallAngles K δ,
    (smallRate K δ u * ⟨((u : Angle) : ℝ) ^ 2, sq_nonneg _⟩) •
      JumpLawSpec.angleDirac u

def smallPoissonMGF (K : PartSize → Circle) (δ : ℝ) (z : ℂ) : ℂ :=
  ∫ c, Complex.exp (z * (smallPoissonSum K δ c : ℂ)) ∂smallPoisson K δ

def smallEnergyStatement : Prop :=
  ∀ {K : PartSize → Circle}, IsIntervalStepMark K → ∀ δ : ℝ,
    (smallEnergy K δ : Measure Angle) =
      ((smallIntensity K δ).withDensity
        (fun u => ENNReal.ofReal ((u.2 : ℝ) ^ 2))).map Prod.snd

def smallPoissonMGFStatement : Prop :=
  ∀ (K : PartSize → Circle) (δ : ℝ) (z : ℂ),
    smallPoissonMGF K δ z = Complex.exp (NoiseDataSpec.jumpExponent (smallEnergy K δ) z)

def smallPartMomentsStatement : Prop :=
  ∀ {K : PartSize → Circle}, IsIntervalStepMark K →
    ∀ (δ α s : ℝ) (k : ℕ), 0 < δ → 0 < α → s ∈ Icc α 1 → (k : ℝ) * δ < α →
      ∀ l ≤ k,
        (∫ a, (smallSum K δ s a - angleCentre (smallIntensity K δ)) ^ l
          ∂(poissonDirichletOne : Measure LengthSequence)) =
        ∫ c, smallPoissonSum K δ c ^ l ∂smallPoisson K δ

/-- The exponents from the Poisson formula are logarithms of the exponential
moments normalized to vanish at zero. They converge uniformly on each compact
set when the small-size angle energy marginals converge weakly. -/
def smallPoissonLogMGFLimitStatement : Prop :=
  ∀ (K : ℕ → PartSize → Circle) (δ : ℕ → ℝ) (B : JumpMeasure),
    (∀ j, IsIntervalStepMark (K j)) →
    Tendsto (fun j => smallEnergy (K j) (δ j)) atTop (𝓝 B) →
    ∀ C : Set ℂ, IsCompact C →
      TendstoUniformlyOn (fun j => NoiseDataSpec.jumpExponent (smallEnergy (K j) (δ j)))
        (NoiseDataSpec.jumpExponent B) atTop C

/-- The conclusion holds on every compact set of complex arguments. The
hypothesis is weak convergence of the small-size angle energy marginals. -/
def smallPoissonMGFLimitStatement : Prop :=
  ∀ (K : ℕ → PartSize → Circle) (δ : ℕ → ℝ) (B : JumpMeasure),
    (∀ j, IsIntervalStepMark (K j)) →
    Tendsto (fun j => smallEnergy (K j) (δ j)) atTop (𝓝 B) →
    ∀ C : Set ℂ, IsCompact C →
      TendstoUniformlyOn (fun j => smallPoissonMGF (K j) (δ j))
        (fun z => Complex.exp (NoiseDataSpec.jumpExponent B z)) atTop C

end

end ComplexShiftLimits.SmallPartMomentsSpec
