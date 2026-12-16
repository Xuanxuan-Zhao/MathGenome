import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Entropy.Arc

open MeasureTheory Set
open scoped BigOperators

namespace ShiftLimits.ArcConcavitySpec

open ArcSpec ProcessSpec

noncomputable section

/-- The Jensen gap for the Haar average of binary arc entropies. -/
def arcEntropyBarycentreGapStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (α : ℝ), IsArcLength α →
    ∀ (P : ProbabilityMeasure Ω) (Λ : Ω → ProbabilityMeasure Circle)
      (hΛ : AEMeasurable Λ (P : Measure Ω)),
    let ρ := barycentre P Λ hΛ
    (2 / Real.log 2) * (∫ ω, arcDistance α (Λ ω) ρ ^ 2 ∂(P : Measure Ω)) ≤
      arcEntropy α ρ - ∫ ω, arcEntropy α (Λ ω) ∂(P : Measure Ω)

/-- Equality holds exactly for random laws that are almost surely constant. -/
def arcEntropyBarycentreEqualityStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (α : ℝ), IsArcLength α →
    ∀ (P : ProbabilityMeasure Ω) (Λ : Ω → ProbabilityMeasure Circle)
      (hΛ : AEMeasurable Λ (P : Measure Ω)),
    let ρ := barycentre P Λ hΛ
    (arcEntropy α ρ = ∫ ω, arcEntropy α (Λ ω) ∂(P : Measure Ω)) ↔
      Λ =ᵐ[(P : Measure Ω)] fun _ => ρ

def arcEntropyStrictConcavityStatement : Prop :=
  ∀ (α : ℝ), IsArcLength α →
    ∀ {μ ν ρ : ProbabilityMeasure Circle}, μ ≠ ν →
    ∀ {t : ℝ}, 0 < t → t < 1 →
      (ρ : Measure Circle) =
        ENNReal.ofReal t • (μ : Measure Circle) +
          ENNReal.ofReal (1 - t) • (ν : Measure Circle) →
      t * arcEntropy α μ + (1 - t) * arcEntropy α ν < arcEntropy α ρ

/-- Finite mixtures use the masses of the singleton indices as weights. -/
def arcEntropyFiniteMixtureGapStatement : Prop :=
  ∀ {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (α : ℝ), IsArcLength α →
    ∀ (P : ProbabilityMeasure ι) (Λ : ι → ProbabilityMeasure Circle)
      (hΛ : AEMeasurable Λ (P : Measure ι)),
    let ρ := barycentre P Λ hΛ
    ((ρ : Measure Circle) = ∑ i, (P : Measure ι) {i} • (Λ i : Measure Circle)) ∧
      (2 / Real.log 2) *
          (∑ i, (P : Measure ι).real {i} * arcDistance α (Λ i) ρ ^ 2) ≤
        arcEntropy α ρ - ∑ i, (P : Measure ι).real {i} * arcEntropy α (Λ i)

def measurableRotateLawStatement : Prop :=
  ∀ μ : ProbabilityMeasure Circle, Measurable (fun v : Circle => rotateLaw v μ)

def arcEntropyRotationMixtureGapStatement : Prop :=
  ∀ (α : ℝ), IsArcLength α →
    ∀ (P μ : ProbabilityMeasure Circle)
      (h : AEMeasurable (fun v => rotateLaw v μ) (P : Measure Circle)),
    let ρ := barycentre P (fun v => rotateLaw v μ) h
    (2 / Real.log 2) * (∫ v, arcDistance α (rotateLaw v μ) ρ ^ 2 ∂(P : Measure Circle)) ≤
      arcEntropy α ρ - arcEntropy α μ

def arcEntropyRotationMixtureEqualityStatement : Prop :=
  ∀ (α : ℝ), IsArcLength α →
    ∀ (P μ : ProbabilityMeasure Circle)
      (h : AEMeasurable (fun v => rotateLaw v μ) (P : Measure Circle)),
    let ρ := barycentre P (fun v => rotateLaw v μ) h
    arcEntropy α ρ = arcEntropy α μ ↔
      (fun v => rotateLaw v μ) =ᵐ[(P : Measure Circle)] fun _ => ρ

def barycentreHaarRotationsStatement : Prop :=
  ∀ (μ : ProbabilityMeasure Circle)
    (h : AEMeasurable (fun v => rotateLaw v μ) (circleHaar : Measure Circle)),
    barycentre circleHaar (fun v => rotateLaw v μ) h = circleHaar

def arcEntropyHaarRotationGapStatement : Prop :=
  ∀ (α : ℝ), IsArcLength α → ∀ μ : ProbabilityMeasure Circle,
    (2 / Real.log 2) * arcDistance α μ circleHaar ^ 2 ≤
      arcEntropy α circleHaar - arcEntropy α μ

def arcEntropyHaarRotationEqualityStatement : Prop :=
  ∀ (α : ℝ), IsArcLength α → ∀ μ : ProbabilityMeasure Circle,
    arcEntropy α circleHaar = arcEntropy α μ ↔ μ = circleHaar

end

end ShiftLimits.ArcConcavitySpec
