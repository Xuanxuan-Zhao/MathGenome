import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.InvariantData
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

open Filter Function MeasureTheory
open scoped Topology

namespace ArithmeticShiftLaws.DiffuseAveragesSpec

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The mean of the first H translates of a circle-valued observable, in ℂ. -/
def shiftAverage (S : Ω → Ω) (V : Ω → Circle) (H : ℕ) (x : Ω) : ℂ :=
  (H : ℂ)⁻¹ * ∑ j ∈ Finset.range H, (V (S^[j] x) : ℂ)

/-- The given order of multiplicative difference is invariant modulo null sets
and its distribution has no atoms. -/
def diffuseHighestDifference (μ : Measure Ω) (S : Ω → Ω) (d : ℕ)
    (V : Ω → Circle) : Prop :=
  let A := InvariantDataSpec.iteratedDifference S d V
  A ∘ S =ᵐ[μ] A ∧ NullSingletonClass (μ.map A)

abbrev shiftAverageType := type_of% @shiftAverage
abbrev diffuseHighestDifferenceType := type_of% @diffuseHighestDifference

universe u

def diffuseGeometricBase : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω},
  ∀ (S : Ω → Ω) (V : Ω → Circle), MeasurePreserving S μ μ → AEMeasurable V μ →
    diffuseHighestDifference μ S 1 V →
    ∀ᵐ x ∂μ, Tendsto (fun H => shiftAverage S V H x) atTop (𝓝 0)

def diffuseLag : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω},
  ∀ (S : Ω → Ω) (V : Ω → Circle) (d l : ℕ), 0 < l →
    MeasurePreserving S μ μ → AEMeasurable V μ →
    diffuseHighestDifference μ S (d + 2) V →
    (InvariantDataSpec.iteratedDifference S (d + 1)
        (InvariantDataSpec.lagDifference S l V) =ᵐ[μ]
      fun x => InvariantDataSpec.iteratedDifference S (d + 2) V x ^ l) ∧
    diffuseHighestDifference μ S (d + 1) (InvariantDataSpec.lagDifference S l V)

def diffuseEigenphase : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω},
  ∀ (S : Ω → Ω) (V W : Ω → Circle) (c : Circle) (d : ℕ), 0 < d →
    MeasurePreserving S μ μ → AEMeasurable V μ →
    (W ∘ S =ᵐ[μ] fun x => c * W x) →
    diffuseHighestDifference μ S d V →
    diffuseHighestDifference μ S d (V * W)

def diffuseInvariantPhase : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω},
  ∀ (S : Ω → Ω) (V W : Ω → Circle) (d : ℕ), 0 < d →
    MeasurePreserving S μ μ → AEMeasurable V μ →
    W ∘ S =ᵐ[μ] W → diffuseHighestDifference μ S d V →
    diffuseHighestDifference μ S d (V * W)

/-- The squared L² norms of the bounded averages tend to zero. -/
def diffuseAverageL2 : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ],
  ∀ (S : Ω → Ω) (V : Ω → Circle) (d : ℕ), 0 < d →
    MeasurePreserving S μ μ → AEMeasurable V μ →
    diffuseHighestDifference μ S d V →
    Tendsto (fun H => ∫ x, ‖shiftAverage S V H x‖ ^ 2 ∂μ) atTop (𝓝 0)

def diffuseIntegralZero : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ],
  ∀ (S : Ω → Ω) (V : Ω → Circle) (d : ℕ), 0 < d →
    MeasurePreserving S μ μ → AEMeasurable V μ →
    diffuseHighestDifference μ S d V → (∫ x, (V x : ℂ) ∂μ) = 0

def diffuseLagCorrelations : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ],
  ∀ (S : Ω → Ω) (V : Ω → Circle) (d l : ℕ), 0 < l →
    MeasurePreserving S μ μ → AEMeasurable V μ →
    diffuseHighestDifference μ S (d + 2) V →
    (∫ x, (InvariantDataSpec.lagDifference S l V x : ℂ) ∂μ) = 0

def diffuseAverageNormSquared : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ],
  ∀ (S : Ω → Ω) (V : Ω → Circle) (d H : ℕ), 0 < H →
    MeasurePreserving S μ μ → AEMeasurable V μ →
    diffuseHighestDifference μ S (d + 2) V →
    (∫ x, ‖shiftAverage S V H x‖ ^ 2 ∂μ) = (H : ℝ)⁻¹

/-- A bounded invariant coefficient may be included inside the averages. -/
def diffuseWeightedAverageL2 : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ],
  ∀ (S : Ω → Ω) (V : Ω → Circle) (b : Ω → ℂ) (d : ℕ), 0 < d →
    MeasurePreserving S μ μ → AEMeasurable V μ →
    diffuseHighestDifference μ S d V →
    AEMeasurable b μ → b ∘ S =ᵐ[μ] b → (∃ C : ℝ, ∀ᵐ x ∂μ, ‖b x‖ ≤ C) →
    Tendsto (fun H : ℕ => ∫ x, ‖(H : ℂ)⁻¹ *
      ∑ j ∈ Finset.range H, b (S^[j] x) * (V (S^[j] x) : ℂ)‖ ^ 2 ∂μ)
      atTop (𝓝 0)

end

end ArithmeticShiftLaws.DiffuseAveragesSpec
