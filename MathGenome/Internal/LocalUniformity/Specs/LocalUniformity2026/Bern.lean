import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Kernel.Defs

open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

namespace LocalUniformity.BernSpec

universe i o a

variable {ι : Type i} [Fintype ι] {Ω : Type o} [MeasurableSpace Ω]

/-- The absolute bound and total second moment apply to the actual summands. -/
def Bounds {E : Type*} [Norm E] (μ : Measure Ω) (Y : ι → Ω → E) (B v : ℝ) : Prop :=
  (∀ j, ∀ᵐ ω ∂μ, ‖Y j ω‖ ≤ B) ∧
    (∑ j, ∫ ω, ‖Y j ω‖ ^ 2 ∂μ) ≤ v

/-- In the degenerate cases the sum vanishes almost surely. -/
noncomputable def tailBound (factor c B v u : ℝ) : ℝ :=
  if B = 0 ∨ v = 0 then 0 else factor * Real.exp (-c * min (u ^ 2 / v) (u / B))

def RealEstimate (μ : Measure Ω) (Y : ι → Ω → ℝ) : Prop :=
  ∀ B v u : ℝ, 0 ≤ B → 0 ≤ v → 0 < u → Bounds μ Y B v →
    μ.real {ω | u < |∑ j, Y j ω|} ≤ tailBound 2 (1 / 8) B v u

def ComplexEstimate (μ : Measure Ω) (Y : ι → Ω → ℂ) : Prop :=
  ∀ B v u : ℝ, 0 ≤ B → 0 ≤ v → 0 < u → Bounds μ Y B v →
    μ.real {ω | u < ‖∑ j, Y j ω‖} ≤ tailBound 4 (1 / 32) B v u

def realStatement : Prop :=
  ∀ {ι : Type i} [Fintype ι] {Ω : Type o} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : ι → Ω → ℝ),
    iIndepFun Y μ → (∀ j, Measurable (Y j)) → (∀ j, ∫ ω, Y j ω ∂μ = 0) →
    RealEstimate μ Y

def complexStatement : Prop :=
  ∀ {ι : Type i} [Fintype ι] {Ω : Type o} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : ι → Ω → ℂ),
    iIndepFun Y μ → (∀ j, Measurable (Y j)) → (∀ j, ∫ ω, Y j ω ∂μ = 0) →
    ComplexEstimate μ Y

def weightedRealStatement : Prop :=
  ∀ {ι : Type i} [Fintype ι] {Ω : Type o} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : ι → Ω → ℝ) (w : ι → ℝ),
    iIndepFun Y μ → (∀ j, Measurable (Y j)) → (∀ j, ∫ ω, Y j ω ∂μ = 0) →
    RealEstimate μ (fun j ω => w j * Y j ω)

def weightedComplexStatement : Prop :=
  ∀ {ι : Type i} [Fintype ι] {Ω : Type o} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : ι → Ω → ℂ) (w : ι → ℂ),
    iIndepFun Y μ → (∀ j, Measurable (Y j)) → (∀ j, ∫ ω, Y j ω ∂μ = 0) →
    ComplexEstimate μ (fun j ω => w j * Y j ω)

/-- Conditioning on an event of positive probability. -/
def conditionalRealStatement : Prop :=
  ∀ {ι : Type i} [Fintype ι] {Ω : Type o} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Set Ω) (Y : ι → Ω → ℝ) (w : ι → ℝ),
    μ A ≠ 0 → iIndepFun Y (μ[|A]) → (∀ j, Measurable (Y j)) →
    (∀ j, ∫ ω, Y j ω ∂(μ[|A]) = 0) →
    RealEstimate (μ[|A]) (fun j ω => w j * Y j ω)

def conditionalComplexStatement : Prop :=
  ∀ {ι : Type i} [Fintype ι] {Ω : Type o} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Set Ω) (Y : ι → Ω → ℂ) (w : ι → ℂ),
    μ A ≠ 0 → iIndepFun Y (μ[|A]) → (∀ j, Measurable (Y j)) →
    (∀ j, ∫ ω, Y j ω ∂(μ[|A]) = 0) →
    ComplexEstimate (μ[|A]) (fun j ω => w j * Y j ω)

/-- Application within a conditional law supplied as a probability kernel. -/
def kernelRealStatement : Prop :=
  ∀ {ι : Type i} [Fintype ι] {Ω : Type o} [MeasurableSpace Ω]
    {α : Type a} [MeasurableSpace α] (κ : Kernel α Ω) [IsMarkovKernel κ]
    (x : α) (Y : ι → Ω → ℝ) (w : ι → ℝ),
    iIndepFun Y (κ x) → (∀ j, Measurable (Y j)) → (∀ j, ∫ ω, Y j ω ∂(κ x) = 0) →
    RealEstimate (κ x) (fun j ω => w j * Y j ω)

def kernelComplexStatement : Prop :=
  ∀ {ι : Type i} [Fintype ι] {Ω : Type o} [MeasurableSpace Ω]
    {α : Type a} [MeasurableSpace α] (κ : Kernel α Ω) [IsMarkovKernel κ]
    (x : α) (Y : ι → Ω → ℂ) (w : ι → ℂ),
    iIndepFun Y (κ x) → (∀ j, Measurable (Y j)) → (∀ j, ∫ ω, Y j ω ∂(κ x) = 0) →
    ComplexEstimate (κ x) (fun j ω => w j * Y j ω)

end LocalUniformity.BernSpec
