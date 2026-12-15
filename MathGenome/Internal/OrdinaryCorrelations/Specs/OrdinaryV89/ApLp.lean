import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

open MeasureTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology

namespace Specs.OrdinaryV89.ApLp

def aeIdentification : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : Type*} [TopologicalSpace E] {f g : Ω → E}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ),
    AEEqFun.mk f hf = AEEqFun.mk g hg ↔ f =ᵐ[μ] g

def young : Prop :=
  ∀ {u v p q : ℝ}, 0 ≤ u → 0 ≤ v → p.HolderConjugate q →
    u * v ≤ u ^ p / p + v ^ q / q

/-- Extended conjugate exponents include the pairs `(1, ∞)` and `(∞, 1)`. -/
def holder : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : Ω → E} {g : Ω → F} {p q : ℝ≥0∞},
    ENNReal.HolderConjugate p q → MemLp f p μ → MemLp g q μ →
    Integrable (fun x ↦ ‖f x‖ * ‖g x‖) μ ∧
      (∫ x, ‖f x‖ * ‖g x‖ ∂μ) ≤ lpNorm f p μ * lpNorm g q μ

def cauchySchwarz : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : Ω → E} {g : Ω → F}, MemLp f 2 μ → MemLp g 2 μ →
    (∫ x, ‖f x‖ * ‖g x‖ ∂μ) ≤ lpNorm f 2 μ * lpNorm g 2 μ

def minkowski : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : Type*} [NormedAddCommGroup E] {f g : Ω → E} {p : ℝ≥0∞},
    1 ≤ p → MemLp f p μ → MemLp g p μ →
    MemLp (f + g) p μ ∧ lpNorm (f + g) p μ ≤ lpNorm f p μ + lpNorm g p μ

def normZero : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : Type*} [NormedAddCommGroup E] {f : Ω → E} {p : ℝ≥0∞},
    1 ≤ p → MemLp f p μ → (lpNorm f p μ = 0 ↔ f =ᵐ[μ] 0)

def addRpow : Prop :=
  ∀ {u v p : ℝ}, 0 ≤ u → 0 ≤ v → 1 ≤ p →
    (u + v) ^ p ≤ (2 : ℝ) ^ (p - 1) * (u ^ p + v ^ p)

def supportingLine : Prop :=
  ∀ {s : Set ℝ} {φ : ℝ → ℝ} {m : ℝ}, ConvexOn ℝ s φ → m ∈ interior s →
    ∃ c : ℝ, ∀ y ∈ s, φ m + c * (y - m) ≤ φ y

/-- A convex subset of the real line represents any interval, with arbitrary
endpoint inclusion. The conclusion also locates the mean in that interval. -/
def jensen : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s : Set ℝ} {φ : ℝ → ℝ} {X : Ω → ℝ},
    ConvexOn ℝ s φ → (∀ᵐ x ∂μ, X x ∈ s) → Integrable X μ →
    Integrable (φ ∘ X) μ →
    (∫ x, X x ∂μ) ∈ s ∧ φ (∫ x, X x ∂μ) ≤ ∫ x, φ (X x) ∂μ

def jensenBoundary : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s : Set ℝ} {X : Ω → ℝ}, Convex ℝ s → (∀ᵐ x ∂μ, X x ∈ s) →
    Integrable X μ → (∫ x, X x ∂μ) ∉ interior s →
    X =ᵐ[μ] fun _ ↦ ∫ x, X x ∂μ

def finiteJensen : Prop :=
  ∀ {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    {t : Finset ι} {s : Set E} {φ : E → ℝ} {w : ι → ℝ} {x : ι → E},
    ConvexOn ℝ s φ → (∀ i ∈ t, 0 ≤ w i) → (∑ i ∈ t, w i) = 1 →
    (∀ i ∈ t, x i ∈ s) →
    (∑ i ∈ t, w i • x i) ∈ s ∧ φ (∑ i ∈ t, w i • x i) ≤ ∑ i ∈ t, w i * φ (x i)

def markov : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} {a : ℝ}, 0 < a → (∀ᵐ x ∂μ, 0 ≤ Y x) →
    Integrable Y μ → a * μ.real {x | a ≤ Y x} ≤ ∫ x, Y x ∂μ

/-- Nonnegative expectation also permits infinite values. -/
def markovExtended : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ≥0∞} {a : ℝ≥0}, 0 < a → AEMeasurable Y μ →
    (a : ℝ≥0∞) * μ {x | (a : ℝ≥0∞) ≤ Y x} ≤ ∫⁻ x, Y x ∂μ

end Specs.OrdinaryV89.ApLp
