import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Base
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

open Filter MeasureTheory
open scoped Topology ENNReal

namespace LocalUniformity

namespace Lengths

/-- A fixed lower bound permits using the criterion on a cofinal length range. -/
def Admissible (b X H : ℝ) : Prop :=
  ShortAdmissible X H ∧ b ≤ H

def UniformVanishes (b : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ X₀ H₀ : ℝ, ∀ X H : ℝ,
    X₀ ≤ X → H₀ ≤ H → Admissible b X H → f X H < ε

def SequenceVanishes (b : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ X H : ℕ → ℝ, Tendsto X atTop atTop → Tendsto H atTop atTop →
    (∀ᶠ j in atTop, Admissible b (X j) (H j)) →
    Tendsto (fun j => f (X j) (H j)) atTop (𝓝 0)

/-- The supremum uses all real lengths in the indicated window. On the tails where
it is used, the window is nonempty. -/
noncomputable def lengthSup (b : ℝ) (f : ℝ → ℝ → ℝ) (M X : ℝ) : ℝ :=
  sSup (f X '' {H | M ≤ H ∧ Admissible b X H})

def CutoffVanishes (b : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ L : ℝ → ℝ, (∀ X, 0 < L X) → Tendsto L atTop atTop →
    (∀ᶠ X in atTop, L X ≤ X) →
    Tendsto (fun X => lengthSup b f (L X) X) atTop (𝓝 0)

def DoubleLimitVanishes (b : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  Tendsto (fun M => limsup (lengthSup b f M) atTop) atTop (𝓝 0)

end Lengths

namespace LengthsSpec

open Lengths

def lengthQuantifiersStatement : Prop :=
  ∀ (b : ℝ) (f : ℝ → ℝ → ℝ) (C : ℝ),
    (∀ X H, Admissible b X H → 0 ≤ f X H) →
    (∀ X H, Admissible b X H → f X H ≤ C) →
    (UniformVanishes b f ↔ SequenceVanishes b f) ∧
    (UniformVanishes b f ↔ CutoffVanishes b f) ∧
    (UniformVanishes b f ↔ DoubleLimitVanishes b f)

def lengthSupIccStatement : Prop :=
  ∀ (b : ℝ) (f : ℝ → ℝ → ℝ) (M X : ℝ), 0 < M → b ≤ M →
    lengthSup b f M X = sSup (f X '' Set.Icc M X)

def uniformVanishesOnStatement : Prop :=
  ∀ (b : ℝ) (f : ℝ → ℝ → ℝ), (∀ X H, Admissible b X H → 0 ≤ f X H) →
    (UniformVanishes b f ↔
      UniformlyVanishesOn (fun p : ℝ × ℝ => Admissible b p.1 p.2)
        (fun p => min p.1 p.2) (fun p => f p.1 p.2))

def cofinalThresholdStatement : Prop :=
  ∀ (b c : ℝ) (f : ℝ → ℝ → ℝ), UniformVanishes b f ↔ UniformVanishes c f

def badLengthsStatement : Prop :=
  ∀ (b : ℝ) (f : ℝ → ℝ → ℝ), ¬ UniformVanishes b f →
    ∃ ε : ℝ, 0 < ε ∧ ∃ X H : ℕ → ℝ,
      StrictMono X ∧ StrictMono H ∧ Tendsto X atTop atTop ∧ Tendsto H atTop atTop ∧
      ∀ j, Admissible b (X j) (H j) ∧ ε ≤ f (X j) (H j)

def badSubsequenceStatement : Prop :=
  ∀ u : ℕ → ℝ, (∀ᶠ j in atTop, 0 ≤ u j) → ¬ Tendsto u atTop (𝓝 0) →
    ∃ ε : ℝ, 0 < ε ∧ ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ j, ε ≤ u (k j)

def intervalCardStatement : Prop :=
  ∀ J : ShortInterval, 0 ≤ J.length →
    |(J.integers.card : ℝ) - J.length| < 1

def normalizationStatement : Prop :=
  ∀ (J : ShortInterval) (a : IntegerSequence) (C : ℝ), 0 < J.length → 0 ≤ C →
    (∀ n ∈ J.integers, ‖a n‖ ≤ C) →
    let N := J.integers.card
    let m := (∑ n ∈ J.integers, a n) / (N : ℂ)
    J.average a = (N : ℂ) / (J.length : ℂ) * m ∧
    |(N : ℝ) / J.length - 1| ≤ 1 / J.length ∧
    ‖J.average a - m‖ ≤ C / J.length

universe u

def holderStatement : Prop :=
  ∀ {α : Type u} [MeasurableSpace α] (μ : Measure α) (p q : ℝ),
    p.HolderConjugate q → ∀ f g : α → ℂ,
    MemLp f (ENNReal.ofReal p) μ → MemLp g (ENNReal.ofReal q) μ →
    (∫ x, ‖f x‖ * ‖g x‖ ∂μ) ≤
      (∫ x, ‖f x‖ ^ p ∂μ) ^ (1 / p) * (∫ x, ‖g x‖ ^ q ∂μ) ^ (1 / q)

def cauchySchwarzStatement : Prop :=
  ∀ {α : Type u} [MeasurableSpace α] (μ : Measure α) (f g : α → ℂ),
    MemLp f 2 μ → MemLp g 2 μ →
    (∫ x, ‖f x‖ * ‖g x‖ ∂μ) ≤
      Real.sqrt (∫ x, ‖f x‖ ^ (2 : ℕ) ∂μ) * Real.sqrt (∫ x, ‖g x‖ ^ (2 : ℕ) ∂μ)

def lpTriangleStatement : Prop :=
  ∀ {α : Type u} [MeasurableSpace α] (μ : Measure α) (p : ℝ≥0∞) (f g : α → ℂ),
    1 ≤ p → MemLp f p μ → MemLp g p μ →
    lpNorm (f + g) p μ ≤ lpNorm f p μ + lpNorm g p μ

def jensenStatement : Prop :=
  ∀ {α : Type u} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (s : Set ℝ) (φ : ℝ → ℝ) (f : α → ℝ),
    ConvexOn ℝ s φ → ContinuousOn φ s → IsClosed s → (∀ᵐ x ∂μ, f x ∈ s) →
    Integrable f μ → Integrable (φ ∘ f) μ →
    φ (∫ x, f x ∂μ) ≤ ∫ x, φ (f x) ∂μ

def jensenSupportingLineStatement : Prop :=
  ∀ {α : Type u} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (φ : ℝ → ℝ) (f : α → ℝ) (slope : ℝ),
    Integrable f μ → Integrable (φ ∘ f) μ →
    (∀ᵐ x ∂μ, φ (∫ y, f y ∂μ) + slope * (f x - ∫ y, f y ∂μ) ≤ φ (f x)) →
    φ (∫ x, f x ∂μ) ≤ ∫ x, φ (f x) ∂μ

def markovStatement : Prop :=
  ∀ {α : Type u} [MeasurableSpace α] (μ : Measure α) (Y : α → ℝ) (t : ℝ),
    Integrable Y μ → (0 ≤ᵐ[μ] Y) → 0 < t →
    μ.real {x | t ≤ Y x} ≤ (∫ x, Y x ∂μ) / t

end LengthsSpec
end LocalUniformity
