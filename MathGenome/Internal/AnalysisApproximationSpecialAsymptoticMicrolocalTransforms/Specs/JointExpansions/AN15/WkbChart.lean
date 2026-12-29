import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
open Set
namespace JointExpansions.AN15.WKB

def speed (q : ℝ → ℝ) (x : ℝ) := Real.sqrt |q x|
def phase (a : ℝ) (q : ℝ → ℝ) (x : ℝ) := ∫ t in a..x, speed q t
def amplitude (q : ℝ → ℝ) (x : ℝ) := (Real.sqrt (speed q x))⁻¹

def Chart (a b : ℝ) (q : ℝ → ℝ) (σ : ℝ) (R : ℝ → ℝ) : Prop :=
  let I := Icc a b
  let s := phase a q
  let J := Icc 0 (s b)
  let μ := amplitude q
  (σ = 1 ∨ σ = -1) ∧ (∀ x ∈ I, q x = σ * |q x|) ∧
  s a = 0 ∧ 0 < s b ∧ StrictMonoOn s I ∧ BijOn s I J ∧
  (∀ x ∈ I, HasDerivWithinAt s (speed q x) I x) ∧
  ContDiffOn ℝ 2 μ I ∧ (∀ x ∈ I, 0 < μ x) ∧
  ContinuousOn R J ∧ (∃ C : ℝ, ∀ t ∈ J, |R t| ≤ C) ∧
  (∀ x ∈ I, R (s x) = -derivWithin (derivWithin μ I) I x / (μ x * |q x|)) ∧
  ∀ (h : ℝ), 0 < h → ∀ W V A : ℝ → ℂ,
    (∀ t ∈ J, HasDerivWithinAt W (V t) J t) →
    (∀ t ∈ J, HasDerivWithinAt V (A t) J t) →
    let u := fun x => (μ x : ℂ) * W (s x)
    DifferentiableOn ℝ u I ∧ DifferentiableOn ℝ (derivWithin u I) I ∧
    ∀ x ∈ I, ((h : ℂ)^2 * derivWithin (derivWithin u I) I x = q x * u x ↔
      A (s x) = ((σ : ℂ) / (h : ℂ)^2 + R (s x)) * W (s x))

def chartSpec : Prop :=
  ∀ {a b c : ℝ} {q : ℝ → ℝ}, a < b → 0 < c → ContDiffOn ℝ 2 q (Icc a b) →
    (∀ x ∈ Icc a b, c ≤ |q x|) → ∃ σ R, Chart a b q σ R

end JointExpansions.AN15.WKB
