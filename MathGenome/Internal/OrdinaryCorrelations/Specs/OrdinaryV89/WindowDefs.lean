import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ArithDefs
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs

open Filter
open scoped BigOperators Topology

namespace OrdinaryV89

noncomputable section

/-- The positive integers in the paper's interval `(X / W, X]`. -/
def logWindow (X W : ℝ) : Finset ℕ :=
  Finset.Ioc (⌊X / W⌋₊) (⌊X⌋₊)

/-- The logarithmically weighted sum with the paper's real normalization. -/
def logAverage (X W : ℝ) (a : ArithmeticSequence) : ℂ :=
  (∑ n ∈ logWindow X W, a n / (n : ℂ)) / (log W : ℂ)

/-- Window parameters are ordered as `(X, W)`. The scale tending to infinity is `W`. -/
def logWindows : Filter (ℝ × ℝ) :=
  comap Prod.snd atTop ⊓ 𝓟 {p | 2 ≤ p.2 ∧ p.2 ≤ p.1}

/-- A logarithmic mean tending to `L` uniformly in the upper cutoff. -/
def UniformLogConvergence (a : ArithmeticSequence) (L : ℂ) : Prop :=
  Tendsto (fun p : ℝ × ℝ => logAverage p.1 p.2 a) logWindows (𝓝 L)

namespace WindowDefsSpec

def logWindowType := ℝ → ℝ → Finset ℕ
def logAverageType := ℝ → ℝ → ArithmeticSequence → ℂ
def logWindowsType := Filter (ℝ × ℝ)
def uniformLogConvergenceType := ArithmeticSequence → ℂ → Prop

def memLogWindowStatement : Prop :=
  ∀ (X W : ℝ) (n : ℕ), n ∈ logWindow X W ↔
    0 < n ∧ X / W < (n : ℝ) ∧ (n : ℝ) ≤ X

def logAverageMulStatement : Prop :=
  ∀ (x R : ℝ), R ≠ 0 → ∀ a : ℕ → ℝ,
    (logAverage (R * x) R (fun n => (a n : ℂ))).re =
      (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊R * x⌋₊, a n / (n : ℝ)) / log R

def eventuallyLogWindowsStatement : Prop :=
  ∀ P : ℝ → ℝ → Prop,
    (∀ᶠ p : ℝ × ℝ in logWindows, P p.1 p.2) ↔
      ∃ W₀ : ℝ, 2 ≤ W₀ ∧ ∀ X W : ℝ, W₀ ≤ W → W ≤ X → P X W

def uniformLogConvergenceIffStatement : Prop :=
  ∀ (a : ArithmeticSequence) (L : ℂ), UniformLogConvergence a L ↔
    ∀ ε : ℝ, 0 < ε → ∃ W₀ : ℝ, 2 ≤ W₀ ∧
      ∀ X W : ℝ, W₀ ≤ W → W ≤ X → ‖logAverage X W a - L‖ < ε

def logAverageEndpointStatement : Prop :=
  ∀ (X W : ℝ) (a : ArithmeticSequence),
    LocalUniformity.logAverage X W a - logAverage X W a =
      (∑ n ∈ (LocalUniformity.logWindow X W).filter (fun n : ℕ => (n : ℝ) = X / W),
        a n / (n : ℂ)) / (log W : ℂ)

def logAverageEndpointBoundStatement : Prop :=
  ∀ (X W : ℝ) (a : ArithmeticSequence) (C : ℝ),
    0 ≤ C → (∀ n : ℕ, 0 < n → ‖a n‖ ≤ C) → 1 < W →
    ‖LocalUniformity.logAverage X W a - logAverage X W a‖ ≤ C / log W

def uniformLogConvergenceCompanionStatement : Prop :=
  ∀ (a : ArithmeticSequence) (L : ℂ) (C : ℝ),
    0 ≤ C → (∀ n : ℕ, 0 < n → ‖a n‖ ≤ C) →
    (UniformLogConvergence a L ↔
      Tendsto (fun p : ℝ × ℝ => LocalUniformity.logAverage p.1 p.2 a) logWindows (𝓝 L))

end WindowDefsSpec
end
end OrdinaryV89
