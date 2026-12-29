import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTEntropy
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTWpData
import Mathlib.Analysis.Calculus.ContDiff.Defs

noncomputable section
namespace A056.OT.JKO

abbrev Law (n : ℕ) := Pp (E n) 2 one_le_two

variable {n : ℕ}

def Admissible (V : E n → ℝ) (τ : ℝ) (initial : Law n) : Prop :=
  (∀ x, 0 ≤ V x) ∧ ContDiff ℝ 1 V ∧ 0 < τ ∧
    freeEnergy V initial.law ≠ ⊥ ∧ freeEnergy V initial.law ≠ ⊤

def penalty (τ : ℝ) (prev next : Law n) : ℝ :=
  Wp prev next ^ 2 / (2 * τ)

def objective (V : E n → ℝ) (τ : ℝ) (prev next : Law n) : EReal :=
  (penalty τ prev next : EReal) + freeEnergy V next.law

/-- Minimality alone, with no energy restriction on competitors. -/
def Step (V : E n → ℝ) (τ : ℝ) (prev next : Law n) : Prop :=
  ∀ ν : Law n, objective V τ prev next ≤ objective V τ prev ν

def IsSequence (V : E n → ℝ) (τ : ℝ) (initial : Law n) (μ : ℕ → Law n) : Prop :=
  Admissible V τ initial ∧ μ 0 = initial ∧ ∀ j, Step V τ (μ j) (μ (j + 1))

def action (τ : ℝ) (μ : ℕ → Law n) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, penalty τ (μ j) (μ (j + 1))

/-- Physical times are nonnegative. The extension to negative times uses μ 0. -/
def curve (τ : ℝ) (μ : ℕ → Law n) (t : ℝ) : Law n :=
  μ ⌊t / τ⌋₊

namespace Spec

def lawType := ℕ → Type
def dataType := ∀ {n : ℕ}, (E n → ℝ) → ℝ → Law n → Prop
def penaltyType := ∀ {n : ℕ}, ℝ → Law n → Law n → ℝ
def objectiveType := ∀ {n : ℕ}, (E n → ℝ) → ℝ → Law n → Law n → EReal
def stepType := ∀ {n : ℕ}, (E n → ℝ) → ℝ → Law n → Law n → Prop
def sequenceType := ∀ {n : ℕ}, (E n → ℝ) → ℝ → Law n → (ℕ → Law n) → Prop
def actionType := ∀ {n : ℕ}, ℝ → (ℕ → Law n) → ℕ → ℝ
def curveType := ∀ {n : ℕ}, ℝ → (ℕ → Law n) → ℝ → Law n

def curveOnStep : Prop :=
  ∀ {n : ℕ} {τ : ℝ}, 0 < τ → ∀ (μ : ℕ → Law n) (k : ℕ) (t : ℝ),
    (k : ℝ) * τ ≤ t → t < ((k : ℝ) + 1) * τ → curve τ μ t = μ k

end Spec
end A056.OT.JKO
