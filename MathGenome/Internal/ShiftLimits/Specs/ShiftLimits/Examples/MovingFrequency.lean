import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Phases.Phase
import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace ShiftLimits.MovingFrequencySpec

open Filter Function
open scoped Topology

noncomputable section

abbrev Torus := Circle × Circle

def step (p : Torus) : Torus := (p.1 * p.2, p.2)

def initial (a t : ℝ) : Torus :=
  (Circle.exp (-t * Real.log a), Circle.exp (-t / a))

def observe (p : Torus) : ℂ := (p.1 : ℂ)

def stepType := Torus → Torus
def initialType := ℝ → ℝ → Torus
def observeType := Torus → ℂ

def blockLength (X : ℝ) : ℕ := ⌊X ^ (1 / 3 : ℝ)⌋₊

def blockCount (X : ℝ) : ℕ := ⌊X⌋₊ / blockLength X + 1

def blockStart (X : ℝ) (k : ℕ) : ℕ := ⌈X⌉₊ + k * blockLength X

def linearApproximation : Prop :=
  ∀ (X a t : ℝ) (H j : ℕ), 0 < X → X ≤ a → a ≤ 2 * X → |t| ≤ X → j < H →
    ‖(Circle.exp (-t * Real.log (a + j)) : ℂ) -
      (initial a t).1 * (Circle.exp (-t * j / a) : ℂ)‖ ≤ (H : ℝ)^2 / X

def orbitFormula : Prop :=
  Continuous step ∧ Continuous observe ∧
  ∀ (a t : ℝ) (j : ℕ), observe (step^[j] (initial a t)) =
    (initial a t).1 * (Circle.exp (-t * j / a) : ℂ)

def polynomialCovers : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℕ, ∀ H : ℕ,
    ∃ s : Finset Torus, s.card ≤ C * (H + 1)^2 ∧
      ∀ p : Torus, ∃ q ∈ s, ∀ j < H, dist (step^[j] p) (step^[j] q) < δ

def zeroEntropy : Prop := Dynamics.coverEntropy step Set.univ = 0

/-- The periodic multiplier is read in absolute integer coordinates, including after restarts. -/
def periodicApproximation : Prop :=
  ∀ (w : ℕ → ℂ) (d : ℕ), 0 < d → Function.Periodic w d →
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (X t : ℝ) (a H j : ℕ),
        0 < X → X ≤ a → (a : ℝ) ≤ 2 * X → |t| ≤ X → j < H →
        ‖w (a + j) * ((Phase.twist (-t) (a + j) : Circle) : ℂ) -
          w (a + j) * observe (step^[j] (initial a t))‖ ≤ C * ((H : ℝ)^2 / X)

def dyadicRestarts : Prop :=
  Tendsto (fun X : ℝ ↦ (blockCount X : ℝ) / X) atTop (𝓝 0) ∧
  Tendsto (fun X : ℝ ↦ (blockLength X : ℝ)^2 / X) atTop (𝓝 0) ∧
  ∀ (X : ℝ) (n : ℕ), 1 ≤ X → X ≤ n → (n : ℝ) ≤ 2 * X →
    ∃ k < blockCount X, ∃ j < blockLength X,
      n = blockStart X k + j ∧ X ≤ (blockStart X k : ℝ) ∧
        (blockStart X k : ℝ) ≤ 2 * X ∧
        ∀ t : ℝ, |t| ≤ X →
          ‖((Phase.twist (-t) n : Circle) : ℂ) -
            observe (step^[j] (initial (blockStart X k) t))‖ ≤ (blockLength X : ℝ)^2 / X

end
end ShiftLimits.MovingFrequencySpec
