import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Entropy
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

open Function
open scoped ENat Polynomial

namespace OrdinaryV89.PascalOrbitsSpec

/-- A torus with coordinates numbered from zero through the degree bound. -/
abbrev Torus (D : ℕ) := Fin (D + 1) → UnitAddCircle

def torusType := ℕ → Type

/-- Add the next coordinate to each coordinate except the last. -/
noncomputable def step (D : ℕ) (x : Torus D) (i : Fin (D + 1)) : UnitAddCircle :=
  if h : i.val < D then x i + x ⟨i.val + 1, Nat.succ_lt_succ h⟩ else x i

def stepType := (D : ℕ) → Torus D → Torus D

/-- The basic character of the first circle coordinate. -/
noncomputable def observable (D : ℕ) (x : Torus D) : ℂ :=
  (AddCircle.toCircle (x 0) : ℂ)

def observableType := (D : ℕ) → Torus D → ℂ

def continuousStep : Prop := ∀ D, Continuous (step D)

def continuousObservable : Prop := ∀ D, Continuous (observable D)

def realizesPolynomial : Prop :=
  ∀ (D : ℕ) (P : ℝ[X]), P.natDegree ≤ D →
    ∃ x : Torus D, ∀ j : ℕ, observable D ((step D)^[j] x) =
      Complex.exp ((2 * Real.pi * P.eval (j : ℝ) : ℝ) * Complex.I)

def iterateDistanceBound : Prop :=
  ∀ (D j : ℕ) (x y : Torus D),
    dist ((step D)^[j] x) ((step D)^[j] y) ≤ (1 + (j : ℝ)) ^ D * dist x y

def orbitNetBound : Prop :=
  ∀ (D : ℕ) (δ : ℝ), 0 < δ →
    ∃ C : ℕ, 0 < C ∧ ∀ m : ℕ, ∃ s : Finset (Torus D),
      (Set.univ : Set (Torus D)) ⊆ ⋃ x ∈ s, LocalUniformity.orbitBall (step D) m δ x ∧
      s.card ≤ C * (1 + m) ^ (D * (D + 1))

def zeroEntropy : Prop := ∀ D, LocalUniformity.HasZeroOrbitBallEntropy (step D)

end OrdinaryV89.PascalOrbitsSpec
