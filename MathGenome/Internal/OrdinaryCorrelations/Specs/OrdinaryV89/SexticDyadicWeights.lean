import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticInverseSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! The dyadic decomposition in Appendix B, paper.tex 6117–6135. -/

namespace OrdinaryV89.SexticDyadicWeights.Spec

open LocalUniformity.Eisenstein
open scoped ContDiff

noncomputable section

def cutoff (x : ℝ) : ℝ := 1 - Real.smoothTransition (x - 1)

def window (x : ℝ) : ℝ := cutoff x - cutoff (2 * x)

def scale (l : ℤ) : ℝ := (2 : ℝ) ^ l

def retained (N : ℕ) : Set ℤ :=
  {l | Real.exp ((N : ℝ) / 4) / 2 ≤ scale l ∧ scale l ≤ 2 * Real.exp (5 * N)}

def weight (D : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  window x * (x ^ 2)⁻¹ * (Real.log (D * x)) ^ k / (D * (k.factorial : ℝ))

abbrev StarredIdeal {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) :=
  {I : NonzeroIdeal // SexticIdeals.Spec.starValue (SexticInverseSeriesSpec.excludedIdeals ψ) I}

def twist {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ) (I : StarredIdeal ψ) : ℂ :=
  (idealMobius I.val : ℂ) * characterSequence ψ (idealNorm I.val) *
    LocalUniformity.archimedeanTwist v (idealNorm I.val)

def atom {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ) (k : ℕ)
    (l : ℤ) (I : StarredIdeal ψ) : ℂ :=
  let n := idealNorm I.val
  twist ψ v I * (Real.log (n : ℝ) : ℂ) ^ k / (n : ℂ) ^ 2 / (k.factorial : ℂ) *
    (window ((n : ℝ) / scale l) : ℂ)

def piece {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ) (k : ℕ) (l : ℤ) : ℂ :=
  ∑' I : StarredIdeal ψ, atom ψ v k l I

def cutoffStatement : Prop :=
  ContDiff ℝ ∞ cutoff ∧ Antitone cutoff ∧
    (∀ x ≤ 1, cutoff x = 1) ∧ (∀ x, 2 ≤ x → cutoff x = 0)

def partitionStatement : Prop :=
  ContDiff ℝ ∞ window ∧ (∀ x, 0 ≤ window x) ∧
    Function.support window ⊆ Set.Icc (1 / 2 : ℝ) 2 ∧
    ∀ x : ℝ, 0 < x → HasSum (fun l : ℤ => window (x / scale l)) 1

def pieceStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ) (k : ℕ) (l : ℤ),
    piece ψ v k l = (scale l : ℂ)⁻¹ *
      ∑' I : StarredIdeal ψ, twist ψ v I *
        (weight (scale l) k ((idealNorm I.val : ℝ) / scale l) : ℂ)

def decompositionStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ) (k : ℕ),
    Summable (fun p : ℤ × StarredIdeal ψ => ‖atom ψ v k p.1 p.2‖) ∧
    HasSum (piece ψ v k) (SexticInverseSeriesSpec.mobiusCoefficient ψ v k)

def tailStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ k : ℕ, N ≤ k → k ≤ 2 * N →
    ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ),
      (∑' l : ↥((retained N)ᶜ), ∑' I : StarredIdeal ψ, ‖atom ψ v k l.val I‖)
        ≤ C * Real.exp (-(N : ℝ) / 3)

def weightStatement : Prop :=
  (∀ D k, ContDiff ℝ ∞ (weight D k) ∧
    Function.support (weight D k) ⊆ Set.Icc (1 / 2 : ℝ) 2) ∧
  ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ D ≥ 2, ∀ k : ℕ, ∀ i ≤ j, ∀ x : ℝ,
    ‖iteratedDeriv i (weight D k) x‖ ≤ C

def retainedCountStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
    (retained N).Finite ∧ (Nat.card (retained N) : ℝ) ≤ C * N

end

end OrdinaryV89.SexticDyadicWeights.Spec
