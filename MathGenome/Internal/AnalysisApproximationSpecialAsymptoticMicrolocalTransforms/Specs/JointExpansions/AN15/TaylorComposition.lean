import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C01_UNIQUENESS
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Finset
open scoped ContDiff ENNReal
namespace JointExpansions.AN15.TaylorSpec
open ScaleSpec
noncomputable section
universe u v
variable {P : Type u} {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]

def PowerExpansion (F : ℝ → P → E) (a : ℕ → P → E) : Prop :=
  (∀ j, uniformNorm (a j) < ⊤) ∧ ∀ N : ℕ, UniformBigO
    (fun h p => F h p - ∑ j ∈ range N, h ^ j • a j p) (fun h => h ^ N)

def tuples (k N : ℕ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset fun _ => Ico 1 N

def degree {k : ℕ} (i : Fin k → ℕ) := ∑ j, i j

def term (a : ℕ → P → E) (Φ : P → E → ℝ) {k : ℕ} (i : Fin k → ℕ) (p : P) :=
  (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k (Φ p) (a 0 p) (fun j => a (i j) p)

def coeff (a : ℕ → P → E) (Φ : P → E → ℝ) (n : ℕ) (p : P) :=
  ∑ k ∈ range (n+1), ∑ i ∈ tuples k (n+1) with degree i = n, term a Φ i p

def composition : Prop :=
  ∀ {P : Type u} {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : ℝ → P → E} {a : ℕ → P → E} {Φ : P → E → ℝ}
    {r : ℝ}, PowerExpansion F a → 0 < r →
    (∀ p, ContDiffOn ℝ ∞ (Φ p) (Metric.ball (a 0 p) r)) →
    (∀ k : ℕ, ∃ C : ℝ, ∀ p, ∀ x ∈ Metric.ball (a 0 p) r,
      ‖iteratedFDeriv ℝ k (Φ p) x‖ ≤ C) →
    PowerExpansion (fun h p => Φ p (F h p)) (coeff a Φ)

end
end JointExpansions.AN15.TaylorSpec
