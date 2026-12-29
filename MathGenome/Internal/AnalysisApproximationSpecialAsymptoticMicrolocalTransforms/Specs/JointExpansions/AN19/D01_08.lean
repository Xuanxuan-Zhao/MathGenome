import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BMultiplier
import Mathlib.Analysis.Normed.Operator.Banach

noncomputable section
open AN06.Fourier Complex
namespace JointExpansions.AN19.BModel
variable {q : ℕ}

def critical (q : ℕ) (c δ : ℝ) : Prop :=
  ∃ k : Frequency q, δ = √(c^2 + ∑ j, (k j : ℝ)^2) ∨
    δ = -√(c^2 + ∑ j, (k j : ℝ)^2)

def lap (v : Torus period q → ℂ) (y : Torus period q) : ℂ :=
  ∑ j : Fin q, deriv (deriv fun t : ℝ =>
    v (y + fun i => ((if i = j then t else 0 : ℝ) : AddCircle period))) 0

/-- In s = log x coordinates. -/
def classicalP (c : ℝ) (u : ℝ → Torus period q → ℂ) (s : ℝ) (y : Torus period q) :=
  -deriv (deriv fun r => u r y) s - lap (u s) y + (c:ℂ)^2 * u s y

def Expected.symbols : Prop :=
  ∀ (q : ℕ) (c : ℝ), 0 < c →
  (∀ (t : ℝ) (η : Fin q → ℝ),
    -(I * (t:ℂ))^2 - ∑ j, (I * (η j:ℂ))^2 = (principal t η : ℂ)) ∧
  (∀ (t : ℝ) (η : Fin q → ℝ), (t, η) ≠ 0 → 0 < principal t η) ∧
  ∀ (z : ℂ) (v : Torus period q → ℂ) (s : ℝ) y,
    classicalP c (fun r y => exp (z * r) * v y) s y =
      exp (z * s) * (-z^2 * v y - lap v y + (c:ℂ)^2 * v y)

/-- The H² norm is the L² norm of the Fourier data multiplied by weight.
J identifies this Hilbert space with the weak domain, T is P in this chart. -/
def Expected.indicial : Prop :=
  ∀ (q : ℕ) (c δ : ℝ), 0 < c →
  ∃ J T : Modes q →L[ℂ] Modes q,
    Function.Injective J ∧ Set.range J = {f | H2 f} ∧
    (∀ a, Product (fun k ξ => (weight k ξ : ℂ)) (J a) a) ∧
    (∀ a g, Graph c δ (J a) g ↔ T a = g) ∧
    (∀ (u v : ℝ → Slice q) a g, Coordinates δ u (J a) → Coordinates δ v g →
      (WeightedH2 δ u ∧ (WeightedGraph c δ u v ↔ T a = g))) ∧
    Function.Injective T ∧
    ((∃ e : Modes q ≃L[ℂ] Modes q, ∀ a, e a = T a) ↔ ¬critical q c δ) ∧
    (critical q c δ → ¬ IsClosed (Set.range T))

end JointExpansions.AN19.BModel
