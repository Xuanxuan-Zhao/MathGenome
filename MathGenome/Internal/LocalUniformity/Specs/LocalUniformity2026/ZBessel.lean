import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZConventions
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

open MeasureTheory Set

namespace LocalUniformity.Eisenstein.BesselSpec

noncomputable section

abbrev KType := ℂ → ℝ → ℂ

/-- The modified Bessel function on positive real arguments. -/
def K : KType := fun w x =>
  (1 / 2 : ℂ) * ∫ t in Ioi (0 : ℝ),
    (Real.exp (-x * (t + t⁻¹) / 2) : ℂ) * (t : ℂ) ^ w / (t : ℂ)

abbrev BType := ℂ → ℂ

def B : BType := fun s =>
  (4 * Real.pi : ℂ) / ((Real.sqrt 3 : ℂ) * Complex.Gamma s) *
    ((2 * Real.pi / Real.sqrt 3 : ℝ) : ℂ) ^ (s - 1)

/-- After the substitution t = exp u, the differentiated integrand, including
the factors from n argument derivatives and m order derivatives. -/
def logKernel (m n : ℕ) (w : ℂ) (x u : ℝ) : ℂ :=
  (1 / 2 : ℂ) * (u : ℂ) ^ m * ((-Real.cosh u : ℝ) : ℂ) ^ n *
    Complex.exp (w * (u : ℂ) - ((x * Real.cosh u : ℝ) : ℂ))

def absoluteConvergenceStatement : Prop :=
  ∀ (w : ℂ) (x : ℝ), 0 < x →
    IntegrableOn (fun t : ℝ =>
      (Real.exp (-x * (t + t⁻¹) / 2) : ℂ) * (t : ℂ) ^ w / (t : ℂ)) (Ioi 0)

def regularityStatement : Prop :=
  (∀ x : ℝ, 0 < x → Differentiable ℂ (fun w : ℂ => K w x)) ∧
  (∀ w : ℂ, ContDiffOn ℝ (↑(⊤ : ENat)) (K w) (Ioi 0)) ∧
  ∀ (m n : ℕ) (w : ℂ) (x : ℝ), 0 < x →
    iteratedDeriv m (fun v : ℂ => iteratedDeriv n (K v) x) w =
      ∫ u : ℝ, logKernel m n w x u

/-- Absolute tails of the differentiated integral tend uniformly to zero on
compact order sets and compact positive argument intervals. -/
def compactConvergenceStatement : Prop :=
  ∀ (m n : ℕ) (W : Set ℂ), IsCompact W → ∀ (a b : ℝ), 0 < a → a ≤ b →
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 ≤ R ∧
      ∀ w ∈ W, ∀ x ∈ Icc a b,
        Integrable (logKernel m n w x) ∧
          (∫ u in (Icc (-R) R)ᶜ, ‖logKernel m n w x u‖) < ε

def positivityStatement : Prop :=
  ∀ (w x : ℝ), 0 < x → 0 < (K (w : ℂ) x).re ∧ (K (w : ℂ) x).im = 0

def decayStatement : Prop :=
  ∀ (w : ℂ) (n : ℕ), ∃ C : ℝ, 0 < C ∧
    ∀ x : ℝ, 1 ≤ x → ‖iteratedDeriv n (K w) x‖ ≤ C * Real.exp (-x)

def mellinStatement : Prop :=
  ∀ v : ℂ, 1 / 3 < v.re →
    let f := fun x : ℝ => K (1 / 3) x * (x : ℂ) ^ (v - 1)
    IntegrableOn f (Ioi 0) ∧
      (∫ x in Ioi (0 : ℝ), f x) =
        (2 : ℂ) ^ (v - 2) * Complex.Gamma ((v - 1 / 3) / 2) *
          Complex.Gamma ((v + 1 / 3) / 2)

def fourierStatement : Prop :=
  ∀ (s : ℂ) (y : ℝ) (h : ℂ), 2 < s.re → 0 < y → h ≠ 0 →
    let f := fun z : ℂ => (y : ℂ) ^ s / ((normSquared z + y ^ 2 : ℝ) : ℂ) ^ s
    Integrable f haar ∧
      fourier f h = B s * (normSquared h : ℂ) ^ ((s - 1) / 2) * (y : ℂ) *
        K (s - 1) (4 * Real.pi * ‖h / lambda‖ * y)

end
end LocalUniformity.Eisenstein.BesselSpec
