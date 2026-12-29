import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.HermiteRodrigues

open Polynomial Real MeasureTheory Filter
open scoped Topology
noncomputable section
namespace JointExpansions.AN14.Specs

def hermitePhys_equation : Prop :=
  ∀ n : ℕ, derivative (derivative (hermitePhys n)) -
    C 2 * X * derivative (hermitePhys n) + C (2 * (n : ℝ)) * hermitePhys n = 0

def hermitePhys_solutions : Prop :=
  ∀ (n : ℕ) (p : ℝ[X]),
    derivative (derivative p) - C 2 * X * derivative p + C (2 * (n : ℝ)) * p = 0 ↔
      ∃ c : ℝ, p = C c * hermitePhys n

def hermitePhys_solutions_complex : Prop :=
  ∀ (n : ℕ) (p : ℂ[X]),
    derivative (derivative p) - C 2 * X * derivative p + C (2 * (n : ℂ)) * p = 0 ↔
      ∃ c : ℂ, p = C c * (hermitePhys n).map Complex.ofRealHom

def hermite_boundary : Prop :=
  ∀ p : ℝ[X], Tendsto (fun x : ℝ => p.eval x * exp (-(x^2))) atBot (𝓝 0) ∧
    Tendsto (fun x : ℝ => p.eval x * exp (-(x^2))) atTop (𝓝 0)

def hermite_symmetry : Prop :=
  ∀ f g : ℝ[X],
    (∫ x : ℝ, (derivative (derivative f) - C 2 * X * derivative f).eval x *
      g.eval x * exp (-(x^2))) =
      -(∫ x : ℝ, (derivative f).eval x * (derivative g).eval x * exp (-(x^2))) ∧
    -(∫ x : ℝ, (derivative f).eval x * (derivative g).eval x * exp (-(x^2))) =
      ∫ x : ℝ, f.eval x * (derivative (derivative g) - C 2 * X * derivative g).eval x *
        exp (-(x^2))

end JointExpansions.AN14.Specs
