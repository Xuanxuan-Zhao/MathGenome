import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.LaguerreRodrigues

open MeasureTheory Set Polynomial Filter
open scoped Topology
noncomputable section
namespace JointExpansions.AN14

def laguerreOp (a : ℝ) (p : ℝ[X]) : ℝ[X] :=
  X * derivative (derivative p) + (C (a+1) - X) * derivative p

namespace Specs

def laguerre_equation : Prop :=
  ∀ (a : ℝ), -1 < a → ∀ n : ℕ,
    laguerreOp a (laguerre a n) + C (n : ℝ) * laguerre a n = 0

def laguerre_eigenspace : Prop :=
  ∀ (a : ℝ), -1 < a → ∀ (n : ℕ) (p : ℝ[X]),
    laguerreOp a p + C (n : ℝ) * p = 0 ↔ ∃ c : ℝ, p = c • laguerre a n

def laguerre_boundary : Prop :=
  ∀ (a : ℝ), -1 < a → ∀ p q : ℝ[X],
    let f := fun x : ℝ => q.eval x * ((derivative p).eval x * (x ^ (a+1) * Real.exp (-x)))
    Tendsto f (𝓝[>] 0) (𝓝 0) ∧ Tendsto f atTop (𝓝 0)

def laguerre_symmetry : Prop :=
  ∀ (a : ℝ), -1 < a → ∀ p q : ℝ[X],
    let B := fun p q : ℝ[X] => ∫ x in Ioi (0 : ℝ),
      (laguerreOp a p).eval x * q.eval x * (x ^ a * Real.exp (-x))
    B p q = -(∫ x in Ioi (0 : ℝ), (derivative p).eval x * (derivative q).eval x *
      (x ^ (a+1) * Real.exp (-x))) ∧ B p q = B q p

end Specs
end JointExpansions.AN14
