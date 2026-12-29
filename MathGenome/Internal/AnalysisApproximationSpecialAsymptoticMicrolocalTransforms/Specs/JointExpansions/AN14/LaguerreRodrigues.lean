import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Polynomial

open MeasureTheory Set Polynomial Filter
open scoped Topology
noncomputable section
namespace JointExpansions.AN14

def laguerreRaw : ℕ → ℝ → ℝ[X]
  | 0, _ => 1
  | n+1, a =>
    let p := laguerreRaw n (a+1)
    C (a+1) * p + X * derivative p - X * p

def laguerre (a : ℝ) (n : ℕ) : ℝ[X] :=
  C (n.factorial : ℝ)⁻¹ * laguerreRaw n a

namespace Specs

def laguerre_rodrigues : Prop :=
  ∀ (a : ℝ), -1 < a → ∀ (n : ℕ) (x : ℝ), 0 < x →
    (laguerre a n).eval x = Real.exp x * x ^ (-a) / n.factorial *
      iteratedDeriv n (fun t : ℝ => Real.exp (-t) * t ^ ((n : ℝ) + a)) x

def laguerre_degree : Prop :=
  ∀ (a : ℝ) (n : ℕ), (laguerre a n).degree = n ∧
    (laguerre a n).leadingCoeff = (-1 : ℝ)^n / n.factorial

def laguerre_endpoints : Prop :=
  ∀ (a : ℝ), -1 < a → ∀ (n k : ℕ), k < n → ∀ q : ℝ[X],
    let f := fun x : ℝ => q.eval x *
      iteratedDeriv k (fun t : ℝ => Real.exp (-t) * t ^ ((n : ℝ) + a)) x
    Tendsto f (𝓝[>] 0) (𝓝 0) ∧ Tendsto f atTop (𝓝 0)

def laguerre_pairing : Prop :=
  ∀ (a : ℝ), -1 < a → ∀ (n : ℕ) (q : ℝ[X]),
    IntegrableOn (fun x => (laguerre a n).eval x * q.eval x * (x ^ a * Real.exp (-x))) (Ioi 0) ∧
    (∫ x in Ioi (0 : ℝ), (laguerre a n).eval x * q.eval x * (x ^ a * Real.exp (-x))) =
      (-1 : ℝ)^n / n.factorial *
        ∫ x in Ioi (0 : ℝ), ((derivative^[n]) q).eval x * (x ^ ((n : ℝ)+a) * Real.exp (-x))

def laguerre_orthogonal : Prop :=
  ∀ (a : ℝ), -1 < a → ∀ (n m : ℕ), n ≠ m →
    (∫ x in Ioi (0 : ℝ), (laguerre a n).eval x * (laguerre a m).eval x *
      (x ^ a * Real.exp (-x))) = 0

def laguerre_norm : Prop :=
  ∀ (a : ℝ), -1 < a → ∀ (n : ℕ),
    (∫ x in Ioi (0 : ℝ), (laguerre a n).eval x * (laguerre a n).eval x *
      (x ^ a * Real.exp (-x))) = Real.Gamma (n+a+1) / n.factorial

end Specs
end JointExpansions.AN14
