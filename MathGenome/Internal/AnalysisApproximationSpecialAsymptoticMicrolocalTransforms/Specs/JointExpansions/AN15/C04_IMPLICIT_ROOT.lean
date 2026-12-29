import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Taylor

open Asymptotics Filter Topology
noncomputable section
namespace JointExpansions.ImplicitRoot

-- The parameter is the first coordinate, so G (e,x) denotes the paper's G(x,e).
def approx (x : ℝ) (c : ℕ → ℝ) (n : ℕ) (e : ℝ) : ℝ :=
  x + ∑ i ∈ Finset.range n, c (i+1) * e^(i+1)

def Simple : Prop :=
  ∀ (N : ℕ) (G : ℝ × ℝ → ℝ) (x : ℝ),
  ContDiffAt ℝ (↑(N+1 : ℕ)) G (0,x) → G (0,x) = 0 →
  let A := fderiv ℝ G (0,x) (0,1)
  A ≠ 0 →
  ∃ (r : ℝ → ℝ) (U : Set ℝ) (c : ℕ → ℝ),
    U ∈ 𝓝 x ∧ r 0 = x ∧
    (∀ᶠ e in 𝓝 (0 : ℝ), r e ∈ U ∧ G (e,r e) = 0 ∧
      ∀ y ∈ U, G (e,y) = 0 → y = r e) ∧
    (∀ i < N, ∀ b : ℝ,
      (fun e => G (e, approx x c i e + b * e^(i+1)) -
        A * (b - c (i+1)) * e^(i+1)) =o[𝓝 (0 : ℝ)] (fun e => e^(i+1)) ∧
      (A * (b - c (i+1)) = 0 ↔ b = c (i+1))) ∧
    (fun e => G (e, approx x c N e)) =O[𝓝 (0 : ℝ)] (fun e => e^(N+1)) ∧
    (fun e => r e - approx x c N e) =O[𝓝 (0 : ℝ)] (fun e => G (e, approx x c N e)) ∧
    (fun e => r e - approx x c N e) =O[𝓝 (0 : ℝ)] (fun e => e^(N+1))

def Multiple : Prop :=
  (0 : ℝ)^2 - 0 = 0 ∧ HasDerivAt (fun x : ℝ => x^2 - 0) 0 0 ∧
  Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) ∧ Tendsto (fun e => -Real.sqrt e) (𝓝[>] 0) (𝓝 0) ∧
  (∀ e : ℝ, 0 < e → Real.sqrt e ≠ -Real.sqrt e ∧
    ∀ x : ℝ, x^2 - e = 0 ↔ x = Real.sqrt e ∨ x = -Real.sqrt e) ∧
  ¬ (Real.sqrt =O[𝓝[>] (0 : ℝ)] (fun e => e)) ∧
  ¬ ((fun e => -Real.sqrt e) =O[𝓝[>] (0 : ℝ)] (fun e => e))

end JointExpansions.ImplicitRoot
