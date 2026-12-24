import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CReturnDef
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

open Filter Set
open scoped Topology

namespace Specs.YeChenExp.CFibonacci

/-- The golden rotation with quadratic coordinate perturbations along odd
Fibonacci indices satisfies the two-return conditions on the whole plane. -/
def fibonacci_returnData_type : Prop :=
  ∀ (U : Specs.YeChenExp.Limits.FreeUltrafilter) (k : ℕ → ℕ) (ε : ℕ → ℝ),
    Tendsto k (Specs.YeChenExp.Limits.freeFilter U) atTop →
    (∀ᶠ n in Specs.YeChenExp.Limits.freeFilter U, Odd (k n)) →
    (∀ᶠ n in Specs.YeChenExp.Limits.freeFilter U, 0 < ε n) →
    Tendsto ε (Specs.YeChenExp.Limits.freeFilter U) (𝓝 0) →
    let θ : ℝ := (Real.sqrt 5 - 1) / 2
    let f : ℂ → ℂ := fun z => Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I) * z
    let chart : ℕ → ℂ → ℂ := fun n z =>
      Complex.exp ((2 * Real.pi * θ ^ k n : ℝ) * (z + (ε n : ℂ) * z ^ 2))
    Specs.YeChenExp.CReturnDef.ReturnData U.1 f univ chart
      (fun n => Nat.fib (k n)) (fun n => Nat.fib (k n + 1)) 1 θ

end Specs.YeChenExp.CFibonacci
