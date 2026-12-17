import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CountingFunctions
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Polynomial

open Filter Polynomial
open scoped Asymptotics Topology

namespace ArithmeticShiftLaws.TaylorObservationsSpec

open CoreSpec CountingFunctionsSpec

/-- A finite Taylor expansion in the displacement from `x`, with a Peano remainder. -/
def HasTaylorExpansion {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    (k : ℕ) (f : 𝕜 → ℂ) (x : 𝕜) (P : ℂ[X]) : Prop :=
  P.natDegree ≤ k ∧
    (fun t => f (x + t) - P.eval (algebraMap 𝕜 ℂ t)) =o[𝓝 0] (fun t => t ^ k)

abbrev HasTaylorExpansionType := type_of% @HasTaylorExpansion

def taylorCoefficient_inScalarClassStatement : Prop :=
  ∀ {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    (k : ℕ) (f : 𝕜 → ℕ → ℂ) (x : 𝕜) (P : ℕ → ℂ[X]),
    (∀ t, IsMultiplicative (f t)) →
    (∀ n, 0 < n → HasTaylorExpansion k (fun t => f t n) x (P n)) →
    ∀ j ≤ k, InScalarClass (fun n => (P n).coeff j)

def taylorDerivative_inScalarClassStatement : Prop :=
  ∀ {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    (k : ℕ) (f : 𝕜 → ℕ → ℂ) (x : 𝕜) (P : ℕ → ℂ[X]),
    (∀ t, IsMultiplicative (f t)) →
    (∀ n, 0 < n → HasTaylorExpansion k (fun t => f t n) x (P n)) →
    (∀ n, 0 < n → ∀ j ≤ k,
      (P n).coeff j = iteratedDeriv j (fun t => f t n) x / (j.factorial : ℂ)) →
    ∀ j ≤ k, InScalarClass (fun n => iteratedDeriv j (fun t => f t n) x)

/-- The family `μ * n^t`. The exponential of `t log n` gives the real power on positives. -/
noncomputable def moebiusPowerFamily (t : ℝ) : ℕ → ℂ :=
  dirichletConvolution moebius (fun n => (Real.exp (Real.log (n : ℝ) * t) : ℂ))

abbrev moebiusPowerFamilyType := type_of% @moebiusPowerFamily

def moebiusPowerFamily_eq_rpowStatement : Prop :=
  ∀ t : ℝ, EqOnPositive (moebiusPowerFamily t)
    (dirichletConvolution moebius (fun n => ((n : ℝ) ^ t : ℝ)))

def lambdaK_as_derivativeStatement : Prop :=
  ∀ k : ℕ, EqOnPositive (lambdaK k)
    (fun n => iteratedDeriv k (fun t : ℝ => moebiusPowerFamily t n) 0)

def lambdaK_inScalarClassStatement : Prop :=
  ∀ k : ℕ, InScalarClass (lambdaK k)

def bigOmega_indicatorStatement : Prop :=
  ∀ k : ℕ,
    InScalarClass (fun n => if bigOmega n = k then 1 else 0) ∧
    EqOnPositive (fun n => ((X : ℂ[X]) ^ bigOmega n).coeff k)
      (fun n => if bigOmega n = k then 1 else 0)

end ArithmeticShiftLaws.TaylorObservationsSpec
