import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Jacobi
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Polynomial Filter Set MeasureTheory
open scoped Topology
namespace Specs.JointExpansions.AN13

def jacobiRodriguesType : Prop :=
  ∀ (α β : ℝ) (n : ℕ), -1 < α → -1 < β → ∀ x ∈ Ioo (-1 : ℝ) 1,
    (jacobi α β n).eval x = (-1 : ℝ)^n / (2^n * (n.factorial : ℝ) * jacobiWeight α β x) *
      iteratedDeriv n (jacobiRodriguesInput α β n) x

def jacobiDegreeLeType : Prop :=
  ∀ (α β : ℝ) (n : ℕ), (jacobi α β n).natDegree ≤ n

def jacobiDerivIntegrableType : Prop :=
  ∀ (α β : ℝ) (n : ℕ), -1 < α → -1 < β → ∀ k ≤ n,
    IntervalIntegrable (iteratedDeriv k (jacobiRodriguesInput α β n)) volume (-1) 1

def jacobiDerivLimitsType : Prop :=
  ∀ (α β : ℝ) (n : ℕ), -1 < α → -1 < β → ∀ k < n,
    Tendsto (iteratedDeriv k (jacobiRodriguesInput α β n)) (𝓝[>] (-1)) (𝓝 0) ∧
    Tendsto (iteratedDeriv k (jacobiRodriguesInput α β n)) (𝓝[<] 1) (𝓝 0)

def jacobiPartsType : Prop :=
  ∀ (α β : ℝ) (n : ℕ), -1 < α → -1 < β → ∀ q : ℝ[X],
    (∫ x in (-1 : ℝ)..1, q.eval x * (jacobi α β n).eval x * jacobiWeight α β x) =
      (2^n * (n.factorial : ℝ))⁻¹ *
        ∫ x in (-1 : ℝ)..1, ((derivative^[n]) q).eval x * jacobiRodriguesInput α β n x

end Specs.JointExpansions.AN13
