import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C02_RATIONAL_DEFINITION
import Mathlib.Basic.Real.Sign

namespace JointExpansions.AN13.Expected
open Polynomial

def rationalVariationRange : Prop :=
  ∀ {a b : ℝ}, a < b → ∀ {m n : ℕ} {f : C(Set.Icc a b, ℝ)} {p q : ℝ[X]},
    ReducedRatio m n f p q → ∀ w : ℝ[X],
    w.natDegree ≤ m + n - ratioDefect m n p q ↔
      ∃ u v : ℝ[X], u.natDegree ≤ m ∧ v.natDegree ≤ n ∧ u * q - p * v = w

def rationalVariationSign : Prop :=
  ∀ {a b : ℝ}, a < b → ∀ {m n : ℕ} {f : C(Set.Icc a b, ℝ)} {p q : ℝ[X]},
    ReducedRatio m n f p q → ∀ g ∈ rationalClass a b m n,
    ∃ w : ℝ[X], w.natDegree ≤ m + n - ratioDefect m n p q ∧
      ∀ x : Set.Icc a b, Real.sign (g x - f x) = Real.sign (w.eval x.val)

end JointExpansions.AN13.Expected
