import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.IntervalPoly
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

namespace JointExpansions.AN13
open Polynomial Polynomial.Chebyshev

def IsExtremalMonic (a b : ℝ) (m : ℕ) {K : Type*} [RCLike K]
    (p : K[X]) (r : ℝ) : Prop :=
  p.Monic ∧ p.natDegree = m ∧ ‖intervalRestrict K a b p‖ = r ∧
  ∀ q : K[X], q.Monic → q.natDegree = m →
    r ≤ ‖intervalRestrict K a b q‖ ∧ (‖intervalRestrict K a b q‖ = r → q = p)

namespace Expected

def chebyshevMinimax : Prop :=
  ∀ (K : Type*) [RCLike K] (m : ℕ), 1 ≤ m →
  let r := ((2 : ℝ) ^ (m - 1))⁻¹
  let p := C (r : K) * T K m
  (∀ θ : ℝ, (T K m).eval (Real.cos θ : K) = (Real.cos (m * θ) : K)) ∧
  IsExtremalMonic (-1) 1 m p r ∧
  (∀ z : K, p.IsRoot z ↔ ∃ j : ℕ, j < m ∧
    z = (Real.cos (((j : ℝ) + 1/2) * Real.pi / m) : K)) ∧
  ∀ a b : ℝ, a < b →
    let h := (b - a) / 2
    let c := (a + b) / 2
    IsExtremalMonic a b m
      (C ((h : K)^m) * p.comp (C ((h : K)⁻¹) * X + C (-(c : K) / (h : K)))) (h^m * r)

end Expected
end JointExpansions.AN13
