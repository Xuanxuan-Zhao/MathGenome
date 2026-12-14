import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZCount
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Analytic.Basic

namespace LocalUniformity.Eisenstein.ZZetaSpec

noncomputable section
open scoped BigOperators

/-- The Euler product runs over nonzero prime ideals of the Eisenstein integers. -/
def PrimeIdeal := {P : NonzeroIdeal // P.val.IsPrime}

def IsCompleteWeight (w : NonzeroIdeal → ℂ) : Prop :=
  (∀ I : NonzeroIdeal, I.val = ⊤ → w I = 1) ∧
  (∀ I J K : NonzeroIdeal, K.val = I.val * J.val → w K = w I * w J) ∧
  (∃ B : ℝ, ∀ I : NonzeroIdeal, ‖w I‖ ≤ B)

def dirichletTerm (w : NonzeroIdeal → ℂ) (s : ℂ) (I : NonzeroIdeal) : ℂ :=
  w I * (idealNorm I : ℂ) ^ (-s)

def idealSeries (w : NonzeroIdeal → ℂ) (s : ℂ) : ℂ :=
  ∑' I : NonzeroIdeal, dirichletTerm w s I

open Classical in
def excludedWeight (S : Finset PrimeIdeal) (I : NonzeroIdeal) : ℂ :=
  if ∀ P ∈ S, ¬ I.val ≤ P.val.val then 1 else 0

def deletionFactor (S : Finset PrimeIdeal) (s : ℂ) : ℂ :=
  ∏ P ∈ S, (1 - (idealNorm P.val : ℂ) ^ (-s))

def halfPlane (a : ℝ) : Set ℂ := {s | a < s.re}

def residue : ℝ := Real.pi / (3 * Real.sqrt 3)

def absoluteConvergenceStatement : Prop :=
  ∀ (w : NonzeroIdeal → ℂ) (s : ℂ), (∃ B : ℝ, ∀ I, ‖w I‖ ≤ B) →
    1 < s.re → Summable (fun I => ‖dirichletTerm w s I‖)

def eulerProductStatement : Prop :=
  ∀ (w : NonzeroIdeal → ℂ) (s : ℂ), IsCompleteWeight w → 1 < s.re →
    HasProd (fun P : PrimeIdeal => (1 - dirichletTerm w s P.val)⁻¹) (idealSeries w s) ∧
      idealSeries w s ≠ 0

def reciprocalStatement : Prop :=
  ∀ (w : NonzeroIdeal → ℂ) (s : ℂ), IsCompleteWeight w → 1 < s.re →
    idealSeries (fun I => (idealMobius I : ℂ) * w I) s = (idealSeries w s)⁻¹

/-- The holomorphic numerator gives a meromorphic continuation by division by s - 1.
Its nonzero value at 1 is the residue and ensures a simple pole. -/
def continuationStatement : Prop :=
  ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (halfPlane (1 / 2)) ∧ G 1 = (residue : ℂ) ∧
    residue > 0 ∧ ∀ s : ℂ, 1 < s.re → G s = (s - 1) * idealSeries (fun _ => 1) s

def deletionStatement : Prop :=
  ∀ S : Finset PrimeIdeal,
    (∀ s : ℂ, 1 < s.re →
      idealSeries (excludedWeight S) s = deletionFactor S s * idealSeries (fun _ => 1) s) ∧
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (halfPlane (1 / 2)) ∧
      G 1 = (residue : ℂ) * deletionFactor S 1 ∧
      (∃ r : ℝ, 0 < r ∧ G 1 = (r : ℂ)) ∧
      ∀ s : ℂ, 1 < s.re → G s = (s - 1) * idealSeries (excludedWeight S) s

end
end LocalUniformity.Eisenstein.ZZetaSpec
