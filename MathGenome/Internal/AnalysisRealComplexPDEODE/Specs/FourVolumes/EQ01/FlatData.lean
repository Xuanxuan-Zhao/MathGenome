import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
open scoped ContDiff
namespace FourVolumes.EQ01

def flatData (t : ℝ) : ℝ := if 0 < t then Real.exp (-1 / t^2) else 0

namespace Specs

def smooth : Prop := ContDiff ℝ ∞ flatData

def flat : Prop := ∀ (j : ℕ) (t : ℝ), t ≤ 0 → iteratedDeriv j flatData t = 0

def bounded : Prop := ∀ t : ℝ, |flatData t| ≤ 1

def cauchy : Prop := ∀ (j : ℕ) (t : ℝ), 0 < t →
    |iteratedDeriv j flatData t| ≤ (j.factorial : ℝ) * (4 / t)^j * Real.exp (-1 / (5*t^2))

def gevrey : Prop := ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ) (t : ℝ),
    |iteratedDeriv j flatData t| ≤ C^j * (j.factorial : ℝ) ^ (3 / 2 : ℝ)

end Specs
end FourVolumes.EQ01
