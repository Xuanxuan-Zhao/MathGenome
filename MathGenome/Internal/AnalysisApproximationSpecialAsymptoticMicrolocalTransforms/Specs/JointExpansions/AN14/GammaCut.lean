import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

open MeasureTheory Set Complex
namespace JointExpansions.AN14

noncomputable def upperGamma (a : ℂ) (x : ℝ) : ℂ :=
  ∫ t in Ioi x, (Real.exp (-t) : ℂ) * (t : ℂ) ^ (a - 1)

namespace Specs

def upperGamma_integrable : Prop :=
  ∀ (a : ℂ) (x : ℝ), 0 < x →
    IntegrableOn (fun t : ℝ => (Real.exp (-t) : ℂ) * (t : ℂ) ^ (a - 1)) (Ioi x)

def upperGamma_entire : Prop :=
  ∀ (x : ℝ), 0 < x → Differentiable ℂ (fun a => upperGamma a x)

def partialGamma_add_upperGamma : Prop :=
  ∀ (a : ℂ) (x : ℝ), 0 < x → 0 < a.re →
    IntervalIntegrable (fun t : ℝ => (Real.exp (-t) : ℂ) * (t : ℂ) ^ (a - 1)) volume 0 x ∧
    partialGamma a x + upperGamma a x = Gamma a

def upperGamma_add_one : Prop :=
  ∀ (a : ℂ) (x : ℝ), 0 < x →
    upperGamma (a + 1) x = a * upperGamma a x + Real.exp (-x) * (x : ℂ) ^ a

def lowerGamma_add_one : Prop :=
  ∀ (a : ℂ) (x : ℝ), 0 < x → 0 < a.re →
    partialGamma (a + 1) x = a * partialGamma a x - Real.exp (-x) * (x : ℂ) ^ a

def upperGamma_uniform_bound : Prop :=
  ∀ K : Set ℂ, IsCompact K → ∃ C X : ℝ, 0 < C ∧ 0 < X ∧
    ∀ x : ℝ, X ≤ x → ∀ a ∈ K, ‖upperGamma a x‖ ≤ C * (Real.exp (-x) * x ^ (a.re - 1))

end Specs
end JointExpansions.AN14
