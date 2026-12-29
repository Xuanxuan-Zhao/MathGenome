import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

open MeasureTheory Set
namespace JointExpansions.AN14

noncomputable def gammaMoment (k : ℕ) (z : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (z - 1) * ((Real.log t : ℂ) ^ k * (Real.exp (-t) : ℂ))

namespace Specs

def gammaMoment_integrable : Prop :=
  ∀ (k : ℕ) (z : ℂ), 0 < z.re → IntegrableOn (gammaMoment k z) (Ioi 0)

def gammaMoment_majorant : Prop :=
  ∀ (k : ℕ) (d D : ℝ), 0 < d → d ≤ D →
    ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧
      ∀ z : ℂ, d ≤ z.re → z.re ≤ D → ∀ t : ℝ, 0 < t → ‖gammaMoment k z t‖ ≤ g t

def iteratedDeriv_Gamma_eq_integral : Prop :=
  ∀ (k : ℕ) (z : ℂ), 0 < z.re →
    iteratedDeriv k Complex.Gamma z = ∫ t in Ioi (0 : ℝ), gammaMoment k z t

end Specs
end JointExpansions.AN14
