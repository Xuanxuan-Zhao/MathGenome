import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

open Set
namespace JointExpansions.AN14.Specs

def Gamma_bohrMollerup_properties : Prop :=
  (∀ x : ℝ, 0 < x → Complex.Gamma x = (Real.Gamma x : ℂ)) ∧
  (∀ x : ℝ, 0 < x → 0 < Real.Gamma x) ∧
  Real.Gamma 1 = 1 ∧
  (∀ x : ℝ, 0 < x → Real.Gamma (x + 1) = x * Real.Gamma x) ∧
  ConvexOn ℝ (Ioi 0) (Real.log ∘ Real.Gamma)

def Gamma_bohrMollerup_unique : Prop :=
  ∀ f : ℝ → ℝ, (∀ x : ℝ, 0 < x → 0 < f x) → f 1 = 1 →
    (∀ x : ℝ, 0 < x → f (x + 1) = x * f x) →
    ConvexOn ℝ (Ioi 0) (Real.log ∘ f) → EqOn f Real.Gamma (Ioi 0)

end JointExpansions.AN14.Specs
