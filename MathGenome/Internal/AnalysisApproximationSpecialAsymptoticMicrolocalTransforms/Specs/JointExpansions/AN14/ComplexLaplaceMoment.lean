import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

open MeasureTheory Set
namespace JointExpansions.AN14.Specs

def complexLaplaceMoment : Prop :=
  ∀ (z a : ℂ), 0 < z.re → 0 < a.re → ∀ n : ℕ,
    IntegrableOn (fun t : ℝ => Complex.exp (-(z * t)) * (t : ℂ) ^ (a + n - 1)) (Ioi 0) ∧
    (∫ t : ℝ in Ioi 0, Complex.exp (-(z * t)) * (t : ℂ) ^ (a + n - 1)) =
      Complex.Gamma (a + n) * z ^ (-a - n)

end JointExpansions.AN14.Specs
