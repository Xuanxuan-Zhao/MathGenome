import Mathlib.Analysis.Calculus.Deriv.Basic

open Set

namespace Specs.FourVolumes.AN01

def rolle : Prop :=
  ∀ (f : ℝ → ℝ) (a b : ℝ), a < b →
    ContinuousOn f (Icc a b) →
    (∀ x ∈ Ioo a b, DifferentiableAt ℝ f x) →
    f a = f b → ∃ c ∈ Ioo a b, deriv f c = 0

end Specs.FourVolumes.AN01
