import Mathlib.Analysis.Calculus.Deriv.Basic

open Set

namespace Specs.FourVolumes.AN01

def lagrangeMeanValue : Prop :=
  ∀ (f : ℝ → ℝ) (a b : ℝ) (_ : a < b)
    (_ : ContinuousOn f (Icc a b))
    (_ : ∀ x ∈ Ioo a b, DifferentiableAt ℝ f x),
    ∃ c ∈ Ioo a b, f b - f a = deriv f c * (b - a)

def cauchyMeanValue : Prop :=
  ∀ (f g : ℝ → ℝ) (a b : ℝ) (_ : a < b)
    (_ : ContinuousOn f (Icc a b))
    (_ : ContinuousOn g (Icc a b))
    (_ : ∀ x ∈ Ioo a b, DifferentiableAt ℝ f x)
    (_ : ∀ x ∈ Ioo a b, DifferentiableAt ℝ g x),
    ∃ d ∈ Ioo a b, (f b - f a) * deriv g d = (g b - g a) * deriv f d

def cauchyMeanValueRatio : Prop :=
  ∀ (f g : ℝ → ℝ) (a b : ℝ) (_ : a < b)
    (_ : ContinuousOn f (Icc a b))
    (_ : ContinuousOn g (Icc a b))
    (_ : ∀ x ∈ Ioo a b, DifferentiableAt ℝ f x)
    (_ : ∀ x ∈ Ioo a b, DifferentiableAt ℝ g x)
    (_ : ∀ x ∈ Ioo a b, deriv g x ≠ 0),
    g b - g a ≠ 0 ∧ ∃ d ∈ Ioo a b, deriv g d ≠ 0 ∧
      (f b - f a) * deriv g d = (g b - g a) * deriv f d ∧
      (f b - f a) / (g b - g a) = deriv f d / deriv g d

def incrementBound : Prop :=
  ∀ (f : ℝ → ℝ) (a b : ℝ) (_ : a < b)
    (_ : ContinuousOn f (Icc a b))
    (_ : ∀ x ∈ Ioo a b, DifferentiableAt ℝ f x)
    (M : ℝ) (_ : ∀ x ∈ Ioo a b, |deriv f x| ≤ M),
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f y - f x| ≤ M * |y - x|

def strictMonoOfPositiveDeriv : Prop :=
  ∀ (f : ℝ → ℝ) (a b : ℝ) (_ : a < b)
    (_ : ContinuousOn f (Icc a b))
    (_ : ∀ x ∈ Ioo a b, DifferentiableAt ℝ f x)
    (_ : ∀ x ∈ Ioo a b, 0 < deriv f x),
    StrictMonoOn f (Icc a b)

end Specs.FourVolumes.AN01
