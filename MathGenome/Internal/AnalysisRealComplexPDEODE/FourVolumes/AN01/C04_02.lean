import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.C04_01
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.C04_02

open Set

namespace FourVolumes.AN01

theorem lagrangeMeanValue (f : ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, DifferentiableAt ℝ f x) :
    ∃ c ∈ Ioo a b, f b - f a = deriv f c * (b - a) :=
  SingleVariableAnalysis.lagrange_deriv f a b hab hf hd

theorem cauchyMeanValue (f g : ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b))
    (hd : ∀ x ∈ Ioo a b, DifferentiableAt ℝ f x)
    (hgd : ∀ x ∈ Ioo a b, DifferentiableAt ℝ g x) :
    ∃ d ∈ Ioo a b, (f b - f a) * deriv g d = (g b - g a) * deriv f d :=
  SingleVariableAnalysis.cauchy_mean_value f g a b hab hf hg hd hgd

theorem cauchyMeanValueRatio (f g : ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b))
    (hd : ∀ x ∈ Ioo a b, DifferentiableAt ℝ f x)
    (hgd : ∀ x ∈ Ioo a b, DifferentiableAt ℝ g x)
    (hn : ∀ x ∈ Ioo a b, deriv g x ≠ 0) :
    g b - g a ≠ 0 ∧ ∃ d ∈ Ioo a b, deriv g d ≠ 0 ∧
      (f b - f a) * deriv g d = (g b - g a) * deriv f d ∧
      (f b - f a) / (g b - g a) = deriv f d / deriv g d := by
  have hB : g b - g a ≠ 0 := by
    intro h
    obtain ⟨d, hmem, hz⟩ := rolle g a b hab hg hgd (sub_eq_zero.mp h).symm
    exact hn d hmem hz
  obtain ⟨d, hmem, he⟩ := cauchyMeanValue f g a b hab hf hg hd hgd
  refine ⟨hB, d, hmem, hn d hmem, he, (div_eq_div_iff hB (hn d hmem)).mpr ?_⟩
  exact he.trans (mul_comm _ _)

private theorem subintervalMeanValue {f : ℝ → ℝ} {a b x y : ℝ}
    (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ f t)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x < y) :
    ∃ c ∈ Ioo a b, f y - f x = deriv f c * (y - x) := by
  have hi : Ioo x y ⊆ Ioo a b := Ioo_subset_Ioo hx.1 hy.2
  obtain ⟨c, hc, he⟩ := lagrangeMeanValue f x y hxy
    (hf.mono (Icc_subset_Icc hx.1 hy.2)) (fun t ht => hd t (hi ht))
  exact ⟨c, hi hc, he⟩

theorem incrementBound (f : ℝ → ℝ) (a b : ℝ) (_hab : a < b)
    (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, DifferentiableAt ℝ f x)
    (M : ℝ) (hm : ∀ x ∈ Ioo a b, |deriv f x| ≤ M) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f y - f x| ≤ M * |y - x| := by
  have bound (x : ℝ) (hx : x ∈ Icc a b) (y : ℝ) (hy : y ∈ Icc a b)
      (hxy : x < y) : |f y - f x| ≤ M * |y - x| := by
    obtain ⟨c, hc, he⟩ := subintervalMeanValue hf hd hx hy hxy
    rw [he, abs_mul]
    exact mul_le_mul_of_nonneg_right (hm c hc) (abs_nonneg _)
  intro x hx y hy
  rcases lt_trichotomy x y with h | rfl | h
  · exact bound x hx y hy h
  · simp
  · rw [abs_sub_comm (f y), abs_sub_comm y]
    exact bound y hy x hx h

theorem strictMonoOfPositiveDeriv (f : ℝ → ℝ) (a b : ℝ) (_hab : a < b)
    (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, DifferentiableAt ℝ f x)
    (hp : ∀ x ∈ Ioo a b, 0 < deriv f x) :
    StrictMonoOn f (Icc a b) := by
  intro x hx y hy hxy
  obtain ⟨c, hc, he⟩ := subintervalMeanValue hf hd hx hy hxy
  exact sub_pos.mp (he.symm ▸ mul_pos (hp c hc) (sub_pos.mpr hxy) : 0 < f y - f x)

end FourVolumes.AN01
