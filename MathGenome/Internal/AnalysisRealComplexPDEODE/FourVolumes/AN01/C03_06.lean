import Mathlib.Analysis.RCLike.Basic

open Filter Topology Uniformity

namespace FourVolumes.AN01

private theorem uniform_iff_norm {D K : Type*} [MetricSpace D] [RCLike K] (f : D → K) :
    UniformContinuous f ↔
      Tendsto (fun p : D × D => ‖f p.1 - f p.2‖) (𝓤 D) (𝓝 0) := by
  unfold UniformContinuous
  rw [tendsto_uniformity_iff_dist_tendsto_zero]
  simp only [dist_eq_norm]

private theorem bounded_product {D K : Type*} [MetricSpace D] [RCLike K]
    (f g : D → K) (hf : UniformContinuous f) (hg : UniformContinuous g)
    (A B : ℝ) (ha : ∀ x, ‖f x‖ ≤ A) (hb : ∀ x, ‖g x‖ ≤ B) :
    UniformContinuous (fun x => f x * g x) ∧
    ∀ x y, ‖f x * g x - f y * g y‖ ≤ A * ‖g x - g y‖ + B * ‖f x - f y‖ := by
  have bound (x y : D) :
      ‖f x * g x - f y * g y‖ ≤ A * ‖g x - g y‖ + B * ‖f x - f y‖ := by
    rw [show f x * g x - f y * g y = f x * (g x - g y) + g y * (f x - f y) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (ha x) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (hb y) (norm_nonneg _))
  refine ⟨(uniform_iff_norm _).2 ?_, bound⟩
  have h := (((uniform_iff_norm g).1 hg).const_mul A).add
    (((uniform_iff_norm f).1 hf).const_mul B)
  rw [mul_zero, mul_zero, add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => norm_nonneg _) (fun p => bound p.1 p.2)

theorem uniformAlgebra :
  ∀ {X : Type*} [MetricSpace X] {E : Set X} {K : Type*} [RCLike K]
    (f g : E → K), UniformContinuous f → UniformContinuous g →
    (∀ A B : ℝ, (∀ x, ‖f x‖ ≤ A) → (∀ x, ‖g x‖ ≤ B) →
      UniformContinuous (fun x => f x * g x) ∧
      ∀ x y, ‖f x * g x - f y * g y‖ ≤ A * ‖g x - g y‖ + B * ‖f x - f y‖) ∧
    (∀ m : ℝ, 0 < m → (∀ x, m ≤ ‖g x‖) →
      UniformContinuous (fun x => 1 / g x) ∧
      (∀ x y, ‖1 / g x - 1 / g y‖ ≤ (m ^ 2)⁻¹ * ‖g x - g y‖) ∧
      ((∃ A : ℝ, ∀ x, ‖f x‖ ≤ A) → UniformContinuous (fun x => f x / g x))) := by
  intro X inst E K instK f g hf hg
  refine ⟨bounded_product f g hf hg, ?_⟩
  intro m hm lower
  have nz (x : E) : g x ≠ 0 := norm_pos_iff.mp (hm.trans_le (lower x))
  have bound (x y : E) : ‖1 / g x - 1 / g y‖ ≤ (m ^ 2)⁻¹ * ‖g x - g y‖ := by
    rw [one_div, one_div, inv_sub_inv (nz x) (nz y), norm_div, norm_mul,
      norm_sub_rev, mul_comm ((m ^ 2)⁻¹), ← div_eq_mul_inv]
    apply div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos hm 2)
    rw [sq]
    exact mul_le_mul (lower x) (lower y) hm.le (norm_nonneg _)
  have hi : UniformContinuous (fun x => 1 / g x) := by
    apply (uniform_iff_norm _).2
    have h := ((uniform_iff_norm g).1 hg).const_mul ((m ^ 2)⁻¹)
    rw [mul_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => norm_nonneg _) (fun p => bound p.1 p.2)
  refine ⟨hi, bound, ?_⟩
  rintro ⟨A, ha⟩
  have hb (x : E) : ‖1 / g x‖ ≤ m⁻¹ := by
    rw [one_div, norm_inv]
    simpa only [one_div] using one_div_le_one_div_of_le hm (lower x)
  simpa only [div_eq_mul_inv, one_mul] using
    (bounded_product f _ hf hi A m⁻¹ ha hb).1

end FourVolumes.AN01
