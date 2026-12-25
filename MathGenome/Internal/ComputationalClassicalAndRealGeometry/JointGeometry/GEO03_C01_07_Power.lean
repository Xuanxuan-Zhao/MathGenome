import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_Affine
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C01_07_Power

open EuclideanGeometry
open scoped RealInnerProductSpace

namespace JointGeometry.GEO03

theorem signedIntersectionProduct : Specs.GEO03.SignedIntersectionProduct := by
  intro V P _ _ _ _ s hr p u hu t₁ t₂ h₁ h₂ hmeet
  let b := 2 * ⟪p -ᵥ s.center, u⟫
  have hquad (t : ℝ) :
      t • u +ᵥ p ∈ s ↔ t ^ 2 + b * t + s.power p = 0 := by
    rw [← Sphere.power_eq_zero_iff_mem_sphere hr.le]
    simp only [Sphere.power, dist_eq_norm_vsub V, vadd_vsub_assoc, b]
    rw [add_comm (t • u), norm_add_sq_real, real_inner_smul_right, norm_smul, hu,
      mul_one, Real.norm_eq_abs, sq_abs]
    constructor <;> intro h <;> linarith only [h]
  have hroot₁ := (hquad t₁).mp h₁
  have hroot₂ := (hquad t₂).mp h₂
  have hsum : t₂ + t₁ + b = 0 := by
    rcases hmeet with hne | hcontact
    · have hfactor : (t₂ - t₁) * (t₂ + t₁ + b) = 0 := by
        linear_combination hroot₂ - hroot₁
      exact (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr hne.symm)
    · have hother : (-b - t₁) ^ 2 + b * (-b - t₁) + s.power p = 0 := by
        linear_combination hroot₁
      have he₁ := hcontact (-b - t₁) ((hquad _).mpr hother)
      have he₂ := hcontact t₂ h₂
      linarith only [he₁, he₂]
  have hprod : t₁ * t₂ = s.power p := by
    linear_combination t₁ * hsum - hroot₁
  refine ⟨hprod, fun he => ?_⟩
  rw [dist_comm, dist_eq_norm_vsub V, vadd_vsub, norm_smul, hu, mul_one,
    Real.norm_eq_abs, sq_abs, ← hprod, ← he, pow_two]

theorem equalPowerLine : Specs.GEO03.EqualPowerLine := by
  intro V P _ _ _ _ hdim s s' hr hr' hc
  let : Fact (Module.finrank ℝ V = 2) := ⟨hdim⟩
  let n : V := s'.center -ᵥ s.center
  have hn : n ≠ 0 := vsub_ne_zero.mpr hc.symm
  let c : ℝ := (‖n‖ ^ 2 + s.radius ^ 2 - s'.radius ^ 2) / 2
  let a : P := (c / ‖n‖ ^ 2) • n +ᵥ s.center
  have ha : ⟪a -ᵥ s.center, n⟫ = c := by
    have hden : ‖n‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)
    simp only [a, vadd_vsub, real_inner_smul_left, real_inner_self_eq_norm_sq]
    exact div_mul_cancel₀ c hden
  have hpower (x : P) : s.power x = s'.power x ↔ ⟪x -ᵥ s.center, n⟫ = c := by
    have hx : x -ᵥ s'.center = (x -ᵥ s.center) - n :=
      (vsub_sub_vsub_cancel_right x s'.center s.center).symm
    simp only [Sphere.power, dist_eq_norm_vsub V, hx, norm_sub_sq_real, c]
    constructor <;> intro h <;> linarith only [h]
  have hdimPerp : Module.finrank ℝ (ℝ ∙ n)ᗮ = 1 :=
    Submodule.finrank_orthogonal_span_singleton (n := 1) hn
  have : Nontrivial (ℝ ∙ n)ᗮ := Module.nontrivial_of_finrank_pos (hdimPerp ▸ Nat.zero_lt_one)
  obtain ⟨w, hw⟩ := exists_ne (0 : (ℝ ∙ n)ᗮ)
  let u : V := w
  have hu : u ≠ 0 := fun h => hw (Subtype.ext h)
  have huPerp : u ∈ (ℝ ∙ n)ᗮ := w.property
  have hspan : (ℝ ∙ n)ᗮ = ℝ ∙ u :=
    eq_span_singleton_of_mem_of_finrank_eq_one hdimPerp huPerp hu
  have hline : {x : P | s.power x = s'.power x} = (line ℝ a u hu : Set P) := by
    ext x
    change s.power x = s'.power x ↔ x ∈ translatedFlat ℝ a (ℝ ∙ u)
    rw [hpower, mem_translatedFlat, ← hspan, Submodule.mem_orthogonal_singleton_iff_inner_left]
    have hx : x -ᵥ a = (x -ᵥ s.center) - (a -ᵥ s.center) :=
      (vsub_sub_vsub_cancel_right x a s.center).symm
    rw [hx, inner_sub_left, ha, sub_eq_zero]
  have hcommon (x : P) (hx : x ∈ s) (hx' : x ∈ s') : x ∈ line ℝ a u hu := by
    have he : s.power x = s'.power x :=
      ((Sphere.power_eq_zero_iff_mem_sphere hr.le).mpr hx).trans
        ((Sphere.power_eq_zero_iff_mem_sphere hr'.le).mpr hx').symm
    change x ∈ (line ℝ a u hu : Set P)
    rw [← hline]
    exact he
  refine ⟨a, u, hu, Submodule.mem_orthogonal_singleton_iff_inner_left.mp huPerp,
    hline, hcommon, ?_⟩
  intro A B _ hA hA' hB hB'
  apply affineSpan_le_of_subset_coe
  intro x hx
  rcases Set.mem_insert_iff.mp hx with hx | hx
  · rw [hx]
    exact hcommon A hA hA'
  · rw [Set.mem_singleton_iff.mp hx]
    exact hcommon B hB hB'

end JointGeometry.GEO03
