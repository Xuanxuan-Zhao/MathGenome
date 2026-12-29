import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace JointExpansions.AN15
open Set intervalIntegral

private lemma variation {A B : ℝ} (hab : A ≤ B) {r d : ℝ → ℝ}
    (hr : ContinuousOn r (Icc A B)) (hd : ContinuousOn d (Icc A B))
    (hder : ∀ x ∈ Ioo A B, HasDerivAt r (d x) x)
    (hs : (∀ x, d x ≤ 0) ∨ (∀ x, 0 ≤ d x)) :
    (∫ x in A..B, |d x|) ≤ |r B| + |r A| := by
  have h := integral_eq_sub_of_hasDerivAt_of_le hab hr hder (hd.intervalIntegrable_of_Icc hab)
  rcases hs with hs | hs
  · simp_rw [fun x => abs_of_nonpos (hs x)]
    rw [integral_neg, h]
    exact (neg_le_abs _).trans (abs_sub _ _)
  · simp_rw [fun x => abs_of_nonneg (hs x)]
    rw [h]
    exact (le_abs_self _).trans (abs_sub _ _)

theorem firstDerivative :
  ∀ {A B σ L : ℝ} {φ : ℝ → ℝ} {a : ℝ → ℂ},
    A ≤ B → 0 < σ → 0 < L →
    ContDiffOn ℝ 2 φ (Icc A B) → ContDiffOn ℝ 1 a (Icc A B) →
    (∀ x ∈ Icc A B, σ ≤ |derivWithin φ (Icc A B) x|) →
    (MonotoneOn (derivWithin φ (Icc A B)) (Icc A B) ∨
      AntitoneOn (derivWithin φ (Icc A B)) (Icc A B)) →
    ‖∫ x in A..B, Complex.exp (Complex.I * L * φ x) * a x‖ ≤
      (4 * sSup ((fun x => ‖a x‖) '' Icc A B) +
       ∫ x in A..B, ‖derivWithin a (Icc A B) x‖) / (L * σ) := by
  intro A B σ L φ a hab hσ hL hp ha hlow hm
  rcases hab.eq_or_lt with h | h
  · subst B
    simp
    positivity
  have hu := uniqueDiffOn_Icc h
  let S := Icc A B
  let g := derivWithin φ S
  let r := g⁻¹
  let d := fun x => -derivWithin g S x / g x ^ 2
  have hg : ContDiffOn ℝ 1 g S := hp.derivWithin hu (by norm_num)
  have hn : ∀ x ∈ S, g x ≠ 0 := fun x hx => abs_pos.mp (hσ.trans_le (hlow x hx))
  have hr : ContinuousOn r S := hg.continuousOn.inv₀ hn
  have hd : ContinuousOn d S :=
    (hg.continuousOn_derivWithin hu le_rfl).neg.div (hg.continuousOn.pow 2)
      (fun x hx => pow_ne_zero _ (hn x hx))
  have hder : ∀ x ∈ Ioo A B, HasDerivAt r (d x) x := by
    intro x hx
    have hx' := Ioo_subset_Icc_self hx
    exact ((hg.differentiableOn one_ne_zero x hx').hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)).inv (hn x hx')
  have rb : ∀ x ∈ S, |r x| ≤ σ⁻¹ := by
    intro x hx
    rw [show r x = (g x)⁻¹ from rfl, abs_inv]
    exact (inv_le_inv₀ (hσ.trans_le (hlow x hx)) hσ).mpr (hlow x hx)
  have hv : (∫ x in A..B, |d x|) ≤ σ⁻¹ + σ⁻¹ := by
    refine (variation hab hr hd hder ?_).trans
      (add_le_add (rb B ⟨hab, le_rfl⟩) (rb A ⟨le_rfl, hab⟩))
    rcases hm with hm | hm
    · exact Or.inl fun x => div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hm.derivWithin_nonneg) (sq_nonneg _)
    · exact Or.inr fun x => div_nonneg (neg_nonneg.mpr hm.derivWithin_nonpos) (sq_nonneg _)
  let c : ℂ := Complex.I * L
  let E := fun x => Complex.exp (c * φ x)
  let b := derivWithin a S
  let F := fun x => E x * a x * (r x : ℂ)
  let R := fun x => E x * (b x * (r x : ℂ) + a x * (d x : ℂ))
  have hcE : ContinuousOn E S :=
    (Complex.continuous_ofReal.comp_continuousOn hp.continuousOn |>.const_mul c).cexp
  have hca := ha.continuousOn
  have hcb : ContinuousOn b S := ha.continuousOn_derivWithin hu le_rfl
  have hcr := Complex.continuous_ofReal.comp_continuousOn hr
  have hcd := Complex.continuous_ofReal.comp_continuousOn hd
  have hcF : ContinuousOn F S := (hcE.mul hca).mul hcr
  have hcR : ContinuousOn R S := hcE.mul ((hcb.mul hcr).add (hca.mul hcd))
  have hF : ∀ x ∈ Ioo A B, HasDerivAt F (c * (E x * a x) + R x) x := by
    intro x hx
    have hx' := Ioo_subset_Icc_self hx
    have mem := Icc_mem_nhds hx.1 hx.2
    have hφ : HasDerivAt φ (g x) x :=
      (hp.differentiableOn (by norm_num) x hx').hasDerivWithinAt.hasDerivAt mem
    have hE : HasDerivAt E (E x * (c * (g x : ℂ))) x :=
      (hφ.ofReal_comp.const_mul c).cexp
    have hax : HasDerivAt a (b x) x :=
      (ha.differentiableOn one_ne_zero x hx').hasDerivWithinAt.hasDerivAt mem
    convert (hE.mul hax).mul (hder x hx).ofReal_comp using 1
    have nz : (g x : ℂ) ≠ 0 := by exact_mod_cast hn x hx'
    simp only [R, r, Pi.mul_apply, Pi.inv_apply, Complex.ofReal_inv]
    field_simp
    ring
  have hmain : c * (∫ x in A..B, E x * a x) + (∫ x in A..B, R x) = F B - F A := by
    have hi : IntervalIntegrable (fun x => c * (E x * a x)) MeasureTheory.volume A B :=
      ((hcE.mul hca).const_mul c).intervalIntegrable_of_Icc hab
    have hj := hcR.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hab
    rw [← integral_const_mul, ← integral_add hi hj]
    exact integral_eq_sub_of_hasDerivAt_of_le hab hcF hF (hi.add hj)
  let M := sSup ((fun x => ‖a x‖) '' S)
  have aM : ∀ x ∈ S, ‖a x‖ ≤ M := fun x hx =>
    le_csSup (isCompact_Icc.bddAbove_image hca.norm) (mem_image_of_mem _ hx)
  have hM := (norm_nonneg _).trans (aM A ⟨le_rfl, hab⟩)
  have nE : ∀ x, ‖E x‖ = 1 := by
    intro x
    simp [E, c, Complex.norm_exp]
  have nF : ∀ x ∈ S, ‖F x‖ ≤ M * σ⁻¹ := by
    intro x hx
    simp only [F, norm_mul, nE, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (aM x hx) (rb x hx) (abs_nonneg _) hM
  have nR : ‖∫ x in A..B, R x‖ ≤
      σ⁻¹ * (∫ x in A..B, ‖b x‖) + M * (σ⁻¹ + σ⁻¹) := by
    have hi := (hcb.norm.const_mul σ⁻¹).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hab
    have hj := (hd.abs.const_mul M).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hab
    refine (norm_integral_le_integral_norm hab).trans
      ((integral_mono_on hab (hcR.norm.intervalIntegrable_of_Icc hab) (hi.add hj) ?_).trans ?_)
    · intro x hx
      simp only [R, norm_mul, nE, one_mul]
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [mul_comm σ⁻¹]
      exact add_le_add (mul_le_mul_of_nonneg_left (rb x hx) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (aM x hx) (abs_nonneg _))
    · rw [integral_add hi hj, integral_const_mul, integral_const_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hv hM)
  have est := (norm_sub_le (F B - F A) (∫ x in A..B, R x)).trans
    (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (nF B ⟨hab, le_rfl⟩) (nF A ⟨le_rfl, hab⟩))) nR)
  rw [← eq_sub_of_add_eq hmain, norm_mul, show ‖c‖ = L by
    simp [c, Complex.norm_real, abs_of_pos hL]] at est
  change ‖∫ x in A..B, E x * a x‖ ≤ (4 * M + ∫ x in A..B, ‖b x‖) / (L * σ)
  rw [le_div_iff₀ (mul_pos hL hσ)]
  have he := mul_le_mul_of_nonneg_right est hσ.le
  field_simp at he
  linarith only [he]

end JointExpansions.AN15
