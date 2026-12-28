import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D04_03
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.D04_01
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp

namespace FourVolumeAnalysis.AN17
open VariationalNotes.ConvexAnalysis
open Set

private noncomputable def penalty (τ x : ℝ) : WithTop ℝ := ↑(τ * |x|)

private lemma assumptions {τ : ℝ} (ht : 0 < τ) :
    Proper (penalty τ) ∧ IsConvex (penalty τ) ∧ IsLowerSemicontinuous (penalty τ) := by
  refine ⟨⟨0, WithTop.coe_lt_top _⟩, ?_, ?_⟩
  · intro x hx y hy a b ha hb _
    simp only [epigraph, mem_ofPred_eq, penalty, WithTop.coe_le_coe, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx hy ⊢
    have h := mul_le_mul_of_nonneg_left (abs_add_le (a*x.1) (b*y.1)) ht.le
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h
    nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]
  · intro a
    simp only [penalty, WithTop.coe_lt_coe]
    exact isOpen_lt continuous_const (continuous_const.mul continuous_id.abs)

private lemma support {τ : ℝ} (ht : 0 < τ) (x a : ℝ) :
    InnerProductSpace.toDual ℝ ℝ a ∈ subdifferential (penalty τ) x ↔
      if 0 < x then a = τ else if x < 0 then a = -τ else a ∈ Icc (-τ) τ := by
  simp only [subdifferential, mem_ofPred_eq, penalty, WithTop.coe_eq_coe,
    WithTop.coe_le_coe, InnerProductSpace.toDual_apply_apply, Real.inner_apply,
    exists_eq_left']
  constructor
  · intro h
    have h0 := h 0
    have h2 := h (2*x)
    rw [abs_zero] at h0
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h2
    split_ifs with hp hn
    · rw [abs_of_pos hp] at h0 h2
      apply mul_right_cancel₀ hp.ne'
      nlinarith
    · rw [abs_of_neg hn] at h0 h2
      apply mul_right_cancel₀ hn.ne
      nlinarith
    · obtain rfl : x = 0 := by linarith
      have hp' := h 1
      have hn' := h (-1)
      norm_num at hp' hn'
      exact ⟨by linarith, by linarith⟩
  · split_ifs with hp hn
    · rintro rfl y
      rw [abs_of_pos hp]
      nlinarith [mul_le_mul_of_nonneg_left (le_abs_self y) ht.le]
    · intro ha y
      rw [ha, abs_of_neg hn]
      nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs y) ht.le]
    · intro ha y
      obtain rfl : x = 0 := by linarith
      rw [abs_zero]
      rcases le_total 0 y with hy|hy
      · rw [abs_of_nonneg hy]
        nlinarith [mul_le_mul_of_nonneg_right ha.2 hy]
      · rw [abs_of_nonpos hy]
        nlinarith [mul_le_mul_of_nonpos_right ha.1 hy]

private lemma prox {τ μ : ℝ} (ht : 0 < τ) (hm : 0 < μ) (x : ℝ) :
    proximalMap (penalty τ) μ x = Real.sign x * max (|x| - μ*τ) 0 := by
  obtain ⟨hp,hc,hl⟩ := assumptions ht
  symm
  rw [proximalMap_characterization _ hp hc hl μ hm, support ht, smul_eq_mul]
  by_cases h : |x| ≤ μ*τ
  · rw [max_eq_right (sub_nonpos.mpr h), mul_zero, sub_zero, ite_eq_right (lt_irrefl _),
      ite_eq_right (lt_irrefl _), mem_Icc, ← div_eq_inv_mul, le_div_iff₀ hm, div_le_iff₀ hm]
    constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]
  rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge h))]
  have hb := mul_pos hm ht
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx] at *
    rw [Real.sign_of_pos (by linarith : 0 < x), one_mul, ite_eq_left (by linarith : 0 < x - μ*τ)]
    field_simp
    ring
  · rw [abs_of_nonpos hx] at *
    rw [Real.sign_of_neg (by linarith : x < 0), neg_one_mul,
      ite_eq_right (by linarith : ¬ 0 < -(-x - μ*τ)), ite_eq_left (by linarith : -(-x - μ*τ) < 0)]
    field_simp
    ring

private lemma formulas {τ μ : ℝ} (ht : 0 < τ) (hm : 0 < μ) (x : ℝ) :
    let p := proximalMap (penalty τ) μ x
    (τ * |p| + (p - x)^2 / (2*μ) =
      if |x| ≤ μ*τ then x^2 / (2*μ) else τ * |x| - μ * τ^2 / 2) ∧
    (μ⁻¹ * (x - p) = if |x| ≤ μ*τ then x / μ else τ * Real.sign x) := by
  dsimp only
  rw [prox ht hm]
  by_cases h : |x| ≤ μ*τ
  · rw [max_eq_right (sub_nonpos.mpr h), mul_zero, ite_eq_left h, ite_eq_left h]
    simp [div_eq_inv_mul]
  rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge h)), ite_eq_right h, ite_eq_right h]
  have hb := mul_pos hm ht
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx] at *
    rw [Real.sign_of_pos (by linarith : 0 < x), one_mul, abs_of_pos (by linarith : 0 < x - μ*τ)]
    constructor <;> field_simp <;> ring
  · rw [abs_of_nonpos hx] at *
    rw [Real.sign_of_neg (by linarith : x < 0), neg_one_mul, abs_neg,
      abs_of_pos (by linarith : 0 < -x - μ*τ)]
    constructor <;> field_simp <;> ring

theorem soft_thresholding : Specs.soft_thresholding := by
  intro τ μ ht hm
  let f := penalty τ
  let e := realMoreauEnvelope f μ
  let b := μ * τ
  have hb : 0 < b := mul_pos hm ht
  obtain ⟨hp,hc,hl⟩ := assumptions ht
  obtain ⟨_,_,hobj,_,_,hcoe,_,hd,hlip⟩ :=
    subgradient_resolvent_and_envelope f hp hc hl μ hm
  have hg (x : ℝ) : HasDerivAt e (moreauGradient f μ x) x := by
    simpa only [InnerProductSpace.toDual_apply_apply, Real.inner_apply, mul_one,
      moreauGradient] using (hd x).hasDerivAt
  have he (x : ℝ) : HasDerivAt e (if |x| ≤ b then x / μ else τ * Real.sign x) x := by
    rw [← (formulas ht hm x).2]
    exact hg x
  refine ⟨support ht, prox ht hm, ?_, he, ?_, ?_⟩
  · intro x
    refine ⟨hcoe x, ?_⟩
    rw [← (formulas ht hm x).1]
    apply EReal.coe_injective
    refine (hcoe x).symm.trans ((hobj x).trans ?_)
    simp only [proximalObjective, Real.norm_eq_abs, sq_abs, f, penalty, ← WithTop.coe_add]
    rfl
  · intro x y
    change |deriv e x - deriv e y| ≤ _
    rw [(hg x).deriv, (hg y).deriv]
    simpa only [Real.norm_eq_abs] using hlip x y
  · have hi (x : ℝ) (hx : x ∈ Icc (-b) b) :
        HasDerivWithinAt (deriv e) (1 / μ) (Icc (-b) b) x := by
      apply ((hasDerivAt_id' x).div_const μ).hasDerivWithinAt.congr_of_mem _ hx
      intro y hy
      rw [(he y).deriv, ite_eq_left (abs_le.mpr hy)]
    have hn : HasDerivWithinAt (deriv e) 0 (Iic (-b)) (-b) := by
      apply (hasDerivAt_const (-b) (-τ)).hasDerivWithinAt.congr_of_mem _ self_mem_Iic
      intro y hy
      change y ≤ -b at hy
      rw [(he y).deriv, Real.sign_of_neg (by linarith : y < 0), abs_of_neg (by linarith : y < 0)]
      split
      · apply (div_eq_iff hm.ne').mpr
        unfold b at *
        linarith
      · ring
    have hs : HasDerivWithinAt (deriv e) 0 (Ici b) b := by
      apply (hasDerivAt_const b τ).hasDerivWithinAt.congr_of_mem _ self_mem_Ici
      intro y hy
      change b ≤ y at hy
      rw [(he y).deriv, Real.sign_of_pos (hb.trans_le hy), abs_of_pos (hb.trans_le hy)]
      split
      · apply (div_eq_iff hm.ne').mpr
        unfold b at *
        linarith
      · ring
    have hlt : -b < b := by linarith
    have l := left_mem_Icc.mpr hlt.le
    have r := right_mem_Icc.mpr hlt.le
    refine ⟨hn, hi _ l, hi _ r, hs, ?_, ?_⟩
    · intro h
      have h1 := (uniqueDiffWithinAt_Iic (-b)).eq_deriv _ h.hasDerivAt.hasDerivWithinAt hn
      have h2 := (uniqueDiffOn_Icc hlt _ l).eq_deriv _ h.hasDerivAt.hasDerivWithinAt (hi _ l)
      exact (one_div_pos.mpr hm).ne (h1.symm.trans h2)
    · intro h
      have h1 := (uniqueDiffWithinAt_Ici b).eq_deriv _ h.hasDerivAt.hasDerivWithinAt hs
      have h2 := (uniqueDiffOn_Icc hlt _ r).eq_deriv _ h.hasDerivAt.hasDerivWithinAt (hi _ r)
      exact (one_div_pos.mpr hm).ne (h1.symm.trans h2)

end FourVolumeAnalysis.AN17
