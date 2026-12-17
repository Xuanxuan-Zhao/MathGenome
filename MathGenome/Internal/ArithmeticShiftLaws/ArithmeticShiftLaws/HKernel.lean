import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.HKernel
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

open MeasureTheory Set Filter Complex
open scoped Topology

namespace ArithmeticShiftLaws

private theorem integrable_sinc_sq : Integrable (fun x : ℝ => Real.sinc x ^ 2) := by
  refine (integrable_inv_one_add_sq.const_mul 2).mono' (by fun_prop) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  apply (le_div_iff₀ (by positivity : 0 < 1 + x ^ 2)).2
  have h₁ : Real.sinc x ^ 2 ≤ 1 := by
    exact (sq_le_one_iff_abs_le_one _).2 (Real.abs_sinc_le_one x)
  have h₂ : Real.sinc x ^ 2 * x ^ 2 ≤ 1 := by
    by_cases hx : x = 0
    · simp [hx]
    · rw [Real.sinc_of_ne_zero hx, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hx)]
      exact (sq_le_one_iff_abs_le_one _).2 (abs_le.mpr ⟨Real.neg_one_le_sin x, Real.sin_le_one x⟩)
  rw [mul_add, mul_one]
  linarith

private theorem sinc_sq_mass_pos : 0 < ∫ x : ℝ, Real.sinc x ^ 2 :=
  integral_pos_of_integrable_nonneg_nonzero (x := 0) (by fun_prop) integrable_sinc_sq
    (fun _ => sq_nonneg _) (by simp)

private noncomputable def triangle (u : ℝ) : ℝ := max 0 (2 - |u|)

private theorem continuous_triangle : Continuous triangle := by
  unfold triangle
  fun_prop

private theorem triangle_eq_zero {u : ℝ} (hu : u ∉ Ioo (-2 : ℝ) 2) : triangle u = 0 := by
  rw [triangle, max_eq_left]
  apply sub_nonpos.mpr
  by_contra! h
  exact hu ⟨by linarith [neg_abs_le u], lt_of_le_of_lt (le_abs_self u) h⟩

private theorem integral_linear_exp (d m b : ℂ) (hb : b ≠ 0) (l r : ℝ) :
    (∫ u in l..r, (d + m * (u : ℂ)) * exp (b * u)) =
      ((d + m * (r : ℂ)) / b - m / b ^ 2) * exp (b * r) -
      ((d + m * (l : ℂ)) / b - m / b ^ 2) * exp (b * l) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro u _
    have hu : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
    have hlin := ((hu.const_mul m).const_add d).div_const b |>.sub_const (m / b ^ 2)
    have hexp := (hu.const_mul b).cexp
    convert hlin.mul hexp using 1
    field_simp [hb]
    ring
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

private theorem integral_linear (d m : ℂ) (l r : ℝ) :
    (∫ u in l..r, d + m * (u : ℂ)) =
      (d * r + m * (r : ℂ)^2 / 2) - (d * l + m * (l : ℂ)^2 / 2) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro u _
    have hu : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
    convert (hu.const_mul d).add (((hu.pow 2).const_mul m).div_const 2) using 1
    ring
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

private theorem integral_triangle_exp (v : ℝ) :
    (∫ u : ℝ, (triangle u : ℂ) * exp (I * v * u)) = 4 * (Real.sinc v : ℂ) ^ 2 := by
  let b : ℂ := I * v
  let f : ℝ → ℂ := fun u => (triangle u : ℂ) * exp (b * u)
  change (∫ u, f u) = _
  have hf : Continuous f := by
    unfold f
    exact (continuous_ofReal.comp continuous_triangle).mul (by fun_prop)
  have hs : Function.support f ⊆ Ioc (-2 : ℝ) 2 := by
    intro u hu
    have hm : u ∈ Ioo (-2 : ℝ) 2 := by
      by_contra hn
      exact hu (by simp [f, triangle_eq_zero hn])
    exact Ioo_subset_Ioc_self hm
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hs,
    ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-2) 0)
      (hf.intervalIntegrable 0 2)]
  have hleft : (∫ u in (-2 : ℝ)..0, f u) =
      ∫ u in (-2 : ℝ)..0, (2 + 1 * (u : ℂ)) * exp (b * u) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (by norm_num : (-2 : ℝ) ≤ 0)] at hu
    dsimp only [f]
    rw [show triangle u = 2 + u by
      rw [triangle, abs_of_nonpos hu.2, sub_neg_eq_add, max_eq_right]
      linarith [hu.1]]
    simp
  have hright : (∫ u in (0 : ℝ)..2, f u) =
      ∫ u in (0 : ℝ)..2, (2 + (-1) * (u : ℂ)) * exp (b * u) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hu
    dsimp only [f]
    rw [show triangle u = 2 - u by rw [triangle, abs_of_nonneg hu.1, max_eq_right]; linarith [hu.2]]
    simp [sub_eq_add_neg]
  rw [hleft, hright]
  by_cases hv : v = 0
  · simp only [b, hv, ofReal_zero, mul_zero, zero_mul, exp_zero, mul_one, Real.sinc_zero,
      ofReal_one, one_pow]
    rw [integral_linear, integral_linear]
    norm_num
  · have hz : (v : ℂ) ≠ 0 := ofReal_ne_zero.mpr hv
    have hb : b ≠ 0 := mul_ne_zero I_ne_zero hz
    rw [integral_linear_exp _ _ _ hb, integral_linear_exp _ _ _ hb]
    push_cast
    have hsum :
        ((2 + 1 * (0 : ℂ)) / b - 1 / b ^ 2) * exp (b * 0) -
            ((2 + 1 * (-2 : ℂ)) / b - 1 / b ^ 2) * exp (b * (-2)) +
          (((2 + (-1) * (2 : ℂ)) / b - (-1) / b ^ 2) * exp (b * 2) -
            ((2 + (-1) * (0 : ℂ)) / b - (-1) / b ^ 2) * exp (b * 0)) =
        ((exp b - exp (-b)) ^ 2) / b ^ 2 := by
      rw [show b * 2 = b + b by ring, show b * (-2) = -b + -b by ring, exp_add, exp_add]
      simp only [mul_zero, exp_zero, mul_one]
      have he : exp b * exp (-b) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
      field_simp [hb]
      linear_combination 2 * he
    rw [hsum, Real.sinc_of_ne_zero hv, ofReal_div, ofReal_sin, Complex.sin]
    rw [show -(v : ℂ) * I = -b by dsimp [b]; ring,
      show (v : ℂ) * I = b by dsimp [b]; ring, show b ^ 2 = -(v : ℂ)^2 by
        dsimp [b]
        rw [mul_pow, I_sq, neg_one_mul]]
    simp only [div_pow, mul_pow, I_sq]
    field_simp [hz]
    ring

private theorem kernel_fourier_representation (a c : ℝ) (ha : 0 < a) :
    ∃ k : ℝ → ℂ, Continuous k ∧ HasCompactSupport k ∧
      ∀ v : ℝ, (sincSquaredKernel a c v : ℂ) =
        ∫ u : ℝ, k u * exp (I * (u : ℂ) * v) := by
  let M : ℝ := ∫ x : ℝ, Real.sinc x ^ 2
  let k : ℝ → ℂ := fun u =>
    ((4 * (M : ℂ))⁻¹ * (triangle (u / a) : ℂ)) * exp (-(I * (u : ℂ) * c))
  refine ⟨k, ?_, ?_, ?_⟩
  · have htriangle : Continuous (fun u : ℝ => (triangle (u / a) : ℂ)) :=
      continuous_ofReal.comp (continuous_triangle.comp (continuous_id.div_const a))
    exact (continuous_const.mul htriangle).mul (by fun_prop)
  · apply HasCompactSupport.intro (K := Icc (-(2 * a)) (2 * a)) isCompact_Icc
    intro u hu
    have hn : u / a ∉ Ioo (-2 : ℝ) 2 := by
      intro h
      exact hu ⟨by linarith [(lt_div_iff₀ ha).mp h.1], ((div_lt_iff₀ ha).mp h.2).le⟩
    simp [k, triangle_eq_zero hn]
  · intro v
    let f : ℝ → ℂ := fun u => (triangle (u / a) : ℂ) * exp (I * (u : ℂ) * (v - c))
    have h₁ : (∫ u : ℝ, k u * exp (I * (u : ℂ) * v)) =
        (4 * (M : ℂ))⁻¹ * ∫ u, f u := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with u
      dsimp [k, f]
      rw [mul_assoc, mul_assoc, ← exp_add]
      congr 3
      ring
    have h₂ : (∫ x : ℝ, f (a * x)) = 4 * (Real.sinc (a * (v - c)) : ℂ)^2 := by
      rw [← integral_triangle_exp]
      apply integral_congr_ae
      filter_upwards with x
      dsimp [f]
      rw [mul_comm a x, mul_div_cancel_right₀ _ ha.ne']
      push_cast
      congr 2
      ring
    have hf : (∫ u, f u) = (a : ℂ) * (4 * (Real.sinc (a * (v - c)) : ℂ)^2) := by
      rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr ha), Complex.real_smul,
        ofReal_inv] at h₂
      calc
        (∫ u, f u) = (a : ℂ) * ((a : ℂ)⁻¹ * ∫ u, f u) := by
          rw [← mul_assoc, mul_inv_cancel₀ (ofReal_ne_zero.mpr ha.ne'), one_mul]
        _ = _ := by rw [h₂]
    rw [h₁, hf]
    change ((a / M * Real.sinc (a * (v - c)) ^ 2 : ℝ) : ℂ) = _
    push_cast
    have hM : (M : ℂ) ≠ 0 := ofReal_ne_zero.mpr sinc_sq_mass_pos.ne'
    field_simp [hM]

theorem isSmoothingKernel_sincSquaredKernel (a c : ℝ) (ha : 0 < a) :
    IsSmoothingKernel (sincSquaredKernel a c) := by
  refine ⟨?_, ?_, ?_, ?_, kernel_fourier_representation a c ha⟩
  · unfold sincSquaredKernel
    fun_prop
  · unfold sincSquaredKernel
    exact ((integrable_comp_mul_left_iff (fun x : ℝ => Real.sinc x ^ 2) ha.ne').2
      integrable_sinc_sq |>.comp_sub_right c).const_mul _
  · intro v
    exact mul_nonneg (div_nonneg ha.le sinc_sq_mass_pos.le) (sq_nonneg _)
  · unfold sincSquaredKernel
    rw [integral_const_mul,
      integral_sub_right_eq_self (fun x : ℝ => Real.sinc (a * x) ^ 2) c,
      Measure.integral_comp_mul_left (fun x : ℝ => Real.sinc x ^ 2) a,
      abs_of_pos (inv_pos.mpr ha), smul_eq_mul]
    field_simp [ha.ne', sinc_sq_mass_pos.ne']

private theorem sinc_sq_tail (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧
      (∫ x in (Icc (-R) R)ᶜ, Real.sinc x ^ 2) < ε * (∫ x : ℝ, Real.sinc x ^ 2) := by
  let S (R : ℝ) := (Icc (-R) R)ᶜ
  have hs : (⋂ R, S R) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro x hx
    have h := mem_iInter.mp hx |x|
    exact h ⟨neg_abs_le x, le_abs_self x⟩
  have hlim : Tendsto (fun R => ∫ x in S R, Real.sinc x ^ 2) atTop (𝓝 0) := by
    have hA : Antitone S := by
      intro R T hRT
      exact compl_subset_compl.mpr (Icc_subset_Icc (neg_le_neg hRT) hRT)
    simpa only [hs, setIntegral_empty] using
      (tendsto_setIntegral_of_antitone (s := S) (fun _ => measurableSet_Icc.compl) hA
        ⟨0, integrable_sinc_sq.integrableOn⟩)
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    (hlim.eventually_lt_const (mul_pos hε sinc_sq_mass_pos))
  exact ⟨max 1 R, lt_of_lt_of_le zero_lt_one (le_max_left _ _), hR _ (le_max_right _ _)⟩

private theorem kernel_tail_eq {a d : ℝ} (c : ℝ) (ha : 0 < a) (hd : 0 < d) :
    (∫ v in (Icc (c - d) (c + d))ᶜ, sincSquaredKernel a c v) =
      (∫ x in (Icc (-(a * d)) (a * d))ᶜ, Real.sinc x ^ 2) /
        (∫ x : ℝ, Real.sinc x ^ 2) := by
  let M : ℝ := ∫ x : ℝ, Real.sinc x ^ 2
  obtain ⟨_, hInt, _, hMass, _⟩ := isSmoothingKernel_sincSquaredKernel a c ha
  have hab : c - d ≤ c + d := by linarith
  have had : -(a * d) ≤ a * d := by linarith [mul_pos ha hd]
  rw [setIntegral_compl measurableSet_Icc hInt, hMass,
    setIntegral_compl measurableSet_Icc integrable_sinc_sq,
    integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le had]
  change 1 - (∫ v in c - d..c + d, (a / M) * Real.sinc (a * (v - c)) ^ 2) =
    (M - ∫ x in -(a * d)..a * d, Real.sinc x ^ 2) / M
  simp_rw [intervalIntegral.integral_const_mul, mul_sub]
  rw [intervalIntegral.integral_comp_mul_sub (fun x : ℝ => Real.sinc x ^ 2) ha.ne',
    show a * (c - d) - a * c = -(a * d) by ring,
    show a * (c + d) - a * c = a * d by ring, smul_eq_mul]
  have hM : M ≠ 0 := sinc_sq_mass_pos.ne'
  field_simp [ha.ne', hM]

theorem exists_oneSided_sincSquaredKernel : HKernelSpecs.localizedSincSquaredKernelSpec := by
  intro η ε hη hε
  obtain ⟨R, hR, htail⟩ := sinc_sq_tail ε hε
  let d := η / 2
  have hd : 0 < d := by dsimp [d]; positivity
  let a := R / d
  have ha : 0 < a := div_pos hR hd
  have hscale : a * d = R := div_mul_cancel₀ _ hd.ne'
  have hloc (c : ℝ) :
      (∫ v in (Icc (c - d) (c + d))ᶜ, sincSquaredKernel a c v) < ε := by
    rw [kernel_tail_eq c ha hd, hscale, div_lt_iff₀ sinc_sq_mass_pos]
    exact htail
  constructor
  · refine ⟨a, ha, isSmoothingKernel_sincSquaredKernel a d ha, ?_⟩
    simpa only [sub_self, show d + d = η by dsimp [d]; ring] using hloc d
  · refine ⟨a, ha, isSmoothingKernel_sincSquaredKernel a (-η / 2) ha, ?_⟩
    have h := hloc (-d)
    rw [show -d - d = -η by dsimp [d]; ring, neg_add_cancel] at h
    rwa [show -η / 2 = -d by dsimp [d]; ring]

end ArithmeticShiftLaws
