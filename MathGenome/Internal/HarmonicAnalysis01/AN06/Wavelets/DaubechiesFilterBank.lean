import MathGenome.Internal.HarmonicAnalysis01.AN06.Wavelets.DaubechiesSpaces
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Wavelets.DaubechiesFilterBank
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.Module

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate ComplexInnerProductSpace

namespace AN06.Wavelets.Daubechies

open _root_.Specs.AN06.Wavelets.Daubechies

abbrev highPassCoefficient := _root_.Specs.AN06.Wavelets.Daubechies.highPassCoefficient
abbrev wavelet := _root_.Specs.AN06.Wavelets.Daubechies.wavelet
abbrev waveletL2 := _root_.Specs.AN06.Wavelets.Daubechies.waveletL2
abbrev filterRow := _root_.Specs.AN06.Wavelets.Daubechies.filterRow

open private phase_add phase_zero phase_norm transform_eq_integral transform_shift integrable_integrand
  from MathGenome.Internal.HarmonicAnalysis01.AN06.Wavelets.DaubechiesScaling
open private phase_conj filter_periodic from MathGenome.Internal.HarmonicAnalysis01.AN06.Wavelets.DaubechiesOrthonormal
open private compactSupport_of_subset_Icc integrable_complex_of_support transform_dilate_two
  coe_scalingL2 coe_scalingTranslate member_scalingSpace scalingSpace_isClosed dyadic_norm_factor
  from MathGenome.Internal.HarmonicAnalysis01.AN06.Wavelets.DaubechiesSpaces

private theorem phase_half : phase (1 / 2) = -1 := by
  unfold phase
  rw [show (-2 : ℂ) * (Real.pi : ℂ) * Complex.I * (((1 / 2 : ℝ)) : ℂ) =
    -((Real.pi : ℂ) * Complex.I) by norm_num; ring,
    Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]

private theorem phase_three_half : phase (3 * (1 / 2)) = -1 := by
  rw [show (3 * (1 / 2) : ℝ) = (1 / 2) + ((1 / 2) + (1 / 2)) by norm_num,
    phase_add, phase_add, phase_half]
  ring

private theorem phase_two_half : phase (2 * (1 / 2)) = 1 := by
  rw [two_mul, phase_add, phase_half]
  ring

private theorem phase_reflect (n : ℕ) (t : ℝ) :
    phase (3 * t) * star (phase ((n : ℝ) * t)) = phase ((3 - (n : ℝ)) * t) := by
  change phase (3 * t) * conj (phase ((n : ℝ) * t)) = _
  rw [phase_conj, ← phase_add]
  congr 1
  ring

theorem high_pass_polynomial : highPassPolynomialType := by
  intro t
  have hp₁ : phase (t + 1 / 2) = -phase t := by rw [phase_add, phase_half, mul_neg_one]
  have hp₂ : phase (2 * (t + 1 / 2)) = phase (2 * t) := by
    rw [mul_add, phase_add, phase_two_half, mul_one]
  have hp₃ : phase (3 * (t + 1 / 2)) = -phase (3 * t) := by
    rw [mul_add, phase_add, phase_three_half, mul_neg_one]
  have h₁ := phase_reflect 1 t
  have h₂ := phase_reflect 2 t
  have h₃ := phase_reflect 3 t
  norm_num [phase_zero] at h₁ h₂ h₃
  change _root_.Specs.AN06.Wavelets.Daubechies.m₁ t = _
  unfold _root_.Specs.AN06.Wavelets.Daubechies.m₁ _root_.Specs.AN06.Wavelets.Daubechies.m₀
  rw [hp₁, hp₂, hp₃]
  simp only [star_div₀, star_add, star_sub, star_mul, star_neg, star_ofNat, Complex.star_def,
    Complex.conj_ofReal]
  norm_num [Fin.sum_univ_succ,
    _root_.Specs.AN06.Wavelets.Daubechies.highPassCoefficient,
    _root_.Specs.AN06.Wavelets.Daubechies.lowPassCoefficient, phase_zero]
  linear_combination -(3 + (Real.sqrt 3 : ℂ)) / 8 * h₁ +
    (3 - (Real.sqrt 3 : ℂ)) / 8 * h₂ - (1 - (Real.sqrt 3 : ℂ)) / 8 * h₃

private theorem affine_support {φ : ℝ → ℝ} (hs : Function.support φ ⊆ Icc 0 3) (k : Fin 4) :
    Function.support (fun x => φ (2 * x - (k : ℕ))) ⊆ Icc (0 : ℝ) 3 := by
  intro x hx
  have hm := hs hx
  have hk : (k : ℕ) ≤ 3 := by omega
  have hk' : ((k : ℕ) : ℝ) ≤ 3 := by exact_mod_cast hk
  exact ⟨by linarith [hm.1, Nat.cast_nonneg (α := ℝ) k.val], by linarith [hm.2]⟩

theorem wavelet_properties : waveletPropertiesType := by
  intro φ h
  refine ⟨wavelet_continuous h.1, wavelet_support h.2.1, fun t => ?_⟩
  have hc := h.1
  have hi (k : Fin 4) : Integrable (fun x => (φ (2 * x - (k : ℕ)) : ℂ)) :=
    integrable_complex_of_support (by fun_prop) (affine_support h.2.1 k)
  calc
    transform (wavelet φ) (2 * t) =
        2 * ∑ k : Fin 4, (highPassCoefficient k : ℂ) *
          transform (fun x => φ (2 * x - (k : ℕ))) (2 * t) := by
      simp only [transform_eq_integral, wavelet,
        _root_.Specs.AN06.Wavelets.Daubechies.wavelet, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.ofReal_sum]
      simp_rw [mul_left_comm _ (2 : ℂ), Finset.mul_sum, mul_left_comm (phase _)]
      rw [integral_finsetSum]
      · simp_rw [integral_const_mul]
      · exact fun k _ => ((integrable_integrand (hi k) (2 * t)).const_mul _).const_mul _
    _ = m₁ t * transform φ t := by
      have he (k : Fin 4) :
          transform (fun x => φ (2 * x - (k : ℕ))) (2 * t) =
            (1 / 2 : ℂ) * (phase ((k : ℕ) * t) * transform φ t) :=
        (transform_dilate_two (fun x => φ (x - (k : ℕ))) t).trans
          (congrArg ((1 / 2 : ℂ) * ·) (transform_shift φ (k : ℕ) t))
      simp_rw [he]
      change _ = _root_.Specs.AN06.Wavelets.Daubechies.m₁ t * transform φ t
      rw [high_pass_polynomial t, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring

private theorem filter_rows_apply (t : ℝ) :
    filterRow t 0 = WithLp.toLp 2 ![m₀ t, m₀ (t + 1 / 2)] ∧
    filterRow t 1 = WithLp.toLp 2 ![phase (3 * t) * conj (m₀ (t + 1 / 2)),
      -phase (3 * t) * conj (m₀ t)] := by
  constructor
  · rfl
  · change WithLp.toLp 2 ![m₁ t, m₁ (t + 1 / 2)] = _
    congr 1
    have hp : phase (3 * (t + 1 / 2)) = -phase (3 * t) := by
      rw [mul_add, phase_add, phase_three_half, mul_neg_one]
    have hm : m₀ (t + 1 / 2 + 1 / 2) = m₀ t := by
      rw [show t + 1 / 2 + 1 / 2 = t + 1 by ring]
      exact filter_periodic t
    simp only [_root_.Specs.AN06.Wavelets.Daubechies.m₁, hp, hm, Complex.star_def]

theorem filter_rows_basis : filterRowsBasisType := by
  intro t
  have h := filter_rows_apply t
  let a := m₀ t
  let b := m₀ (t + 1 / 2)
  let z := phase (3 * t)
  have hab : conj a * a + conj b * b = 1 := by
    rw [mul_comm (conj a), mul_comm (conj b), Complex.mul_conj, Complex.mul_conj]
    have hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := filter_complement t
    rw [← Complex.ofReal_add, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      hab, Complex.ofReal_one]
  have hz : conj z * z = 1 := by
    rw [RCLike.conj_mul]
    simp [z, phase_norm]
  have ho : Orthonormal ℂ (filterRow t) := by
    have h₀ : filterRow t 0 = WithLp.toLp 2 ![a, b] := h.1
    have h₁ : filterRow t 1 = WithLp.toLp 2 ![z * conj b, -z * conj a] := h.2
    rw [orthonormal_iff_ite]
    intro i j
    have cases₂ (i : Fin 2) : i = 0 ∨ i = 1 := by omega
    rcases cases₂ i with rfl | rfl <;> rcases cases₂ j with rfl | rfl <;>
      simp only [h₀, h₁, PiLp.inner_apply, Fin.sum_univ_two, 
        Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply',
        Fin.isValue, Fin.zero_ne_one, Ne.symm Fin.zero_ne_one, ↓reduceIte]
    · exact hab
    · change conj a * (z * conj b) + conj b * (-z * conj a) = 0
      ring
    · change conj (z * conj b) * a + conj (-z * conj a) * b = 0
      simp only [map_mul, map_neg, Complex.conj_conj]
      ring
    · change conj (z * conj b) * (z * conj b) +
        conj (-z * conj a) * (-z * conj a) = 1
      simp only [map_mul, map_neg, Complex.conj_conj]
      linear_combination (conj z * z) * hab + hz
  have hspan : ⊤ ≤ Submodule.span ℂ (range (filterRow t)) :=
    (ho.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge
  exact ⟨OrthonormalBasis.mk ho hspan, fun i => congrFun (OrthonormalBasis.coe_mk ho hspan) i⟩

private theorem integral_dilate_shift (f : ℝ → ℝ) (k : ℝ) :
    (∫ x, f (2 * x - k)) = (1 / 2 : ℝ) * ∫ y, f y := by
  have ha : (∫ y, f (y - k)) = ∫ y, f y := by
    simpa [sub_eq_add_neg] using integral_add_right_eq_self f (-k)
  simpa [abs_of_nonneg, smul_eq_mul, ha] using
    Measure.integral_comp_mul_left (fun y => f (y - k)) 2

private theorem integral_first_moment_dilate_shift {f : ℝ → ℝ}
    (hf : Integrable f) (hm : Integrable (fun x => x * f x)) (k : ℝ) :
    (∫ x, x * f (2 * x - k)) =
      (1 / 4 : ℝ) * ((∫ y, y * f y) + k * ∫ y, f y) := by
  calc
    _ = ∫ x, ((2 * x - k + k) / 2) * f (2 * x - k) := by
      congr 1 with x
      ring
    _ = (1 / 2 : ℝ) * ∫ y, ((y + k) / 2) * f y :=
      integral_dilate_shift (fun y => ((y + k) / 2) * f y) k
    _ = _ := by
      simp_rw [div_eq_mul_inv, mul_comm _ ((2 : ℝ)⁻¹), mul_assoc, add_mul,
        integral_const_mul]
      rw [integral_add hm (hf.const_mul k), integral_const_mul]
      ring

theorem wavelet_moments : waveletMomentsType := by
  intro φ h
  have hc := h.1
  have hs := h.2.1
  have hw := wavelet_continuous hc
  have hws := wavelet_support hs
  have hmoment {f : ℝ → ℝ} (hf : Continuous f) (hfs : Function.support f ⊆ Icc 0 3) :
      Integrable (fun x => x * f x) := by
    apply (continuous_id.mul hf).integrable_of_hasCompactSupport
    exact compactSupport_of_subset_Icc fun x hx => hfs (fun he => hx (by simp [he]))
  have h₀ (k : Fin 4) : Integrable (fun x => φ (2 * x - (k : ℕ))) :=
    (by fun_prop : Continuous (fun x => φ (2 * x - (k : ℕ)))).integrable_of_hasCompactSupport
      (compactSupport_of_subset_Icc (affine_support hs k))
  have h₁ (k : Fin 4) : Integrable (fun x => x * φ (2 * x - (k : ℕ))) :=
    hmoment (by fun_prop) (affine_support hs k)
  refine ⟨hw.integrable_of_hasCompactSupport (compactSupport_of_subset_Icc hws),
    hmoment hw hws, ?_, ?_⟩
  · change (∫ x, 2 * ∑ k : Fin 4, highPassCoefficient k * φ (2 * x - (k : ℕ))) = 0
    rw [integral_const_mul, integral_finsetSum _ (fun k _ => (h₀ k).const_mul _)]
    simp_rw [integral_const_mul, integral_dilate_shift, h.2.2.2.2.1]
    norm_num [Fin.sum_univ_succ, _root_.Specs.AN06.Wavelets.Daubechies.highPassCoefficient,
      _root_.Specs.AN06.Wavelets.Daubechies.lowPassCoefficient]
    ring
  · have he (x : ℝ) : x * wavelet φ x =
        2 * ∑ k : Fin 4, highPassCoefficient k * (x * φ (2 * x - (k : ℕ))) := by
      change x * (2 * ∑ k : Fin 4, highPassCoefficient k * φ (2 * x - (k : ℕ))) = _
      rw [mul_left_comm, Finset.mul_sum]
      exact congrArg (2 * ·) (Finset.sum_congr rfl fun k _ => by ring)
    simp_rw [he]
    rw [integral_const_mul, integral_finsetSum _ (fun k _ => (h₁ k).const_mul _)]
    simp_rw [integral_const_mul, integral_first_moment_dilate_shift h.2.2.1 (hmoment hc hs),
      h.2.2.2.2.1]
    norm_num [Fin.sum_univ_succ, _root_.Specs.AN06.Wavelets.Daubechies.highPassCoefficient,
      _root_.Specs.AN06.Wavelets.Daubechies.lowPassCoefficient]
    ring

private def rotatePairs {ι E : Type*} [AddCommGroup E] [Module ℂ E]
    (a b : ℝ) (p q : ι → E) : Sum ι ι → E :=
  Sum.elim (fun k => (a : ℂ) • p k + (b : ℂ) • q k)
    (fun k => (b : ℂ) • p k - (a : ℂ) • q k)

/-- Apply the same orthogonal change of coordinates to disjoint pairs of basis vectors. -/
private theorem rotatePairs_basis {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (v : HilbertBasis (Sum ι ι) ℂ E) (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    ∃ w : HilbertBasis (Sum ι ι) ℂ E, ∀ i,
      w i = rotatePairs a b (fun k => v (Sum.inl k)) (fun k => v (Sum.inr k)) i := by
  classical
  let u := rotatePairs a b (fun k => v (Sum.inl k)) (fun k => v (Sum.inr k))
  have habC : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast hab
  have ho : Orthonormal ℂ u := by
    have hv := orthonormal_iff_ite.mp v.orthonormal
    rw [orthonormal_iff_ite]
    intro i j
    cases i <;> cases j <;>
      simp only [u, rotatePairs, Sum.elim_inl, Sum.elim_inr, inner_add_left, inner_add_right,
        inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
        hv, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl, ↓reduceIte]
    all_goals
      split_ifs <;> simp only [mul_one, mul_zero, add_zero, zero_add, sub_zero, zero_sub]
    all_goals first | linear_combination habC | ring
  let S := Submodule.span ℂ (range u)
  have hu (i : Sum ι ι) : u i ∈ S := Submodule.subset_span (mem_range_self i)
  have hp (k : ι) : v (Sum.inl k) = (a : ℂ) • u (Sum.inl k) + (b : ℂ) • u (Sum.inr k) := by
    simp only [u, rotatePairs, Sum.elim_inl, Sum.elim_inr]
    match_scalars <;> first | linear_combination -habC | ring
  have hq (k : ι) : v (Sum.inr k) = (b : ℂ) • u (Sum.inl k) - (a : ℂ) • u (Sum.inr k) := by
    simp only [u, rotatePairs, Sum.elim_inl, Sum.elim_inr]
    match_scalars <;> first | linear_combination -habC | ring
  have hv : Submodule.span ℂ (range v) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    cases k with
    | inl k =>
      rw [hp]
      exact S.add_mem (S.smul_mem _ (hu _)) (S.smul_mem _ (hu _))
    | inr k =>
      rw [hq]
      exact S.sub_mem (S.smul_mem _ (hu _)) (S.smul_mem _ (hu _))
  have hspan : ⊤ ≤ S.topologicalClosure := v.dense_span.ge.trans (Submodule.topologicalClosure_mono hv)
  exact ⟨HilbertBasis.mk ho hspan, fun i => congrFun (HilbertBasis.coe_mk ho hspan) i⟩

private theorem reindex_hilbertBasis {ι κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (v : HilbertBasis κ ℂ E) (f : ι → κ) (hf : Function.Bijective f) :
    ∃ w : HilbertBasis ι ℂ E, ∀ i, w i = v (f i) := by
  let u := v ∘ f
  have ho : Orthonormal ℂ u := v.orthonormal.comp f hf.1
  have hr : range u = range v := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨f i, rfl⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨j, rfl⟩ := hf.2 i
      exact ⟨j, rfl⟩
  have hs : ⊤ ≤ (Submodule.span ℂ (range u)).topologicalClosure := by
    rw [hr, v.dense_span]
  exact ⟨HilbertBasis.mk ho hs, fun i => congrFun (HilbertBasis.coe_mk ho hs) i⟩

private def dilationFactor : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 2)

private theorem dilationFactor_sq : dilationFactor ^ 2 = 2 := by
  simpa [dilationFactor] using dyadic_norm_factor 1

private theorem translate_eq_filter {φ f : ℝ → ℝ} (h : IsScalingFunction φ)
    (u : L2) (hu : (u : ℝ → ℂ) =ᵐ[volume] fun x => (f x : ℂ)) (A : Fin 4 → ℝ)
    (hf : ∀ x, f x = 2 * ∑ l : Fin 4, A l * φ (2 * x - (l : ℕ))) (k : ℤ) :
    dyadicTranslate 0 k u =
      ∑ l : Fin 4, ((dilationFactor * A l : ℝ) : ℂ) •
        dyadicTranslate 1 (2 * k + (l : ℕ)) (scalingL2 φ h) := by
  apply Lp.ext
  refine (dyadicTranslate_ae 0 k u _ hu).trans ?_
  symm
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have hterm (l : Fin 4) :
      (⇑(((dilationFactor * A l : ℝ) : ℂ) •
        dyadicTranslate 1 (2 * k + (l : ℕ)) (scalingL2 φ h)) : ℝ → ℂ) =ᵐ[volume]
        fun x => (2 * A l * φ (2 * (x - k) - (l : ℕ)) : ℝ) := by
    filter_upwards [Lp.coeFn_smul ((dilationFactor * A l : ℝ) : ℂ)
      (dyadicTranslate 1 (2 * k + (l : ℕ)) (scalingL2 φ h)),
      coe_scalingTranslate h 1 (2 * k + (l : ℕ))] with x hx hy
    rw [hx]
    simp only [Pi.smul_apply, smul_eq_mul, hy, Int.cast_one, zpow_one, Int.cast_add,
      Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Complex.real_smul]
    change ((dilationFactor * A l : ℝ) : ℂ) * ((dilationFactor : ℂ) * _) = _
    rw [show 2 * x - (2 * (k : ℝ) + (l : ℕ)) = 2 * (x - k) - (l : ℕ) by ring]
    push_cast
    have hd : ((dilationFactor : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast dilationFactor_sq
    linear_combination (A l : ℂ) * (φ (2 * (x - k) - (l : ℕ)) : ℂ) * hd
  filter_upwards [eventually_all.mpr hterm] with x hx
  simp only [Finset.sum_apply, hx, Int.cast_zero, zero_div, Real.rpow_zero, one_smul,
    zpow_zero, one_mul, hf (x - k)]
  rw [← Complex.ofReal_sum]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

private theorem evenOdd_bijective :
    Function.Bijective (Sum.elim (fun k : ℤ => 2 * k) (fun k : ℤ => 2 * k + 1)) := by
  constructor
  · intro i j hij
    cases i <;> cases j <;> simp only [Sum.elim_inl, Sum.elim_inr] at hij
    all_goals (congr 1; omega)
  · intro k
    by_cases hk : k % 2 = 0
    · exact ⟨Sum.inl (k / 2), by simp only [Sum.elim_inl]; omega⟩
    · exact ⟨Sum.inr (k / 2), by simp only [Sum.elim_inr]; omega⟩

private theorem shiftSecond_bijective :
    Function.Bijective (Sum.elim Sum.inl (fun k : ℤ => Sum.inr (k + 1)) : Sum ℤ ℤ → Sum ℤ ℤ) := by
  constructor
  · intro i j h
    cases i <;> cases j <;> simp_all
  · intro i
    cases i with
    | inl k => exact ⟨Sum.inl k, rfl⟩
    | inr k => exact ⟨Sum.inr (k - 1), by simp⟩

private def firstRotationA : ℝ := 1 / 2
private def firstRotationB : ℝ := Real.sqrt 3 / 2
private def secondRotationA : ℝ := 2 * dilationFactor * lowPassCoefficient 0
private def secondRotationB : ℝ := -2 * dilationFactor * lowPassCoefficient 3

private theorem sqrt_three_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private theorem firstRotation_sq : firstRotationA ^ 2 + firstRotationB ^ 2 = 1 := by
  unfold firstRotationA firstRotationB
  linear_combination sqrt_three_sq / 4

private theorem secondRotation_sq : secondRotationA ^ 2 + secondRotationB ^ 2 = 1 := by
  calc
    _ = dilationFactor ^ 2 * (1 + Real.sqrt 3 ^ 2) / 8 := by
      norm_num [secondRotationA, secondRotationB,
        _root_.Specs.AN06.Wavelets.Daubechies.lowPassCoefficient]
      linear_combination dilationFactor ^ 2 / 8 * sqrt_three_sq
    _ = _ := by rw [dilationFactor_sq, sqrt_three_sq]; norm_num

private theorem rotation_filter {E : Type*} [AddCommGroup E] [Module ℂ E] (v : Fin 4 → E) :
    let p := rotatePairs firstRotationA firstRotationB (fun _ : Unit => v 0)
      (fun _ => v 1) (Sum.inl ())
    let q := rotatePairs firstRotationA firstRotationB (fun _ : Unit => v 2)
      (fun _ => v 3) (Sum.inr ())
    rotatePairs secondRotationA secondRotationB (fun _ : Unit => p) (fun _ => q) (Sum.inl ()) =
      ∑ l : Fin 4, ((dilationFactor * lowPassCoefficient l : ℝ) : ℂ) • v l ∧
    rotatePairs secondRotationA secondRotationB (fun _ : Unit => p) (fun _ => q) (Sum.inr ()) =
      ∑ l : Fin 4, ((dilationFactor * highPassCoefficient l : ℝ) : ℂ) • v l := by
  have hs : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast sqrt_three_sq
  dsimp only [rotatePairs, Sum.elim_inl, Sum.elim_inr]
  constructor <;>
    norm_num [firstRotationA, firstRotationB, secondRotationA, secondRotationB, Fin.sum_univ_succ,
      _root_.Specs.AN06.Wavelets.Daubechies.highPassCoefficient,
      _root_.Specs.AN06.Wavelets.Daubechies.lowPassCoefficient] <;>
    match_scalars <;> ring_nf <;> rw [hs] <;> ring

private theorem coe_waveletL2 {φ : ℝ → ℝ} (h : IsScalingFunction φ) :
    (waveletL2 φ h : ℝ → ℂ) =ᵐ[volume] fun x => (wavelet φ x : ℂ) :=
  MemLp.coeFn_toLp _

/-- Two orthogonal pairwise changes of basis give the joint translate basis at level one. -/
theorem combined_translate_basis : combinedTranslateBasisType := by
  intro φ h
  let W := scalingSpace φ h 1
  have : CompleteSpace W := (scalingSpace_isClosed h 1).completeSpace_coe
  obtain ⟨b, hb⟩ := scaling_basis φ h 1
  obtain ⟨v, hv⟩ := reindex_hilbertBasis b _ evenOdd_bijective
  obtain ⟨r, hr⟩ := rotatePairs_basis v firstRotationA firstRotationB firstRotation_sq
  obtain ⟨q, hq⟩ := reindex_hilbertBasis r _ shiftSecond_bijective
  obtain ⟨w, hw⟩ := rotatePairs_basis q secondRotationA secondRotationB secondRotation_sq
  have hleft (k : ℤ) :
      q (Sum.inl k) = (firstRotationA : ℂ) • b (2 * k) +
        (firstRotationB : ℂ) • b (2 * k + 1) := by
    rw [hq]
    change r (Sum.inl k) = _
    rw [hr]
    simp only [rotatePairs, Sum.elim_inl, hv, Sum.elim_inr]
  have hright (k : ℤ) :
      q (Sum.inr k) = (firstRotationB : ℂ) • b (2 * k + 2) -
        (firstRotationA : ℂ) • b (2 * k + 3) := by
    rw [hq]
    change r (Sum.inr (k + 1)) = _
    rw [hr]
    simp only [rotatePairs, Sum.elim_inr, hv, Sum.elim_inl,
      show 2 * (k + 1) = 2 * k + 2 by omega,
      show 2 * k + 2 + 1 = 2 * k + 3 by omega]
  have hfilters (k : ℤ) :
      w (Sum.inl k) =
        (∑ l : Fin 4, ((dilationFactor * lowPassCoefficient l : ℝ) : ℂ) • b (2 * k + (l : ℕ))) ∧
      w (Sum.inr k) =
        (∑ l : Fin 4, ((dilationFactor * highPassCoefficient l : ℝ) : ℂ) • b (2 * k + (l : ℕ))) := by
    rw [hw, hw]
    simp only [rotatePairs, Sum.elim_inl, Sum.elim_inr, hleft, hright]
    have hf := rotation_filter (fun l : Fin 4 => b (2 * k + (l : ℕ)))
    dsimp only [rotatePairs, Sum.elim_inl, Sum.elim_inr] at hf
    simpa only [Fin.val_zero, Nat.cast_zero, add_zero,
      show (((1 : Fin 4) : ℕ) : ℤ) = 1 by decide,
      show (((2 : Fin 4) : ℕ) : ℤ) = 2 by decide,
      show (((3 : Fin 4) : ℕ) : ℤ) = 3 by decide] using hf
  refine ⟨w, fun k => ?_, fun k => ?_⟩
  · rw [(hfilters k).1]
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul, hb]
    exact (translate_eq_filter h (scalingL2 φ h) (coe_scalingL2 h)
      lowPassCoefficient (spatial_refinement φ h) k).symm
  · rw [(hfilters k).2]
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul, hb]
    exact (translate_eq_filter h (waveletL2 φ h) (coe_waveletL2 h)
      highPassCoefficient (fun _ => rfl) k).symm

/-- The right-hand family in the joint basis spans precisely the detail space. -/
theorem wavelet_basis : waveletBasisType := by
  intro φ h
  obtain ⟨w, hlow, hhigh⟩ := combined_translate_basis φ h
  let W := scalingSpace φ h 1
  let D := detailSpace (scalingSpace φ h) 0
  have hD : IsClosed (D : Set L2) :=
    (scalingSpace_isClosed h 1).inter (Submodule.isClosed_orthogonal _)
  have : CompleteSpace D := hD.completeSpace_coe
  have hmem (k : ℤ) : (w (Sum.inr k) : L2) ∈ D := by
    refine ⟨(w (Sum.inr k)).property, ?_⟩
    let G := range fun j : ℤ => dyadicTranslate 0 j (scalingL2 φ h)
    change (w (Sum.inr k) : L2) ∈ (Submodule.span ℂ G).topologicalClosureᗮ
    rw [Submodule.orthogonal_closure, Submodule.mem_orthogonal']
    have hs : Submodule.span ℂ G ≤ (ℂ ∙ (w (Sum.inr k) : L2))ᗮ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      change dyadicTranslate 0 j (scalingL2 φ h) ∈ _
      rw [← (show (w (Sum.inl j) : L2) = dyadicTranslate 0 j (scalingL2 φ h) from hlow j)]
      exact (Submodule.mem_orthogonal_singleton_iff_inner_right (𝕜 := ℂ)).mpr
        (w.orthonormal.inner_eq_zero Sum.inr_ne_inl)
    exact fun _ hv => Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hs hv)
  let v (k : ℤ) : D := ⟨w (Sum.inr k), hmem k⟩
  have ho : Orthonormal ℂ v := by
    classical
    rw [orthonormal_iff_ite]
    intro j k
    change ⟪w (Sum.inr j), w (Sum.inr k)⟫ = _
    rw [orthonormal_iff_ite.mp w.orthonormal]
    simp
  have hs : (Submodule.span ℂ (range v))ᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    let y : W := ⟨x, x.property.1⟩
    have hz : w.repr y = 0 := by
      apply lp.ext
      funext i
      rw [HilbertBasis.repr_apply_apply]
      change ⟪w i, y⟫ = 0
      cases i with
      | inl j =>
        change ⟪(w (Sum.inl j) : L2), (x : L2)⟫ = 0
        rw [hlow]
        exact Submodule.inner_right_of_mem_orthogonal (member_scalingSpace h 0 j) x.property.2
      | inr j =>
        change ⟪v j, x⟫ = 0
        exact Submodule.inner_right_of_mem_orthogonal
          (Submodule.subset_span (mem_range_self j)) hx
    have hy : y = 0 := w.repr.injective (by simpa using hz)
    have hval : (x : L2) = 0 := congrArg (fun z : W => (z : L2)) hy
    exact (Submodule.mem_bot ℂ).mpr (Subtype.ext hval)
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot ho hs, fun k => ?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact hhigh k

end AN06.Wavelets.Daubechies
