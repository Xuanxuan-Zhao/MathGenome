import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Fejer
import Mathlib.Algebra.Ring.GeomSum

open Filter MeasureTheory Set
open scoped BigOperators Topology ComplexConjugate

noncomputable section

namespace ComplexShiftLimits

open Specs.ComplexShiftLimits.Fejer

def fejerKernel := kernelValue
def fejerProduct := @productValue
def fejerConvolution := @convolutionValue

theorem fejer_nonnegative : Specs.ComplexShiftLimits.Fejer.nonnegative := by
  intro M x
  unfold kernelValue
  positivity

private theorem continuous_kernel (M : ℕ) : Continuous (kernelValue M) := by
  unfold kernelValue
  fun_prop

private theorem circle_expansion (M : ℕ) (x : UnitAddCircle) :
    (kernelValue M x : ℂ) = (M : ℂ)⁻¹ *
      ∑ j : Fin M, ∑ k : Fin M, fourier ((j : ℕ) - (k : ℕ) : ℤ) x := by
  unfold kernelValue
  rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_pow,
    ← Complex.mul_conj', ← Fin.sum_univ_eq_sum_range]
  congr 1
  rw [map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [sub_eq_add_neg, fourier_add, fourier_neg]

theorem fejer_polynomial : polynomial := by
  intro M
  classical
  let e := (Fintype.equivFin (Fin M × Fin M)).symm
  refine ⟨_, fun j => ((e j).1 : ℕ) - ((e j).2 : ℕ), fun _ => (M : ℂ)⁻¹, ?_⟩
  intro x
  rw [circle_expansion, Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  let term : Fin M × Fin M → ℂ := fun p =>
    (M : ℂ)⁻¹ * fourier ((p.1 : ℕ) - (p.2 : ℕ) : ℤ) x
  exact (Fintype.sum_prod_type term).symm.trans (e.sum_comp term).symm

private theorem integral_fourier_difference (j k : ℤ) :
    ∫ x : UnitAddCircle, fourier (j - k) x ∂circleHaar = if j = k then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp (orthonormal_fourier (T := 1))) k j
  rw [ContinuousMap.inner_toLp] at h
  simpa only [sub_eq_add_neg, fourier_add, fourier_neg, eq_comm] using h

theorem fejer_integral_one : integralOne := by
  intro M hM
  have hc : ((∫ x, kernelValue M x ∂circleHaar : ℝ) : ℂ) = 1 := by
    rw [← integral_complex_ofReal]
    simp_rw [circle_expansion]
    rw [integral_const_mul, integral_finsetSum]
    · have h (j : Fin M) :
          (∫ x : UnitAddCircle, ∑ k : Fin M, fourier ((j : ℕ) - (k : ℕ) : ℤ) x
              ∂circleHaar) = 1 := by
          rw [integral_finsetSum]
          · simp only [integral_fourier_difference, Int.natCast_inj, Fin.val_inj]
            simp
          · intro k _
            exact (fourier _).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ (by exact_mod_cast hM.ne')
    · intro j _
      exact (continuous_finsetSum _ fun k _ => (fourier _).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  exact_mod_cast hc

private theorem bound_away_from_zero (U : Set UnitAddCircle) (hU : U ∈ 𝓝 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M x, x ∉ U → kernelValue M x ≤ (M : ℝ)⁻¹ * C := by
  obtain ⟨V, hVU, hV, h0⟩ := mem_nhds_iff.mp hU
  classical
  by_cases hne : Vᶜ.Nonempty
  · let d (x : UnitAddCircle) := ‖fourier 1 x - 1‖
    have hd : Continuous d := ((fourier (T := 1) 1).continuous.sub continuous_const).norm
    obtain ⟨x₀, hx₀, hmin⟩ := hV.isClosed_compl.isCompact.exists_isMinOn hne hd.continuousOn
    have hd0 : 0 < d x₀ := by
      apply norm_pos_iff.mpr
      intro h
      have hx : (AddCircle.toCircle x₀ : ℂ) = AddCircle.toCircle (0 : UnitAddCircle) := by
        simpa [fourier_one] using (sub_eq_zero.mp h)
      have : x₀ = 0 := AddCircle.injective_toCircle one_ne_zero (Subtype.ext hx)
      exact hx₀ (this ▸ h0)
    refine ⟨(2 / d x₀)^2, sq_nonneg _, ?_⟩
    intro M x hx
    have hdx : d x₀ ≤ d x := hmin (fun hxV => hx (hVU hxV))
    have hsum : ‖∑ j ∈ Finset.range M, fourier (j : ℤ) x‖ ≤ 2 / d x₀ := by
      rw [le_div_iff₀ hd0]
      calc
        _ ≤ ‖∑ j ∈ Finset.range M, fourier (j : ℤ) x‖ * d x :=
          mul_le_mul_of_nonneg_left hdx (norm_nonneg _)
        _ = ‖(fourier 1 x)^M - 1‖ := by
          rw [← norm_mul]
          have hpow (j : ℕ) : fourier (j : ℤ) x = (fourier 1 x)^j := by
            simp [AddCircle.toCircle_nsmul, Circle.coe_pow]
          simp_rw [hpow]
          exact congrArg norm (geom_sum_mul _ _)
        _ ≤ 2 := by
          have hz : ‖fourier 1 x‖ = 1 := Circle.norm_coe _
          simpa [norm_pow, hz, one_add_one_eq_two] using norm_sub_le ((fourier 1 x)^M) (1 : ℂ)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hsum _) (by positivity)
  · refine ⟨0, le_rfl, fun M x hx => ?_⟩
    exact (hne ⟨x, fun hv => hx (hVU hv)⟩).elim

private theorem inv_nat_tendsto : Tendsto (fun M : ℕ => (M : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

theorem fejer_concentration : concentration := by
  intro U hU
  obtain ⟨C, hC, hbound⟩ := bound_away_from_zero U hU
  apply squeeze_zero_norm (a := fun M : ℕ => (M : ℝ)⁻¹ * C)
  · intro M
    refine (norm_setIntegral_le_of_norm_le_const (C := (M : ℝ)⁻¹ * C) (measure_lt_top _ _) ?_).trans ?_
    · intro x hx
      simpa [Real.norm_eq_abs, abs_of_nonneg (fejer_nonnegative M x)] using hbound M x hx
    · have hμ : circleHaar.real Uᶜ ≤ 1 := by
        exact (measureReal_mono (μ := circleHaar) (subset_univ _)).trans_eq probReal_univ
      exact mul_le_of_le_one_right (by positivity) hμ
  · simpa using inv_nat_tendsto.mul_const C

private theorem continuous_product {ι : Type*} [Fintype ι] (M : ℕ) :
    Continuous (productValue M : UnitAddTorus ι → ℝ) := by
  unfold productValue
  exact continuous_finsetProd _ fun i _ => (continuous_kernel M).comp (continuous_apply i)

private theorem product_nonnegative {ι : Type*} [Fintype ι] (M : ℕ) (y : UnitAddTorus ι) :
    0 ≤ productValue M y :=
  Finset.prod_nonneg fun i _ => fejer_nonnegative M (y i)

private theorem integral_product {ι : Type*} [Fintype ι] {M : ℕ} (hM : 0 < M) :
    ∫ y, productValue M y ∂torusHaar ι = 1 := by
  unfold productValue
  rw [integral_fintype_prod_eq_prod]
  simp [fejer_integral_one M hM]

private theorem torus_expansion {ι : Type*} [Fintype ι] (M : ℕ) :
    ∃ (k : ℕ) (n : Fin k → ι → ℤ) (c : Fin k → ℂ),
      ∀ y : UnitAddTorus ι, (productValue M y : ℂ) =
        ∑ j, c j * UnitAddTorus.mFourier (n j) y := by
  classical
  obtain ⟨k, n, c, h⟩ := fejer_polynomial M
  let e := (Fintype.equivFin (ι → Fin k)).symm
  refine ⟨_, fun a i => n (e a i), fun a => ∏ i, c (e a i), ?_⟩
  intro y
  unfold productValue
  rw [Complex.ofReal_prod]
  simp_rw [h]
  rw [Fintype.prod_sum]
  simp_rw [Finset.prod_mul_distrib]
  exact (e.sum_comp (fun a => (∏ i, c (a i)) * UnitAddTorus.mFourier (fun i => n (a i)) y)).symm

private theorem mFourier_add_point {ι : Type*} [Fintype ι] (n : ι → ℤ) (x y : UnitAddTorus ι) :
    UnitAddTorus.mFourier n (x + y) =
      UnitAddTorus.mFourier n x * UnitAddTorus.mFourier n y := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, ← Finset.prod_mul_distrib, Pi.add_apply,
    fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]

theorem fejer_convolution_polynomial : convolutionPolynomial := by
  intro ι _ M f
  classical
  obtain ⟨k, n, c, h⟩ := torus_expansion (ι := ι) M
  let g (j : Fin k) (y : UnitAddTorus ι) := UnitAddTorus.mFourier (n j) y * f (-y)
  have hg (j : Fin k) : Continuous (g j) :=
    (UnitAddTorus.mFourier (n j)).continuous.mul (f.continuous.comp continuous_neg)
  refine ⟨k, n, fun j => c j * ∫ y, g j y ∂torusHaar ι, ?_⟩
  intro x
  unfold convolutionValue
  calc
    _ = ∫ y, productValue M (x + y) • f (-y) ∂torusHaar ι := by
      let G (y : UnitAddTorus ι) := productValue M y • f (x - y)
      simpa only [G, sub_add_eq_sub_sub, sub_self, zero_sub] using
        (integral_add_left_eq_self (μ := torusHaar ι) G x).symm
    _ = ∫ y, ∑ j, (c j * UnitAddTorus.mFourier (n j) x) * g j y ∂torusHaar ι := by
      congr 1
      ext y
      rw [Complex.real_smul, h, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [mFourier_add_point]
      dsimp only [g]
      ac_rfl
    _ = _ := by
      rw [integral_finsetSum]
      · simp_rw [integral_const_mul]
        apply Finset.sum_congr rfl
        intro j _
        ac_rfl
      · intro j _
        exact (continuous_const.mul (hg j)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)

/-- Sum of the products obtained by omitting one coordinate of the kernel. -/
private def omittedProducts {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ℕ)
    (y : UnitAddTorus ι) : ℝ :=
  ∑ i : ι, ∏ j ∈ Finset.univ.erase i, kernelValue M (y j)

private theorem continuous_omittedProducts {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ℕ) :
    Continuous (omittedProducts M : UnitAddTorus ι → ℝ) := by
  exact continuous_finsetSum _ fun i _ =>
    continuous_finsetProd _ fun j _ => (continuous_kernel M).comp (continuous_apply j)

private theorem omittedProducts_nonnegative {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ℕ) (y : UnitAddTorus ι) : 0 ≤ omittedProducts M y :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun j _ => fejer_nonnegative M (y j)

private theorem integral_omittedProducts {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℕ} (hM : 0 < M) :
    ∫ y, omittedProducts M y ∂torusHaar ι = (Fintype.card ι : ℝ) := by
  have continuous_omit (i : ι) :
      Continuous (fun y : UnitAddTorus ι => ∏ j ∈ Finset.univ.erase i, kernelValue M (y j)) :=
    continuous_finsetProd _ fun j _ => (continuous_kernel M).comp (continuous_apply j)
  have integral_omit (i : ι) :
      ∫ y : UnitAddTorus ι, ∏ j ∈ Finset.univ.erase i, kernelValue M (y j) ∂torusHaar ι = 1 := by
    let a (j : ι) (x : UnitAddCircle) := if j = i then 1 else kernelValue M x
    have h (y : UnitAddTorus ι) :
        ∏ j ∈ Finset.univ.erase i, kernelValue M (y j) = ∏ j, a j (y j) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      rw [show a i (y i) = 1 by simp [a], one_mul]
      exact Finset.prod_congr rfl fun j hj => by simp [a, (Finset.mem_erase.mp hj).1]
    simp_rw [h]
    rw [integral_fintype_prod_eq_prod]
    apply Finset.prod_eq_one
    intro j _
    by_cases hji : j = i
    · simp [a, hji]
    · simp [a, hji, fejer_integral_one M hM]
  unfold omittedProducts
  rw [integral_finsetSum Finset.univ fun i _ =>
    (continuous_omit i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
  simp [integral_omit]

private theorem product_bound_of_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ℕ) (y : UnitAddTorus ι) (i : ι) {B : ℝ} (hB : 0 ≤ B)
    (hi : kernelValue M (y i) ≤ B) :
    productValue M y ≤ B * omittedProducts M y := by
  have hnonneg (j : ι) : 0 ≤ kernelValue M (y j) := fejer_nonnegative M (y j)
  unfold productValue omittedProducts
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact (mul_le_mul_of_nonneg_right hi (Finset.prod_nonneg fun j _ => hnonneg j)).trans
    (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun j : ι => ∏ k ∈ Finset.univ.erase j, kernelValue M (y k))
        (fun j _ => Finset.prod_nonneg fun k _ => hnonneg k) (Finset.mem_univ i)) hB)

theorem fejer_uniform_convergence : uniformConvergence := by
  intro ι _ f
  classical
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨δ, hδ, hnear⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε / 2) (half_pos hε)
  obtain ⟨C, hC, hbound⟩ :=
    bound_away_from_zero (Metric.ball 0 δ) (Metric.ball_mem_nhds _ hδ)
  let B (M : ℕ) := (M : ℝ)⁻¹ * C
  have hB (M : ℕ) : 0 ≤ B M := by dsimp [B]; positivity
  have hsmall : ∀ᶠ M : ℕ in atTop, 2 * ‖f‖ * B M * (Fintype.card ι : ℝ) < ε / 2 := by
    have hlim : Tendsto (fun M => 2 * ‖f‖ * B M * (Fintype.card ι : ℝ)) atTop (𝓝 0) := by
      simpa [B] using (((inv_nat_tendsto.mul_const C).const_mul (2 * ‖f‖)).mul_const
        (Fintype.card ι : ℝ))
    exact hlim.eventually_lt_const (half_pos hε)
  filter_upwards [hsmall, eventually_gt_atTop (0 : ℕ)] with M hMε hM x
  let g (y : UnitAddTorus ι) := productValue M y • (f (x - y) - f x)
  let bound (y : UnitAddTorus ι) :=
    ε / 2 * productValue M y + (2 * ‖f‖ * B M) * omittedProducts M y
  have hpoint (y : UnitAddTorus ι) : ‖g y‖ ≤ bound y := by
    have hprod := product_nonnegative M y
    rw [show ‖g y‖ = productValue M y * ‖f (x - y) - f x‖ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hprod]]
    by_cases hy : dist y 0 < δ
    · have hdist : dist x (x - y) < δ := by
        rwa [dist_eq_norm, sub_sub_cancel, ← dist_zero_right]
      have hlocal := (hnear hdist).le
      rw [dist_eq_norm, norm_sub_rev (f x)] at hlocal
      calc
        _ ≤ productValue M y * (ε / 2) := mul_le_mul_of_nonneg_left hlocal hprod
        _ ≤ bound y := by
          rw [mul_comm]
          exact le_add_of_nonneg_right
            (mul_nonneg (mul_nonneg (by positivity) (hB M)) (omittedProducts_nonnegative M y))
    · obtain ⟨i, hi⟩ : ∃ i, y i ∉ Metric.ball (0 : UnitAddCircle) δ := by
        by_contra! hall
        apply hy
        exact (dist_pi_lt_iff hδ).mpr hall
      have hfar := product_bound_of_coord M y i (hB M) (hbound M (y i) hi)
      have hglobal : ‖f (x - y) - f x‖ ≤ 2 * ‖f‖ := by
        calc
          _ ≤ ‖f (x - y)‖ + ‖f x‖ := norm_sub_le _ _
          _ ≤ _ := by linarith [f.norm_coe_le_norm (x - y), f.norm_coe_le_norm x]
      calc
        _ ≤ (B M * omittedProducts M y) * (2 * ‖f‖) :=
          mul_le_mul hfar hglobal (norm_nonneg _) (mul_nonneg (hB M) (omittedProducts_nonnegative M y))
        _ = (2 * ‖f‖ * B M) * omittedProducts M y := by ring
        _ ≤ bound y := le_add_of_nonneg_left (mul_nonneg (half_pos hε).le hprod)
  have hc₂ : Continuous (fun y : UnitAddTorus ι => productValue M y • f (x - y)) :=
    (continuous_product M).smul (f.continuous.comp (continuous_const.sub continuous_id))
  have hc₃ : Continuous (fun y : UnitAddTorus ι => productValue M y • f x) :=
    (continuous_product M).smul continuous_const
  have hg : Continuous g := by
    simp only [g, smul_sub]
    exact hc₂.sub hc₃
  have hbound₁ : Continuous (fun y : UnitAddTorus ι => ε / 2 * productValue M y) :=
    continuous_const.mul (continuous_product M)
  have hbound₂ : Continuous (fun y : UnitAddTorus ι => (2 * ‖f‖ * B M) * omittedProducts M y) :=
    continuous_const.mul (continuous_omittedProducts M)
  have heq : (∫ y, g y ∂torusHaar ι) = convolutionValue M f x - f x := by
    simp only [g, smul_sub]
    rw [integral_sub (hc₂.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hc₃.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      integral_smul_const, integral_product hM, one_smul]
    rfl
  have hval : (∫ y, bound y ∂torusHaar ι) =
      ε / 2 + 2 * ‖f‖ * B M * (Fintype.card ι : ℝ) := by
    dsimp only [bound]
    rw [integral_add (hbound₁.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hbound₂.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      integral_const_mul, integral_const_mul, integral_product hM, integral_omittedProducts hM, mul_one]
  rw [dist_comm, dist_eq_norm, ← heq]
  calc
    _ ≤ ∫ y, ‖g y‖ ∂torusHaar ι := norm_integral_le_integral_norm _
    _ ≤ ∫ y, bound y ∂torusHaar ι :=
      integral_mono (hg.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((hbound₁.add hbound₂).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        hpoint
    _ < ε := by rw [hval]; linarith

theorem fejer_circle_approximation : circleApproximation := by
  intro f conv
  let F : C(UnitAddTorus Unit, ℂ) := ⟨fun y => f (y ()),
    f.continuous.comp (continuous_apply ())⟩
  let e : UnitAddCircle → UnitAddTorus Unit := fun x _ => x
  have hconv (M : ℕ) (x : UnitAddCircle) : convolutionValue M F (e x) = conv M x := by
    let μ (_ : Unit) := circleHaar
    let G (y : UnitAddCircle) := kernelValue M y • f (x - y)
    have h := (measurePreserving_piUnique μ).integral_comp' G
    change (∫ y : UnitAddTorus Unit, G (y ()) ∂torusHaar Unit) = conv M x at h
    simpa only [convolutionValue, productValue, Fintype.prod_unique, G, F, e,
      ContinuousMap.coe_mk, Pi.sub_apply] using h
  constructor
  · have h := (fejer_uniform_convergence F).comp e
    simpa only [Function.comp_def, hconv, F, e, ContinuousMap.coe_mk] using h
  · intro M
    obtain ⟨k, n, c, h⟩ := fejer_convolution_polynomial M F
    refine ⟨k, fun j => n j (), c, fun x => ?_⟩
    simpa only [hconv, UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fintype.prod_unique, e]
      using h (e x)

end ComplexShiftLimits
