import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.FourierWeights
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.Scheme
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.RealMethod
import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.TorusBasis

noncomputable section
namespace JointExpansions.AN13.FourierWeights
open AN06.Fourier
open scoped ENNReal

private abbrev R : X ≃ₗᵢ[ℂ] Y := (torusFourierBasis 1 1).repr

theorem coeff_repr (f : X) (k : ℤ) : coeff f k = R f (freq k) :=
  (torusFourierBasis_repr 1 1 f (freq k)).symm

theorem expansion (f : X) : HasSum (fun k => coeff f k • e k) f :=
  freq.hasSum_iff.mpr (hasSum_torusFourierSeries 1 1 f)

theorem parseval (f : X) : HasSum (fun k => ‖coeff f k‖ ^ 2) (‖f‖ ^ 2) :=
  freq.hasSum_iff.mpr (hasSum_sq_torusFourierCoefficient 1 1 f)

private def band (n : ℕ+) := Finset.Icc (-(n.val : ℤ)) (n.val : ℤ)

private lemma mem_band (n : ℕ+) (k : ℤ) : k ∈ band n ↔ k.natAbs ≤ n.val := by
  rw [band, Finset.mem_Icc]
  omega

private def C (k : ℤ) : X →L[ℂ] ℂ := innerSL ℂ (e k)

private lemma C_eq (f : X) (k : ℤ) : C k f = coeff f k := by
  rw [coeff_repr, R, HilbertBasis.repr_apply_apply, torusFourierBasis_apply]
  rfl

private lemma C_e (k j : ℤ) : C k (e j) = if k = j then 1 else 0 := by
  classical
  change inner ℂ (modeL2 1 1 (freq k)) (modeL2 1 1 (freq j)) = _
  rw [orthonormal_iff_ite.mp (orthonormal_modeL2 1 1)]
  simp

theorem coeff_zero {n : ℕ+} {v : X} (hv : v ∈ V n) {k : ℤ}
    (hk : ¬ k.natAbs ≤ n.val) : coeff v k = 0 := by
  rw [← C_eq]
  suffices V n ≤ LinearMap.ker (C k).toLinearMap from this hv
  apply Submodule.span_le.mpr
  rintro _ ⟨j, hj, rfl⟩
  change C k (e j) = 0
  rw [C_e, if_neg (show k ≠ j by rintro rfl; exact hk hj)]

theorem error_tail (n : ℕ+) (f : X) :
    HasSum (tail n f) (Metric.infDist f (V n : Set X) ^ 2) := by
  let p := ∑ j ∈ band n, coeff f j • e j
  have hp : p ∈ V n := by
    apply Submodule.sum_mem
    intro j hj
    exact (V n).smul_mem _ (Submodule.subset_span ⟨j, (mem_band n j).mp hj, rfl⟩)
  have hs : HasSum (tail n f) (‖f - p‖ ^ 2) := by
    apply (parseval (f - p)).congr_fun
    intro k
    rw [← C_eq, map_sub, C_eq]
    by_cases h : k.natAbs ≤ n.val
    · have he : C k p = coeff f k := by
        simp [p, map_sum, C_e, (mem_band n k).mpr h]
      simp [tail, h, he]
    · simp [tail, h, C_eq, coeff_zero hp h]
  have best : IsBest f (V n : Set X) p := by
    apply (isBest_iff _ _ _).mpr
    refine ⟨hp, ?_⟩
    intro v hv
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    refine hasSum_le (fun k => ?_) hs (parseval (f - v))
    rw [tail, ← C_eq (f - v), map_sub, C_eq, C_eq]
    split
    · exact sq_nonneg _
    · rename_i hk
      rw [coeff_zero hv hk, sub_zero]
  rw [← best.2]
  exact hs

theorem scheme : schemeResult := by
  let S : Scheme ℂ X := {
    V := fun n => ↑(V n)
    κ := 1
    closed := by
      intro n
      have hf : Set.Finite {k : ℤ | k.natAbs ≤ n.val} :=
        (band n).finite_toSet.subset fun k hk => (mem_band n k).mpr hk
      haveI : FiniteDimensional ℂ (V n) := Module.Finite.span_of_finite ℂ (hf.image e)
      exact (V n).closed_of_finiteDimensional
    nested := by
      intro m n h
      exact Submodule.span_mono (Set.image_mono (fun k hk =>
        le_trans (show k.natAbs ≤ m.val from hk) (show m.val ≤ n.val from h)))
    zero_mem := fun n => (V n).zero_mem
    smul_mem := fun n c _ _ hx => (V n).smul_mem c hx
    add_mem := by
      intro n x y hx hy
      rw [one_mul]
      exact (V n).add_mem hx hy }
  exact ⟨S, rfl, fun _ => rfl, error_tail⟩

private def w (r : OrderParam) (k : ℤ) : ℂ :=
  ((1 + (k.natAbs : ℝ)) ^ r.val : ℝ)

private lemma w_norm (r : OrderParam) (k : ℤ) :
    ‖w r k‖ = (1 + (k.natAbs : ℝ)) ^ r.val := by
  rw [w, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

private lemma w_ge (r : OrderParam) (k : ℤ) : 1 ≤ ‖w r k‖ := by
  rw [w_norm]
  exact Real.one_le_rpow (by simp) r.property.le

private lemma w_ne (r : OrderParam) (k : ℤ) : w r k ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (w_ge r k))

private lemma div_bound (r : OrderParam) (k : ℤ) (z : ℂ) :
    ‖z / w r k‖ ≤ ‖z‖ := by
  rw [norm_div]
  exact div_le_self (norm_nonneg _) (w_ge r k)

private def D (r : OrderParam) : Y →ₗ[ℂ] Y where
  toFun y := ⟨fun m => y m / w r (m 0),
    (lp.memℓp y).mono' fun m => div_bound r (m 0) (y m)⟩
  map_add' y z := by
    apply lp.ext
    funext m
    exact add_div _ _ _
  map_smul' c y := by
    apply lp.ext
    funext m
    exact mul_div_assoc c (y m) (w r (m 0))

private def inclusion (r : OrderParam) : InterpolationInclusion ℂ Y X := by
  let L := R.symm.toLinearEquiv.toLinearMap.comp (D r)
  have hb : ∀ y, ‖L y‖ ≤ 1 * ‖y‖ := by
    intro y
    change ‖R.symm (D r y)‖ ≤ _
    rw [LinearIsometryEquiv.norm_map, one_mul]
    exact lp.norm_mono (by norm_num) fun m => div_bound r (m 0) (y m)
  refine ⟨L.mkContinuous 1 hb, ?_⟩
  intro y z h
  have hh : D r y = D r z := R.symm.injective h
  apply lp.ext
  funext m
  have a := congrArg (fun t : Y => t m) hh
  change y m / w r (m 0) = z m / w r (m 0) at a
  exact (div_left_inj' (w_ne r (m 0))).mp a

private lemma coord (r : OrderParam) (y : Y) (k : ℤ) :
    coeff ((inclusion r).val y) k = y (freq k) / w r k := by
  rw [coeff_repr]
  change R (R.symm (D r y)) (freq k) = _
  rw [R.apply_symm_apply]
  rfl

private lemma weighted (r : OrderParam) (f : X) (k : ℤ) :
    energy r f k = ‖coeff f k * w r k‖ ^ 2 := by
  rw [energy, norm_mul, w_norm, mul_pow, mul_comm (‖coeff f k‖ ^ 2),
    ← Real.rpow_mul_natCast (by positivity)]
  norm_num [mul_comm]

private lemma energy_sum (r : OrderParam) (y : Y) :
    HasSum (energy r ((inclusion r).val y)) (‖y‖ ^ 2) := by
  have h : HasSum (fun m => ‖y m‖ ^ 2) (‖y‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.hasSum_norm (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal) y
  apply (freq.hasSum_iff.mpr h).congr_fun
  intro k
  rw [weighted, coord, div_mul_cancel₀ _ (w_ne r k)]
  rfl

private lemma range_iff (r : OrderParam) (f : X) :
    f ∈ Set.range (inclusion r).val ↔ Summable (energy r f) := by
  constructor
  · rintro ⟨y, rfl⟩
    exact (energy_sum r y).summable
  intro hs
  let a : Frequency 1 → ℂ := fun m => coeff f (m 0) * w r (m 0)
  have ha : Memℓp a 2 := by
    apply memℓp_gen
    apply freq.summable_iff.mp
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact hs.congr fun k => weighted r f k
  let y : Y := ⟨a, ha⟩
  refine ⟨y, ?_⟩
  apply (expansion ((inclusion r).val y)).unique
  apply (expansion f).congr_fun
  intro k
  rw [coord]
  change (coeff f k * w r k / w r k) • e k = _
  rw [mul_div_cancel_right₀ _ (w_ne r k)]

private lemma jackson (r : OrderParam) (n : ℕ+) (y : Y) :
    Metric.infDist ((inclusion r).val y) (V n : Set X) ≤
      (n.val : ℝ) ^ (-r.val) * ‖y‖ := by
  have hn : 0 < (n.val : ℝ) := by exact_mod_cast n.property
  rw [Real.rpow_neg hn.le, ← div_eq_inv_mul, le_div_iff₀ (by positivity), mul_comm]
  apply (sq_le_sq₀ (mul_nonneg (by positivity) Metric.infDist_nonneg) (norm_nonneg _)).mp
  rw [mul_pow]
  refine hasSum_le (fun k => ?_) ((error_tail n ((inclusion r).val y)).mul_left _)
    (energy_sum r y)
  rw [tail, weighted, norm_mul, mul_pow, w_norm]
  split
  · rw [mul_zero]
    positivity
  · rename_i hk
    have h : (n.val : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast (le_of_not_ge hk)
    rw [mul_comm (‖coeff _ _‖ ^ 2)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (Real.rpow_le_rpow hn.le (by linarith) r.property.le) 2) (sq_nonneg _)

private lemma bernstein (r : OrderParam) (n : ℕ+) (v : X) (hv : v ∈ V n) :
    ∃ y : Y, (inclusion r).val y = v ∧
      ‖y‖ ≤ (2 : ℝ) ^ r.val * (n.val : ℝ) ^ r.val * ‖v‖ := by
  have hs : Summable (energy r v) := by
    apply summable_of_ne_finset_zero (s := band n)
    intro k hk
    simp [energy, coeff_zero hv (mt (mem_band n k).mpr hk)]
  obtain ⟨y, hy⟩ := (range_iff r v).mpr hs
  refine ⟨y, hy, ?_⟩
  have he := energy_sum r y
  rw [hy] at he
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow]
  refine hasSum_le (fun k => ?_) he ((parseval v).mul_left _)
  rw [weighted, norm_mul, mul_pow, w_norm, mul_comm (‖coeff v k‖ ^ 2)]
  by_cases hk : k.natAbs ≤ n.val
  · have hn : (1 : ℝ) ≤ n.val := by exact_mod_cast n.property
    have h : (k.natAbs : ℝ) ≤ n.val := by exact_mod_cast hk
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity : (0 : ℝ) ≤ n.val)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (Real.rpow_le_rpow (by positivity) (by linarith) r.property.le) 2) (sq_nonneg _)
  · simp [coeff_zero hv hk]

theorem weights : weightsResult :=
  fun r => ⟨inclusion r, range_iff r, energy_sum r, jackson r, bernstein r⟩

end JointExpansions.AN13.FourierWeights
