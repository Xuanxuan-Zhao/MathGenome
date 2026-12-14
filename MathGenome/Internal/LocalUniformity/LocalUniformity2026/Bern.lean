import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Bern

open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

namespace LocalUniformity.Bern

open BernSpec

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma integrable_norm_sq {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] {X : Ω → E} {B : ℝ} (hm : Measurable X)
    (hb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ B) : Integrable (fun ω => ‖X ω‖ ^ 2) μ := by
  refine Integrable.of_bound (hm.norm.pow_const 2).aestronglyMeasurable (B ^ 2) ?_
  filter_upwards [hb] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  gcongr

private lemma exp_integrable {X : Ω → ℝ} {B : ℝ} (hm : Measurable X)
    (hb : ∀ᵐ ω ∂μ, |X ω| ≤ B) (t : ℝ) :
    Integrable (fun ω => Real.exp (t * X ω)) μ := by
  refine Integrable.of_bound (by fun_prop) (Real.exp (|t| * B)) ?_
  filter_upwards [hb] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  exact (le_abs_self _).trans (by rw [abs_mul]; gcongr)

private lemma exp_le_quadratic {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + 2 * x ^ 2 := by
  have h := le_trans (le_abs_self _) (Real.exp_bound (n := 2) hx (by decide))
  norm_num [Finset.sum_range_succ, sq_abs] at h
  nlinarith [sq_nonneg x]

private lemma mgf_le_quadratic {X : Ω → ℝ} {B t : ℝ}
    (hm : Measurable X) (hb : ∀ᵐ ω ∂μ, |X ω| ≤ B) (hc : ∫ ω, X ω ∂μ = 0)
    (ht : |t| * B ≤ 1) :
    mgf X μ t ≤ Real.exp (2 * t ^ 2 * ∫ ω, |X ω| ^ 2 ∂μ) := by
  have hX := Integrable.of_bound hm.aestronglyMeasurable B
    (by simpa only [Real.norm_eq_abs] using hb)
  have hX2 : Integrable (fun ω => |X ω| ^ 2) μ := by
    simpa only [Real.norm_eq_abs] using
      (integrable_norm_sq (μ := μ) hm (by simpa only [Real.norm_eq_abs] using hb))
  have hlin := hX.const_mul t
  have hquad := hX2.const_mul (2 * t ^ 2)
  have hlin' : Integrable (fun ω => 1 + t * X ω) μ := (integrable_const 1).add hlin
  calc
    mgf X μ t ≤ ∫ ω, (1 + t * X ω) + (2 * t ^ 2) * |X ω| ^ 2 ∂μ := by
      apply integral_mono_ae (exp_integrable hm hb t) (hlin'.add hquad)
      filter_upwards [hb] with ω hω
      have htx : |t * X ω| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left hω (abs_nonneg _)).trans ht
      change Real.exp (t * X ω) ≤ 1 + t * X ω + 2 * t ^ 2 * |X ω| ^ 2
      simpa only [mul_pow, sq_abs, mul_assoc] using exp_le_quadratic htx
    _ = 1 + 2 * t ^ 2 * ∫ ω, |X ω| ^ 2 ∂μ := by
      rw [integral_add hlin' hquad,
        integral_add (integrable_const 1) hlin, integral_const_mul, integral_const_mul, hc]
      simp
    _ ≤ _ := Real.add_one_le_exp _ |>.trans_eq' (add_comm _ _)

private lemma mgf_sum_bound {Y : ι → Ω → ℝ} {B v t : ℝ}
    (hi : iIndepFun Y μ) (hm : ∀ j, Measurable (Y j))
    (hc : ∀ j, ∫ ω, Y j ω ∂μ = 0) (hb : Bounds μ Y B v) (ht : |t| * B ≤ 1) :
    mgf (∑ j, Y j) μ t ≤ Real.exp (2 * t ^ 2 * v) := by
  rw [hi.mgf_sum hm]
  calc
    _ ≤ ∏ j, Real.exp (2 * t ^ 2 * ∫ ω, |Y j ω| ^ 2 ∂μ) :=
      Finset.prod_le_prod₀ (fun _ _ => mgf_nonneg)
        (fun j _ => mgf_le_quadratic (hm j)
          (by simpa only [Real.norm_eq_abs] using hb.1 j) (hc j) ht)
    _ ≤ _ := by
      rw [← Real.exp_sum, ← Finset.mul_sum, Real.exp_le_exp]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simpa only [Real.norm_eq_abs] using hb.2

private lemma tail_exponent {B v u : ℝ} (hB : 0 < B) (hv : 0 < v) (hu : 0 < u) :
    let t := min (u / (4 * v)) (1 / (2 * B));
    -t * u + 2 * t ^ 2 * v ≤ -(1 / 8 : ℝ) * min (u ^ 2 / v) (u / B) := by
  dsimp only
  set t := min (u / (4 * v)) (1 / (2 * B)) with ht
  have ht0 : 0 ≤ t := le_min (by positivity) (by positivity)
  have htv : t * (4 * v) ≤ u := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have hquad : 2 * t ^ 2 * v ≤ t * u / 2 := by
    nlinarith [mul_nonneg ht0 (sub_nonneg.mpr htv)]
  have hmin : min (u ^ 2 / v) (u / B) ≤ 4 * t * u := by
    rcases le_total (u / (4 * v)) (1 / (2 * B)) with h | h
    · rw [ht, min_eq_left h]
      convert (min_le_left (u ^ 2 / v) (u / B)) using 1
      field_simp
    · rw [ht, min_eq_right h]
      apply (min_le_right _ _).trans
      have h : 0 ≤ u / B := by positivity
      convert le_add_of_nonneg_right h using 1
      field_simp
      ring
  linarith

private lemma tail_zero {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] {Y : ι → Ω → E} {B v u : ℝ}
    (hm : ∀ j, Measurable (Y j)) (hu : 0 < u)
    (hb : Bounds μ Y B v) (hz : B = 0 ∨ v = 0) :
    μ.real {ω | u < ‖∑ j, Y j ω‖} = 0 := by
  have hzero : ∀ j, ∀ᵐ ω ∂μ, Y j ω = 0 := by
    rcases hz with rfl | rfl
    · intro j
      filter_upwards [hb.1 j] with ω hω
      exact norm_le_zero_iff.mp hω
    · intro j
      have hnonneg : ∀ k, 0 ≤ ∫ ω, ‖Y k ω‖ ^ 2 ∂μ :=
        fun k => integral_nonneg (fun _ => sq_nonneg _)
      have h0 : (∫ ω, ‖Y j ω‖ ^ 2 ∂μ) = 0 :=
        le_antisymm ((Finset.single_le_sum (fun k _ => hnonneg k) (Finset.mem_univ j)).trans hb.2)
          (hnonneg j)
      have hsq := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg ‖Y j ω‖)
        (integrable_norm_sq (hm j) (hb.1 j))).mp h0
      filter_upwards [hsq] with ω hω
      simpa using hω
  have hnull : μ {ω | u < ‖∑ j, Y j ω‖} = 0 := by
    have hle : ∀ᵐ ω ∂μ, ¬ u < ‖∑ j, Y j ω‖ := by
      filter_upwards [ae_all_iff.mpr hzero] with ω hω
      simp [hω, hu.not_gt]
    simpa only [not_not] using ae_iff.mp hle
  simp [Measure.real, hnull]

theorem real : BernSpec.realStatement := by
  intro ι _ Ω _ μ _ Y hi hm hc B v u hB hv hu hb
  by_cases hz : B = 0 ∨ v = 0
  · simpa [tailBound, hz, Real.norm_eq_abs] using (tail_zero hm hu hb hz).le
  rw [tailBound, ite_eq_right hz]
  have hBp : 0 < B := lt_of_le_of_ne hB (Ne.symm fun h => hz (Or.inl h))
  have hvp : 0 < v := lt_of_le_of_ne hv (Ne.symm fun h => hz (Or.inr h))
  let t := min (u / (4 * v)) (1 / (2 * B))
  have ht0 : 0 ≤ t := le_min (by positivity) (by positivity)
  have htB : |t| * B ≤ 1 := by
    rw [abs_of_nonneg ht0]
    have h := (le_div_iff₀ (show 0 < 2 * B by positivity)).mp
      (show t ≤ 1 / (2 * B) from min_le_right _ _)
    linarith
  let S : Ω → ℝ := ∑ j, Y j
  have hint (s : ℝ) : Integrable (fun ω => Real.exp (s * S ω)) μ :=
    hi.integrable_exp_mul_sum hm (s := Finset.univ) (fun j _ =>
      exp_integrable (hm j) (by simpa only [Real.norm_eq_abs] using hb.1 j) s)
  have hmgf (s : ℝ) (hs : |s| * B ≤ 1) :
      mgf S μ s ≤ Real.exp (2 * s ^ 2 * v) := mgf_sum_bound hi hm hc hb hs
  have hup : μ.real {ω | u ≤ S ω} ≤
      Real.exp (-(1 / 8 : ℝ) * min (u ^ 2 / v) (u / B)) := by
    calc
      _ ≤ Real.exp (-t * u) * mgf S μ t := measure_ge_le_exp_mul_mgf u ht0 (hint t)
      _ ≤ Real.exp (-t * u + 2 * t ^ 2 * v) := by
        rw [Real.exp_add]
        gcongr
        exact hmgf t htB
      _ ≤ _ := Real.exp_le_exp.mpr (tail_exponent hBp hvp hu)
  have hdown : μ.real {ω | S ω ≤ -u} ≤
      Real.exp (-(1 / 8 : ℝ) * min (u ^ 2 / v) (u / B)) := by
    calc
      _ ≤ Real.exp (-t * u) * mgf S μ (-t) := by
        simpa only [neg_neg, mul_neg, neg_mul] using
          measure_le_le_exp_mul_mgf (-u) (neg_nonpos.mpr ht0) (hint (-t))
      _ ≤ Real.exp (-t * u + 2 * t ^ 2 * v) := by
        rw [Real.exp_add]
        gcongr
        simpa only [neg_sq] using hmgf (-t) (by simpa only [abs_neg] using htB)
      _ ≤ _ := Real.exp_le_exp.mpr (tail_exponent hBp hvp hu)
  calc
    _ ≤ μ.real ({ω | u ≤ S ω} ∪ {ω | S ω ≤ -u}) := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro ω hω
      change u < |∑ j, Y j ω| at hω
      rw [← Finset.sum_apply] at hω
      rcases lt_abs.mp hω with h | h
      · exact Or.inl h.le
      · exact Or.inr (by dsimp [S]; linarith)
    _ ≤ μ.real {ω | u ≤ S ω} + μ.real {ω | S ω ≤ -u} := measureReal_union_le _ _
    _ ≤ _ := by linarith

private lemma projected_bounds {Y : ι → Ω → ℂ} (L : ℂ →L[ℝ] ℝ)
    (hL : ∀ z, ‖L z‖ ≤ ‖z‖) (hm : ∀ j, Measurable (Y j)) {B v : ℝ}
    (hb : Bounds μ Y B v) : Bounds μ (fun j ω => L (Y j ω)) B v := by
  have hp (j : ι) : Measurable (fun ω => L (Y j ω)) := L.continuous.measurable.comp (hm j)
  refine ⟨fun j => (hb.1 j).mono (fun ω hω => (hL (Y j ω)).trans hω), ?_⟩
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) hb.2
  refine integral_mono_ae (integrable_norm_sq (B := B) (hp j) ?_) (integrable_norm_sq (hm j) (hb.1 j)) ?_
  · exact (hb.1 j).mono (fun ω hω => (hL (Y j ω)).trans hω)
  · exact ae_of_all _ (fun ω => pow_le_pow_left₀ (norm_nonneg _) (hL (Y j ω)) 2)

private lemma component_tail {B v u : ℝ} (hB : 0 ≤ B) (hu : 0 ≤ u) :
    tailBound 2 (1 / 8) B v (u / 2) + tailBound 2 (1 / 8) B v (u / 2) ≤
      tailBound 4 (1 / 32) B v u := by
  by_cases hz : B = 0 ∨ v = 0
  · simp [tailBound, hz]
  simp only [tailBound, hz, ↓reduceIte]
  rw [← add_mul]
  norm_num only
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  have hleft : (1 / 4 : ℝ) * (u ^ 2 / v) = (u / 2) ^ 2 / v := by ring
  have hright : (1 / 4 : ℝ) * (u / B) ≤ (u / 2) / B := by
    have h : 0 ≤ u / B := div_nonneg hu hB
    linarith [show (u / 2) / B = (u / B) / 2 by ring]
  have hmin : (1 / 4 : ℝ) * min (u ^ 2 / v) (u / B) ≤
      min ((u / 2) ^ 2 / v) ((u / 2) / B) := by
    refine le_min ?_ ?_
    · rw [← hleft]
      gcongr
      exact min_le_left _ _
    · refine le_trans ?_ hright
      gcongr
      exact min_le_right _ _
  linarith

theorem complex : BernSpec.complexStatement := by
  intro ι _ Ω _ μ _ Y hi hm hc B v u hB hv hu hb
  let S (ω : Ω) := ∑ j, Y j ω
  have hproj (L : ℂ →L[ℝ] ℝ) (hL : ∀ z, ‖L z‖ ≤ ‖z‖) :
      μ.real {ω | u / 2 < |L (S ω)|} ≤ tailBound 2 (1 / 8) B v (u / 2) := by
    have h := real μ (fun j ω => L (Y j ω))
      (hi.comp (fun _ => L) (fun _ => L.continuous.measurable))
      (fun j => L.continuous.measurable.comp (hm j)) (fun j => by
        rw [L.integral_comp_comm (Integrable.of_bound (hm j).aestronglyMeasurable B (hb.1 j)),
          hc j, map_zero])
      B v (u / 2) hB hv (by positivity) (projected_bounds L hL hm hb)
    simpa only [S, map_sum] using h
  have hre := hproj Complex.reCLM (fun z => by
    simpa only [Complex.reCLM_apply, Real.norm_eq_abs] using Complex.abs_re_le_norm z)
  have him := hproj Complex.imCLM (fun z => by
    simpa only [Complex.imCLM_apply, Real.norm_eq_abs] using Complex.abs_im_le_norm z)
  let A := {ω | u / 2 < |(S ω).re|}
  let C := {ω | u / 2 < |(S ω).im|}
  calc
    _ ≤ μ.real (A ∪ C) := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro ω hω
      by_contra h
      have h' : ¬ u / 2 < |(S ω).re| ∧ ¬ u / 2 < |(S ω).im| := not_or.mp h
      change u < ‖S ω‖ at hω
      linarith [Complex.norm_le_abs_re_add_abs_im (S ω),
        le_of_not_gt h'.1, le_of_not_gt h'.2]
    _ ≤ μ.real A + μ.real C := measureReal_union_le _ _
    _ ≤ tailBound 2 (1 / 8) B v (u / 2) + tailBound 2 (1 / 8) B v (u / 2) :=
      add_le_add hre him
    _ ≤ _ := component_tail hB hu.le

theorem weightedReal : BernSpec.weightedRealStatement := by
  intro ι _ Ω _ μ _ Y w hi hm hc
  exact real μ (fun j ω => w j * Y j ω)
    (hi.comp (fun j x => w j * x) (by fun_prop))
    (fun j => (hm j).const_mul (w j))
    (fun j => by rw [integral_const_mul, hc j, mul_zero])

theorem weightedComplex : BernSpec.weightedComplexStatement := by
  intro ι _ Ω _ μ _ Y w hi hm hc
  exact complex μ (fun j ω => w j * Y j ω)
    (hi.comp (fun j x => w j * x) (by fun_prop))
    (fun j => (hm j).const_mul (w j))
    (fun j => by rw [integral_const_mul, hc j, mul_zero])

theorem conditionalReal : BernSpec.conditionalRealStatement := by
  intro ι _ Ω _ μ _ A Y w hA hi hm hc
  let := cond_isProbabilityMeasure hA
  exact weightedReal (μ[|A]) Y w hi hm hc

theorem conditionalComplex : BernSpec.conditionalComplexStatement := by
  intro ι _ Ω _ μ _ A Y w hA hi hm hc
  let := cond_isProbabilityMeasure hA
  exact weightedComplex (μ[|A]) Y w hi hm hc

theorem kernelReal : BernSpec.kernelRealStatement := by
  intro ι _ Ω _ α _ κ _ x Y w hi hm hc
  exact weightedReal (κ x) Y w hi hm hc

theorem kernelComplex : BernSpec.kernelComplexStatement := by
  intro ι _ Ω _ α _ κ _ x Y w hi hm hc
  exact weightedComplex (κ x) Y w hi hm hc

end LocalUniformity.Bern
