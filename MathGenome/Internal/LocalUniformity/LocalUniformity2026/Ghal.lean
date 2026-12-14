import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Ghal
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CommonIntegral
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Gmean
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace LocalUniformity.Ghal

open Set MeasureTheory intervalIntegral ArithmeticFunction
open GhalSpec LongConvolutionSpec CommonIntegralSpec PerronSpec
open scoped BigOperators
noncomputable section

open private mem_positiveUpTo onLine_re roughOneBounded zeta_near_one
  integral_decaying_power from MathGenome.Internal.LocalUniformity.LocalUniformity2026.LongConvolution
open private large_scales continuous_polynomial continuousOn_integral_prod continuousOn_contour
  contourIntegrand integral₂_mono norm_integral₂_le
  summable_rough continuousOn_series from MathGenome.Internal.LocalUniformity.LocalUniformity2026.CommonIntegral

private def polynomialSupport (M y : ℝ) : Finset ℕ :=
  (positiveUpTo M).filter (fun n : ℕ => y < (n : ℝ) ∧ (n : ℝ) < M)

/-- Apply the Mangoldt mean square with coefficients zero off the strict polynomial band. -/
private theorem polynomial_square_bound {Δ C X y σ : ℝ}
    (H : ∀ (a : ArithmeticSequence) (u T M : ℝ), 1 ≤ T →
      let s := (initialSegment ⌊M⌋₊).filter
        (fun n : ℕ => T ^ (2 / WidthSpec.rho0 Δ) ≤ (n : ℝ))
      (∫ t in Icc (u - T) (u + T),
        ‖∑ n ∈ s, a n * (vonMangoldt n : ℂ) * archimedeanTwist (-t) n‖ ^ 2)
      ≤ C * ∑ n ∈ s, (n : ℝ) * ‖a n‖ ^ 2 * vonMangoldt n)
    (hC : 0 ≤ C) (hT : 1 ≤ truncationHeight X)
    (hy : truncationHeight X ^ (2 / WidthSpec.rho0 Δ) ≤ y)
    (f : ArithmeticSequence) (hf : OneBounded f) :
    (∫ t in -(truncationHeight X)..truncationHeight X,
      ‖roughPolynomial f X y (onLine σ t)‖ ^ 2) ≤
      C * ∑ n ∈ polynomialSupport (X / y) y, vonMangoldt n * (n : ℝ) ^ (1 - 2 * σ) := by
  let M := X / y
  let T := truncationHeight X
  let p := polynomialSupport M y
  let s := (initialSegment ⌊M⌋₊).filter
    (fun n : ℕ => T ^ (2 / WidthSpec.rho0 Δ) ≤ (n : ℝ))
  let a : ArithmeticSequence := fun n =>
    if n ∈ p then roughPart f y n * ((n : ℂ) ^ (-(σ : ℂ))) else 0
  have hsub : p ⊆ s := by
    intro n hn
    obtain ⟨hm, hl, _⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hm, hy.trans hl.le⟩
  have heq (t : ℝ) :
      (∑ n ∈ s, a n * (vonMangoldt n : ℂ) * archimedeanTwist (-t) n) =
        roughPolynomial f X y (onLine σ t) := by
    rw [← Finset.sum_subset hsub (fun n _ hn => by simp [a, hn])]
    change _ = ∑ n ∈ p, roughMangoldt f y n * (n : ℂ) ^ (-onLine σ t)
    apply Finset.sum_congr rfl
    intro n hn
    have hn0 := (mem_positiveUpTo.mp (Finset.mem_filter.mp hn).1).1
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
    have hnz : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
    simp only [a, ite_eq_left hn, roughMangoldt, EulerSpec.mangoldtTwist, onLine,
      archimedeanTwist, Complex.ofReal_neg]
    rw [neg_add, Complex.cpow_add _ _ hnz]
    have he : (n : ℂ) ^ (-((t : ℂ) * Complex.I)) =
        Complex.exp (-(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero hnz, ← Complex.ofReal_natCast,
        ← Complex.ofReal_log hnr.le]
      congr 1
      ring
    rw [he]
    ring
  have h := H a 0 T M hT
  change (∫ t in Icc (0 - T) (0 + T), ‖∑ n ∈ s, _‖ ^ 2) ≤
    C * ∑ n ∈ s, _ at h
  simp only [heq, zero_sub, zero_add, integral_Icc_eq_integral_Ioc] at h
  rw [intervalIntegral.integral_of_le (show -T ≤ T by linarith)]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hC)
  rw [← Finset.sum_subset hsub (fun n _ hn => by simp [a, hn])]
  apply Finset.sum_le_sum
  intro n hn
  have hn0 := (mem_positiveUpTo.mp (Finset.mem_filter.mp hn).1).1
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  simp only [a, ite_eq_left hn, norm_mul, Complex.norm_natCast_cpow_of_pos hn0, Complex.neg_re,
    Complex.ofReal_re]
  calc
    _ ≤ (n : ℝ) * (1 * (n : ℝ) ^ (-σ)) ^ 2 * vonMangoldt n := by
      gcongr
      exact roughOneBounded hf y n hn0
    _ = _ := by
      rw [one_mul, ← Real.rpow_mul_natCast hnr.le]
      norm_num only [Nat.cast_ofNat]
      rw [show -σ * (2 : ℝ) = -(2 * σ) by ring,
        show (n : ℝ) * ((n : ℝ) ^ (-(2 * σ))) = (n : ℝ) ^ (1 - 2 * σ) by
          rw [sub_eq_add_neg, Real.rpow_add hnr, Real.rpow_one]]
      ring

private theorem weighted_sum_bounds {C M d u : ℝ}
    (H : ∀ Z v : ℝ, 1 ≤ Z → |v| ≤ 1 / 2 →
      (∑ n ∈ Finset.Ioc 0 ⌊Z⌋₊, vonMangoldt n * (n : ℝ) ^ (-1 + v)) ≤
        C * max 1 (Z ^ v) * (if v = 0 then Real.log (2 * Z) else
          min (Real.log (2 * Z)) (1 / |v|)))
    (hC : 0 ≤ C) (hM : 1 ≤ M) (hd : 0 < d) (hu : 0 ≤ u) (hdu : d + u ≤ 1 / 4) :
    (∑ n ∈ Finset.Ioc 0 ⌊M⌋₊, vonMangoldt n * (n : ℝ) ^ (1 - 2 * (1 + d - u))) ≤
        (2 * C * (d + u)⁻¹) * (M ^ u) ^ 2 ∧
      (∑ n ∈ Finset.Ioc 0 ⌊M⌋₊, vonMangoldt n * (n : ℝ) ^ (1 - 2 * (1 + d + u))) ≤
        C * (d + u)⁻¹ := by
  let S := fun v : ℝ => ∑ n ∈ Finset.Ioc 0 ⌊M⌋₊, vonMangoldt n * (n : ℝ) ^ (-1 + v)
  have hS {v : ℝ} (hv : 0 < |v|) (hv' : |v| ≤ 1 / 2) :
      S v ≤ C * max 1 (M ^ v) * |v|⁻¹ := by
    refine (H M v hM hv').trans ?_
    rw [ite_eq_right (abs_pos.mp hv), ← one_div]
    gcongr
    exact min_le_right _ _
  have hneg {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1 / 2) : S (-b) ≤ C * b⁻¹ := by
    simpa only [abs_neg, abs_of_pos hb, max_eq_left
      (Real.rpow_le_one_of_one_le_of_nonpos hM (neg_nonpos.mpr hb.le)), mul_one] using
      (hS (v := -b) (by rwa [abs_neg, abs_of_pos hb]) (by rwa [abs_neg, abs_of_pos hb]))
  have hpos : 0 < d + u := by positivity
  have hK : 0 < M ^ u := Real.rpow_pos_of_pos (by linarith) _
  have hsq : (M ^ u) ^ 2 = M ^ (2 * u) := by
    rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ M)]
    norm_num [mul_comm]
  constructor
  · simp_rw [show 1 - 2 * (1 + d - u) = -1 + (2 * (u - d)) by ring]
    change S (2 * (u - d)) ≤ _
    by_cases h : u ≤ 2 * d
    · have h1 : S (2 * (u - d)) ≤ S (-2 * d) * (M ^ u) ^ 2 := by
        rw [hsq]
        dsimp only [S]
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro n hn
        have hn0 := (Finset.mem_Ioc.mp hn).1
        have hnM := (Nat.le_floor_iff' hn0.ne').mp (Finset.mem_Ioc.mp hn).2
        rw [show -1 + 2 * (u - d) = (-1 + -2 * d) + 2 * u by ring,
          Real.rpow_add (by positivity), ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hnM (by positivity))
          (mul_nonneg vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      have hinv : (-( -2 * d))⁻¹ ≤ 2 * (d + u)⁻¹ := by
        rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by linarith) hpos]
        linarith
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      calc
        S (-2 * d) ≤ C * (-( -2 * d))⁻¹ := by
          simpa only [neg_mul, neg_neg] using hneg (b := 2 * d) (by positivity) (by linarith)
        _ ≤ _ := by calc
          _ ≤ C * (2 * (d + u)⁻¹) := mul_le_mul_of_nonneg_left hinv hC
          _ = _ := by ring
    · have hv : 0 < 2 * (u - d) := by linarith
      have he := hS (v := 2 * (u - d)) (by rwa [abs_of_pos hv])
        (by rw [abs_of_pos hv]; linarith)
      rw [abs_of_pos hv, max_eq_right (Real.one_le_rpow hM hv.le)] at he
      have hinv : (2 * (u - d))⁻¹ ≤ 2 * (d + u)⁻¹ := by
        rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hv hpos]
        linarith
      refine he.trans ?_
      rw [hsq]
      calc
        _ ≤ C * M ^ (2 * u) * (2 * (d + u)⁻¹) :=
          mul_le_mul (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hM (by linarith)) hC) hinv
            (by positivity) (by positivity)
        _ = _ := by ring
  · simp_rw [show 1 - 2 * (1 + d + u) = -1 + -(2 * (d + u)) by ring]
    refine (hneg (by positivity : 0 < 2 * (d + u)) (by linarith)).trans ?_
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hpos (by linarith)) hC

theorem polynomial_product : polynomialProductStatement := by
  intro Δ hΔ hΔ'
  obtain ⟨Cm, hCm, HM⟩ := LocalUniformity.Gmean.mangoldtMeanSquare Δ hΔ hΔ'
  obtain ⟨Cw, hCw, HW⟩ := LocalUniformity.Ordinary.weightedMangoldt
  obtain ⟨Xb, Hb⟩ := Filter.eventually_atTop.mp
    (large_scales (Y := 2) hΔ (show (0 : ℝ) < 1 / 4 by norm_num))
  refine ⟨2 * Cm * Cw, max 2 Xb, by positivity, le_max_left _ _, ?_⟩
  intro X w hX hw hw' f hf _ _
  dsimp only
  intro u hu
  obtain ⟨hL, HS⟩ := Hb X ((le_max_right _ _).trans hX)
  obtain ⟨hy2, _, _, _, _, hM, _, hT, _, hd, _, _, _, hdu⟩ := HS w X hw hw' (Or.inl rfl)
  let y := splitPoint Δ X w
  let d := (Real.log X)⁻¹
  let T := truncationHeight X
  let M := X / y
  let K := M ^ u
  let p := polynomialSupport M y
  let A := fun t => ‖roughPolynomial f X y (onLine (1 + d - u) t)‖
  let B := fun t => ‖roughPolynomial f X y (onLine (1 + d + u) t)‖
  have hK : 0 < K := Real.rpow_pos_of_pos (by linarith) _
  have hy : T ^ (2 / WidthSpec.rho0 Δ) ≤ y := by
    change (Real.log X ^ (3 : ℕ)) ^ (2 / WidthSpec.rho0 Δ) ≤ _
    rw [← Real.rpow_ofNat, ← Real.rpow_mul (by linarith : 0 ≤ Real.log X),
      show (3 : ℝ) * (2 / WidthSpec.rho0 Δ) = 6 / WidthSpec.rho0 Δ by ring]
    exact le_max_right _ _
  have hsub : p ⊆ Finset.Ioc 0 ⌊M⌋₊ := by
    intro n hn
    exact Finset.mem_Ioc.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1)
  have hs (σ : ℝ) :
      (∫ t in -T..T, ‖roughPolynomial f X y (onLine σ t)‖ ^ 2) ≤
        Cm * ∑ n ∈ Finset.Ioc 0 ⌊M⌋₊, vonMangoldt n * (n : ℝ) ^ (1 - 2 * σ) :=
    (polynomial_square_bound HM hCm.le hT hy f hf).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun n _ _ => mul_nonneg vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _))) hCm.le)
  obtain ⟨hm, hp⟩ := weighted_sum_bounds HW hCw.le hM hd hu.1 (show d + u ≤ 1 / 4 by linarith [hu.2])
  have hm' : (∫ t in -T..T, A t ^ 2) ≤ Cm * ((2 * Cw * (d + u)⁻¹) * K ^ 2) :=
    (hs _).trans (mul_le_mul_of_nonneg_left hm hCm.le)
  have hp' : (∫ t in -T..T, B t ^ 2) ≤ Cm * (Cw * (d + u)⁻¹) :=
    (hs _).trans (mul_le_mul_of_nonneg_left hp hCm.le)
  have hc (σ : ℝ) : Continuous (fun t => ‖roughPolynomial f X y (onLine σ t)‖) :=
    ((continuous_polynomial f X y).comp (by unfold onLine; fun_prop)).norm
  -- Apply the quadratic bound to A / K and B at the same scale.
  have hAB : Continuous A := hc _
  have hBB : Continuous B := hc _
  have hab : -T ≤ T := by linarith
  simp only [integrationLine, reciprocalShift, one_div, norm_mul]
  change (∫ t in -T..T, A t * B t) ≤ 2 * Cm * Cw * K * (d + u)⁻¹
  calc
    _ ≤ ∫ t in -T..T, (K⁻¹ * A t ^ 2 + K * B t ^ 2) / 2 := by
      apply intervalIntegral.integral_mono_on hab
        ((hAB.mul hBB).intervalIntegrable _ _) (by
          apply Continuous.intervalIntegrable
          fun_prop)
      intro t _
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
      apply (le_of_mul_le_mul_left ?_ hK)
      rw [mul_add, ← mul_assoc K K⁻¹, mul_inv_cancel₀ hK.ne', one_mul]
      change K * (A t * B t * 2) ≤ _
      nlinarith [sq_nonneg (A t - K * B t)]
    _ = (K⁻¹ * (∫ t in -T..T, A t ^ 2) + K * (∫ t in -T..T, B t ^ 2)) / 2 := by
      have h1 : IntervalIntegrable (fun t => K⁻¹ * A t ^ 2) volume (-T) T :=
        (continuous_const.mul (hAB.pow 2)).intervalIntegrable _ _
      have h2 : IntervalIntegrable (fun t => K * B t ^ 2) volume (-T) T :=
        (continuous_const.mul (hBB.pow 2)).intervalIntegrable _ _
      rw [intervalIntegral.integral_div, intervalIntegral.integral_add h1 h2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ ≤ _ := by
      have h := add_le_add (mul_le_mul_of_nonneg_left hm' (inv_nonneg.mpr hK.le))
        (mul_le_mul_of_nonneg_left hp' hK.le)
      have he : K⁻¹ * (Cm * (2 * Cw * (d + u)⁻¹ * K ^ 2)) =
          2 * Cm * Cw * K * (d + u)⁻¹ := by field_simp
      rw [he] at h
      have hdu0 : 0 < d + u := add_pos_of_pos_of_nonneg hd hu.1
      have hn : 0 ≤ Cm * Cw * K * (d + u)⁻¹ := by positivity
      linarith


private theorem continuousOn_heightMaximum {P : Type*} [TopologicalSpace P]
    {S : Set P} {T : ℝ} (hT : 0 ≤ T) {g : P × ℝ → ℝ}
    (hg : ContinuousOn g (S ×ˢ Icc (-T) T)) :
    ContinuousOn (fun p => heightMaximum T (fun t => g (p, t))) S := by
  let clamp := fun t : ℝ => min T (max (-T) t)
  have hcl (t : ℝ) : clamp t ∈ Icc (-T) T :=
    ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩
  have hmap : Continuous (fun p : S × ℝ => ((p.1 : P), clamp p.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_const.min (continuous_const.max continuous_snd))
  have hc := hg.comp_continuous hmap (fun p => ⟨p.1.property, hcl p.2⟩)
  rw [continuousOn_iff_continuous_domRestrict]
  refine ((isCompact_Icc (a := -T) (b := T)).continuous_sSup
    (f := fun (p : S) (t : ℝ) => g (p, clamp t)) hc).congr (fun p => ?_)
  change sSup ((fun t => g ((p : P), clamp t)) '' Icc (-T) T) =
    sSup ((fun t => g ((p : P), t)) '' Icc (-T) T)
  congr 1
  exact image_congr (fun t ht => by simp [clamp, max_eq_right ht.1, min_eq_right ht.2])

private theorem le_heightMaximum {T t : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-T) T)) (ht : t ∈ Icc (-T) T) :
    g t ≤ heightMaximum T g :=
  le_csSup (isCompact_Icc.bddAbove_image hg) (mem_image_of_mem _ ht)

private theorem heightMaximum_le {T b : ℝ} {g : ℝ → ℝ} (hT : 0 ≤ T)
    (hb : ∀ t ∈ Icc (-T) T, g t ≤ b) :
    heightMaximum T g ≤ b :=
  csSup_le ((nonempty_Icc.mpr (by linarith : -T ≤ T)).image _) (by
    rintro _ ⟨t, ht, rfl⟩
    exact hb _ ht)

private theorem series_factor (f : ArithmeticSequence) (hf : OneBounded f)
    (hm : CompletelyMultiplicative f) (y : ℝ) (s : ℂ) (hs : 1 < s.re) :
    smoothSeries f y s * roughSeries f y s = EulerSpec.dirichletSeries f s := by
  have hS : LSeriesSummable (smoothPart f y) s :=
    LSeriesSummable_of_bounded_of_one_lt_re
      (fun n hn => by
        unfold smoothPart
        split
        · exact hf n (Nat.pos_of_ne_zero hn)
        · simp) hs
  have hR := summable_rough f hf y s hs
  change LSeries _ s * LSeries _ s = LSeries f s
  rw [← LSeries_convolution' hS hR]
  apply tsum_congr
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, LSeries.convolution_def]
  congr 1
  change (∑ p ∈ n.divisorsAntidiagonal, smoothPart f y p.1 * roughPart f y p.2) = f n
  rw [Nat.sum_divisorsAntidiagonal (fun a b => smoothPart f y a * roughPart f y b)]
  exact LocalUniformity.LongConvolution.factorization f hm y n (Nat.pos_of_ne_zero hn)

private theorem norm_positive_power {X : ℝ} (hX : 0 < X) (q : ℂ) :
    ‖positivePower X q‖ = X ^ q.re := by
  rw [positivePower, Complex.norm_exp, Real.rpow_def_of_pos hX]
  simp [Complex.mul_re]

private theorem shared_integrand_bound {X y α u t R : ℝ}
    (hX : 1 < X) (hd : 0 < (Real.log X)⁻¹)
    (hα : α ∈ Icc 0 (1 / 4 : ℝ)) (hu : u ∈ Icc 0 (1 / 4 : ℝ))
    (f : ArithmeticSequence) (hf : OneBounded f) (hm : CompletelyMultiplicative f)
    (V : ℂ)
    (hS : smoothSeries f y (onLine (integrationLine X + u) t) ≠ 0)
    (hR : ‖smoothSeries f y (onLine (integrationLine X - α - u) t) /
        smoothSeries f y (onLine (integrationLine X + u) t)‖ ≤ R) :
    ‖contourIntegrand f X y X α u t * V‖ ≤
      (3 * R * (X * Real.exp 1) * X ^ (-α - u)) *
        ‖EulerSpec.dirichletSeries f (onLine (integrationLine X + u) t) * V /
          onLine (integrationLine X + u) t‖ *
        ‖roughPolynomial f X y (onLine (integrationLine X - u) t) *
          roughPolynomial f X y (onLine (integrationLine X + u) t)‖ := by
  let c := integrationLine X
  let s := onLine (c + u) t
  let q := onLine (c - α - u) t
  let A := roughPolynomial f X y (onLine (c - u) t) *
    roughPolynomial f X y s
  have hc : c = 1 + (Real.log X)⁻¹ := by simp [c, integrationLine, one_div]
  have hsr : 1 < s.re := by dsimp only [s]; rw [onLine_re, hc]; linarith [hu.1]
  have hqr : (1 / 2 : ℝ) ≤ q.re := by dsimp only [q]; rw [onLine_re, hc]; linarith [hα.2, hu.2]
  have hq_norm := Complex.re_le_norm q
  have hs_norm := Complex.re_le_norm s
  have hqn : q ≠ 0 := by
    apply norm_pos_iff.mp
    linarith
  have hsn : s ≠ 0 := by
    apply norm_pos_iff.mp
    linarith
  have hs_q : s = q + ((α + 2 * u : ℝ) : ℂ) := by
    simp only [s, q, onLine, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    ring
  have hnorm : ‖s‖ ≤ 3 * ‖q‖ := calc
    ‖s‖ ≤ ‖q‖ + |α + 2 * u| := by
      simpa only [hs_q, Complex.norm_real, Real.norm_eq_abs] using
        norm_add_le q ((α + 2 * u : ℝ) : ℂ)
    _ ≤ 3 * ‖q‖ := by rw [abs_of_nonneg (by linarith [hα.1, hu.1])]; linarith [hα.2, hu.2]
  have hpow : ‖positivePower X q‖ = X * Real.exp 1 * X ^ (-α - u) := by
    have hx := zero_lt_one.trans hX
    rw [norm_positive_power hx]
    dsimp only [q]
    rw [onLine_re, hc,
      show 1 + (Real.log X)⁻¹ - α - u = (1 + (Real.log X)⁻¹) + (-α - u) by ring,
      Real.rpow_add hx, Real.rpow_add hx, Real.rpow_one]
    rw [show X ^ (Real.log X)⁻¹ = Real.exp 1 by
      rw [Real.rpow_def_of_pos hx, mul_inv_cancel₀ (Real.log_pos hX).ne']]
  have hcont : contourIntegrand f X y X α u t * V =
      (smoothSeries f y q / smoothSeries f y s) * (s / q) *
      (EulerSpec.dirichletSeries f s * V / s) * A * positivePower X q := by
    rw [← series_factor f hf hm y s hsr]
    unfold contourIntegrand
    have h₁ : onLine c t - (α : ℂ) - (u : ℂ) = q := by
      simp only [q, onLine, Complex.ofReal_sub]; ring
    have h₂ : onLine c t + (u : ℂ) = s := by
      simp only [s, onLine, Complex.ofReal_add]; ring
    have h₃ : onLine c t - (u : ℂ) = onLine (c - u) t := by
      simp only [onLine, Complex.ofReal_sub]; ring
    change smoothSeries f y (onLine c t - (α : ℂ) - (u : ℂ)) * _ * _ * _ * _ / _ * V = _
    rw [h₁, h₂, h₃]
    unfold A
    change smoothSeries f y s ≠ 0 at hS
    field_simp [hS, hqn, hsn]
  rw [hcont]
  have hn : ‖s / q‖ ≤ 3 := by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hqn)]
    exact hnorm
  change ‖smoothSeries f y q / smoothSeries f y s‖ ≤ R at hR
  have hprod := mul_le_mul hR hn (norm_nonneg _) ((norm_nonneg _).trans hR)
  calc
    _ = (‖smoothSeries f y q / smoothSeries f y s‖ * ‖s / q‖) *
        ‖EulerSpec.dirichletSeries f s * V / s‖ * ‖A‖ *
        (X * Real.exp 1 * X ^ (-α - u)) := by simp only [norm_mul, hpow]
    _ ≤ (R * 3) * ‖EulerSpec.dirichletSeries f s * V / s‖ * ‖A‖ *
        (X * Real.exp 1 * X ^ (-α - u)) := by gcongr
    _ = _ := by ring

theorem shared_upper : sharedUpperStatement := by
  intro Δ hΔ hΔ'
  obtain ⟨Ca, Xa, hCa, _, HA⟩ := polynomial_product Δ hΔ hΔ'
  obtain ⟨Cr, Xr, hCr, _, HR⟩ := LocalUniformity.CommonIntegral.common_integral Δ hΔ hΔ'
  obtain ⟨Cs, Y, _, _, HS⟩ := LocalUniformity.LongConvolution.smoothAbsolute
  obtain ⟨Xb, Hb⟩ := Filter.eventually_atTop.mp
    (large_scales (Y := Y) hΔ (show (0 : ℝ) < 1 / 4 by norm_num))
  let C := 3 * Cr * Real.exp 1 * Ca
  refine ⟨C / Real.pi, max 2 (max Xa (max Xr Xb)), by dsimp [C]; positivity, le_max_left _ _, ?_⟩
  intro X w hX hw hw' f hf hm hf1
  dsimp only
  intro V hV
  have hXa := (le_max_left Xa (max Xr Xb)).trans ((le_max_right 2 _).trans hX)
  have hXr := (le_max_left Xr Xb).trans ((le_max_right Xa _).trans ((le_max_right 2 _).trans hX))
  have hXb := (le_max_right Xr Xb).trans ((le_max_right Xa _).trans ((le_max_right 2 _).trans hX))
  obtain ⟨hL, H⟩ := Hb X hXb
  obtain ⟨hyY, hylog, hx, _, _, hM, _, hT, _, hd, _, hη, hη', _⟩ := H w X hw hw' (Or.inl rfl)
  let y := splitPoint Δ X w
  let η := shiftLimit y
  let T := truncationHeight X
  let c := integrationLine X
  let D := Icc (0 : ℝ) η ×ˢ Icc (0 : ℝ) η
  let g := fun p : (ℝ × ℝ) × ℝ =>
    contourIntegrand f X y X p.1.1 p.1.2 p.2 * V p
  let s := fun p : (ℝ × ℝ) × ℝ => onLine (c + p.1.2) p.2
  let M := fun p : ℝ × ℝ => heightMaximum T (fun t =>
    ‖EulerSpec.dirichletSeries f (s (p, t)) * V (p, t) / s (p, t)‖)
  let U := fun p : ℝ × ℝ => X ^ (-p.1) * reciprocalShift X p.2 * M p
  have hab : -T ≤ T := by linarith
  have hSR := (HR X w hXr hw hw' f hf hm hf1 X (Or.inl rfl)).2.2.2.2.2
  have hc : 1 < c := by
    have h := add_lt_add_left hd 1
    simpa [c, integrationLine, one_div] using h
  have hSA : LSeriesSummable (smoothPart f y) ((c - 2 * η : ℝ) : ℂ) :=
    (HS y hyY f hf _ (by rw [Complex.ofReal_re]; linarith)).1.of_norm
  have hRA := summable_rough f hf y (c : ℂ) (by rwa [Complex.ofReal_re])
  have hg : ContinuousOn g (D ×ˢ Icc (-T) T) :=
    (continuousOn_contour f X y X hSA hRA (by linarith)).mul hV
  have hsc : Continuous s := by unfold s onLine; fun_prop
  have hsr (p : (ℝ × ℝ) × ℝ) (hp : p ∈ D ×ˢ Icc (-T) T) : c ≤ (s p).re := by
    dsimp only [s]
    rw [onLine_re]
    exact le_add_of_nonneg_right hp.1.2.1
  have hfA : LSeriesSummable f (c : ℂ) :=
    LSeriesSummable_of_bounded_of_one_lt_re (fun n hn => hf n (Nat.pos_of_ne_zero hn))
      (by rwa [Complex.ofReal_re])
  have hF : ContinuousOn (fun p => ‖EulerSpec.dirichletSeries f (s p) * V p / s p‖)
      (D ×ˢ Icc (-T) T) := by
    refine (((continuousOn_series f c hfA).comp hsc.continuousOn hsr).mul hV
      |>.div hsc.continuousOn ?_).norm
    intro p hp he
    have hh := hsr p hp
    rw [he, Complex.zero_re] at hh
    linarith
  have hMc : ContinuousOn M D :=
    continuousOn_heightMaximum (by linarith) hF
  have hUc : ContinuousOn U D := by
    apply ContinuousOn.mul _ hMc
    apply ContinuousOn.mul
    · exact (continuous_const.rpow (continuous_fst.neg) (fun _ => Or.inl (by linarith))).continuousOn
    · unfold reciprocalShift
      exact (continuous_const.add continuous_snd).continuousOn.inv₀ (fun p hp =>
        (add_pos_of_pos_of_nonneg (by simpa [one_div] using hd) hp.2.1).ne')
  have hB (p : ℝ × ℝ) (hp : p ∈ D) :
      ‖∫ t in -T..T, g (p, t)‖ ≤ X * C * U p := by
    let P := fun t => ‖roughPolynomial f X y (onLine (c - p.2) t) *
      roughPolynomial f X y (onLine (c + p.2) t)‖
    let k := (3 * Cr * (X * Real.exp 1) * X ^ (-p.1 - p.2)) * M p
    have hslice : ContinuousOn (fun t => g (p, t)) (Icc (-T) T) :=
      hg.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨hp, ht⟩)
    have hFslice : ContinuousOn (fun t => ‖EulerSpec.dirichletSeries f (s (p, t)) *
        V (p, t) / s (p, t)‖) (Icc (-T) T) :=
      hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨hp, ht⟩)
    have hm0 : 0 ≤ M p := (norm_nonneg _).trans
      (le_heightMaximum hFslice (t := 0) ⟨by linarith, by linarith⟩)
    have hPc : Continuous P := by
      dsimp [P]
      apply Continuous.norm
      apply Continuous.mul <;> exact (continuous_polynomial f X y).comp (by unfold onLine; fun_prop)
    have hpa := HA X w hXa hw hw' f hf hm hf1 p.2 hp.2
    have hk : 0 ≤ k := by dsimp [k]; positivity
    have hy : 1 ≤ y := by
      have hp : 0 < y := (zero_lt_one.trans_le hw).trans_le (le_max_left _ _)
      by_contra! h
      have hh := Real.log_nonpos hp.le h.le
      linarith
    calc
      _ ≤ ∫ t in -T..T, ‖g (p, t)‖ := intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ ∫ t in -T..T, k * P t := by
        apply intervalIntegral.integral_mono_on hab
          (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hab]; exact hslice.norm))
          ((continuous_const.mul hPc).intervalIntegrable _ _)
        intro t ht
        obtain ⟨hn, hh⟩ := hSR p.1 p.2 t hp.1 hp.2
        refine (shared_integrand_bound hx hd ⟨hp.1.1, hp.1.2.trans hη'⟩
          ⟨hp.2.1, hp.2.2.trans hη'⟩ f hf hm (V (p, t)) hn hh).trans ?_
        let z := 3 * Cr * (X * Real.exp 1) * X ^ (-p.1 - p.2)
        change z * ‖EulerSpec.dirichletSeries f (s (p, t)) * V (p, t) / s (p, t)‖ * P t ≤
          z * M p * P t
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_heightMaximum hFslice ht) (by dsimp [z]; positivity))
          (norm_nonneg _)
      _ = k * ∫ t in -T..T, P t := intervalIntegral.integral_const_mul k P
      _ ≤ k * (Ca * (X / y) ^ p.2 * reciprocalShift X p.2) :=
        mul_le_mul_of_nonneg_left hpa hk
      _ ≤ X * C * U p := by
        have hx0 := zero_lt_one.trans hx
        have hpow : X ^ (-p.1 - p.2) * (X / y) ^ p.2 ≤ X ^ (-p.1) := by
          rw [sub_eq_add_neg, Real.rpow_add hx0, Real.div_rpow hx0.le (by linarith),
            Real.rpow_neg hx0.le (p.2)]
          have hh : (X ^ p.2)⁻¹ * (X ^ p.2 / y ^ p.2) = (y ^ p.2)⁻¹ := by
            rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hx0 _).ne', one_mul]
          rw [mul_assoc, hh]
          exact mul_le_of_le_one_right (Real.rpow_nonneg hx0.le _)
            (inv_le_one_of_one_le₀ (Real.one_le_rpow hy hp.2.1))
        have hrec : 0 ≤ reciprocalShift X p.2 :=
          inv_nonneg.mpr (add_nonneg (by simpa only [one_div] using hd.le : 0 ≤ 1 / Real.log X) hp.2.1)
        dsimp only [k, C, U]
        calc
          _ = (3 * Cr * X * Real.exp 1 * M p * Ca * reciprocalShift X p.2) *
              (X ^ (-p.1 - p.2) * (X / y) ^ p.2) := by ring
          _ ≤ _ := (mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq (by ring)
  have hgc := continuousOn_integral_prod hab hg
  have hI := (norm_integral₂_le hη.le hgc).trans
    (integral₂_mono hη.le hgc.norm (continuousOn_const.mul hUc) hB)
  change ‖(∫ α in (0 : ℝ)..η, ∫ u in (0 : ℝ)..η, ∫ t in -T..T, g ((α,u),t)) /
    ((Real.pi : ℂ) * (X : ℂ))‖ ≤ (C / Real.pi) * (∫ α in (0 : ℝ)..η, ∫ u in (0 : ℝ)..η, U (α,u))
  rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    Real.norm_of_nonneg (by linarith : 0 ≤ X), div_le_iff₀ (by positivity)]
  change ‖(∫ α in (0 : ℝ)..η, ∫ u in (0 : ℝ)..η, ∫ t in -T..T, g ((α,u),t))‖ ≤
    (∫ α in (0 : ℝ)..η, ∫ u in (0 : ℝ)..η, (X * C) * U (α,u)) at hI
  simp_rw [intervalIntegral.integral_const_mul] at hI
  refine hI.trans_eq ?_
  field_simp

private def seriesMaximum (f : ArithmeticSequence) (T σ : ℝ) : ℝ :=
  heightMaximum T (fun t =>
    ‖EulerSpec.dirichletSeries f (onLine (1 + σ) t) / onLine (1 + σ) t‖)

private theorem continuousOn_seriesMaximum {d T : ℝ} (hd : 0 < d) (hT : 0 ≤ T)
    (f : ArithmeticSequence) (hf : OneBounded f) :
    ContinuousOn (seriesMaximum f T) (Ici d) := by
  let s := fun p : ℝ × ℝ => onLine (1 + p.1) p.2
  have hsc : Continuous s := by unfold s onLine; fun_prop
  have hs (p : ℝ × ℝ) (hp : p ∈ Ici d ×ˢ Icc (-T) T) : 1 + d ≤ (s p).re := by
    dsimp only [s]
    rw [onLine_re]
    exact add_le_add (le_refl _) (show d ≤ p.1 from hp.1)
  have hsum : LSeriesSummable f ((1 + d : ℝ) : ℂ) :=
    LSeriesSummable_of_bounded_of_one_lt_re (fun n hn => hf n (Nat.pos_of_ne_zero hn))
      (by rw [Complex.ofReal_re]; linarith)
  change ContinuousOn (fun σ => heightMaximum T
    (fun t => ‖EulerSpec.dirichletSeries f (s (σ, t)) / s (σ, t)‖)) (Ici d)
  apply continuousOn_heightMaximum hT (g := fun p => ‖EulerSpec.dirichletSeries f (s p) / s p‖)
  refine (((continuousOn_series f (1 + d) hsum).comp hsc.continuousOn hs).div
    hsc.continuousOn ?_).norm
  intro p hp he
  have hh := hs p hp
  rw [he, Complex.zero_re] at hh
  linarith

private theorem seriesMaximum_nonneg (f : ArithmeticSequence) (hf : OneBounded f)
    {T σ : ℝ} (hT : 0 ≤ T) (hσ : 0 < σ) : 0 ≤ seriesMaximum f T σ := by
  let s := fun t => onLine (1 + σ) t
  have hs : Continuous s := by unfold s onLine; fun_prop
  have hsum : LSeriesSummable f ((1 + σ : ℝ) : ℂ) :=
    LSeriesSummable_of_bounded_of_one_lt_re (fun n hn => hf n (Nat.pos_of_ne_zero hn))
      (by rw [Complex.ofReal_re]; linarith)
  have hc : ContinuousOn (fun t => ‖EulerSpec.dirichletSeries f (s t) / s t‖) (Icc (-T) T) := by
    refine (((continuousOn_series f (1 + σ) hsum).comp hs.continuousOn
      (fun t _ => by change 1 + σ ≤ (s t).re; simp [s, onLine_re])).div hs.continuousOn
      (fun t _ he => ?_)).norm
    have hz := congrArg Complex.re he
    simp only [s, onLine_re, Complex.zero_re] at hz
    linarith
  exact (norm_nonneg _).trans (le_heightMaximum hc (t := 0) ⟨by linarith, hT⟩)

private theorem dirichlet_norm_le {σ t : ℝ} (hσ : 0 < σ)
    (f : ArithmeticSequence) (hf : OneBounded f)
    (hζ : σ * (∑' n : ℕ, 1 / (n : ℝ) ^ (1 + σ)) ≤ 2) :
    ‖EulerSpec.dirichletSeries f (onLine (1 + σ) t)‖ ≤ 2 / σ := by
  let s := onLine (1 + σ) t
  have hbound (n : ℕ) : ‖LSeries.term f s n‖ ≤ 1 / (n : ℝ) ^ (1 + σ) := by
    rw [LSeries.norm_term_eq]
    dsimp only [s]
    rw [onLine_re]
    split
    · positivity
    next hn =>
      exact div_le_div_of_nonneg_right (hf n (Nat.pos_of_ne_zero hn))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hp := Real.summable_one_div_nat_rpow.mpr (show 1 < 1 + σ by linarith)
  have hs := hp.of_nonneg_of_le (fun _ => norm_nonneg _) hbound
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hbound hp).trans ?_)
  rw [le_div_iff₀ hσ, mul_comm]
  exact hζ

private theorem seriesMaximum_height_le {L T σ : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
    (hσ : 0 < σ) (f : ArithmeticSequence) (hf : OneBounded f)
    (hζ : σ * (∑' n : ℕ, 1 / (n : ℝ) ^ (1 + σ)) ≤ 2) :
    seriesMaximum f T σ ≤ seriesMaximum f L σ + 2 / (L * σ) := by
  apply heightMaximum_le hT
  intro t _
  let s := onLine (1 + σ) t
  by_cases ht : t ∈ Icc (-L) L
  · have hs : Continuous (fun t => onLine (1 + σ) t) := by unfold onLine; fun_prop
    have hsum : LSeriesSummable f ((1 + σ : ℝ) : ℂ) :=
      LSeriesSummable_of_bounded_of_one_lt_re (fun n hn => hf n (Nat.pos_of_ne_zero hn))
        (by rw [Complex.ofReal_re]; linarith)
    have hc : ContinuousOn (fun t => ‖EulerSpec.dirichletSeries f (onLine (1 + σ) t) /
        onLine (1 + σ) t‖) (Icc (-L) L) := by
      refine (((continuousOn_series f (1 + σ) hsum).comp hs.continuousOn
        (fun t _ => by change 1 + σ ≤ (onLine (1 + σ) t).re; rw [onLine_re])).div hs.continuousOn (fun t _ he => ?_)).norm
      have hz := congrArg Complex.re he
      simp only [onLine_re, Complex.zero_re] at hz
      linarith
    exact (le_heightMaximum hc ht).trans (le_add_of_nonneg_right (by positivity))
  · have habs : L ≤ |t| := by
      change ¬ (-L ≤ t ∧ t ≤ L) at ht
      rw [← abs_le] at ht
      exact (lt_of_not_ge ht).le
    have hn : L ≤ ‖s‖ := habs.trans (by simpa [s, onLine] using Complex.abs_im_le_norm s)
    calc
      _ ≤ (2 / σ) / L := by
        rw [norm_div]
        exact (div_le_div_of_nonneg_right (dirichlet_norm_le hσ f hf hζ)
          (by linarith)).trans (div_le_div_of_nonneg_left (by positivity) hL hn)
      _ ≤ _ := by
        rw [div_div, mul_comm σ L]
        exact le_add_of_nonneg_left (seriesMaximum_nonneg f hf hL.le hσ)

private theorem integral_height_le {L η T ε : ℝ} (hL : 1 ≤ L) (hη : 0 ≤ η)
    (hT : 0 ≤ T) (hsmall : L⁻¹ + η < ε) (hbig : L⁻¹ + η ≤ 1)
    (hζ : ∀ σ : ℝ, 1 < σ → σ < 1 + ε →
      (σ - 1) * (∑' n : ℕ, 1 / (n : ℝ) ^ σ) ≤ 2)
    (f : ArithmeticSequence) (hf : OneBounded f) :
    (∫ u in (0 : ℝ)..η, (L⁻¹ + u)⁻¹ * seriesMaximum f T (L⁻¹ + u)) ≤
      (∫ σ in L⁻¹..(1 : ℝ), seriesMaximum f L σ / σ) + 2 := by
  let d := L⁻¹
  have hd : 0 < d := by dsimp [d]; positivity
  have hb : d ≤ d + η := by linarith
  let G := fun σ => seriesMaximum f L σ / σ
  let E := fun σ : ℝ => (2 / L) * σ ^ (-2 : ℝ)
  have hG : ContinuousOn G (Ici d) := by
    exact (continuousOn_seriesMaximum hd (by linarith) f hf).div continuous_id.continuousOn
      (fun x hx => (hd.trans_le hx).ne')
  have hE : ContinuousOn E (Ici d) :=
    continuousOn_const.mul (continuousOn_id.rpow_const (fun x hx => Or.inl (hd.trans_le hx).ne'))
  have hGt : ContinuousOn (fun σ => σ⁻¹ * seriesMaximum f T σ) (Ici d) :=
    (continuousOn_id.inv₀ (fun x hx => (hd.trans_le hx).ne')).mul
      (continuousOn_seriesMaximum hd hT f hf)
  have hslice {g : ℝ → ℝ} (hg : ContinuousOn g (Ici d)) {a b : ℝ}
      (ha : d ≤ a) (hab : a ≤ b) : IntervalIntegrable g volume a b :=
    (hg.mono (by rw [uIcc_of_le hab]; exact fun _ hx => ha.trans hx.1)).intervalIntegrable
  have hEint : (∫ σ in d..(d + η), E σ) ≤ 2 := by
    have he : (0 : ℝ) ∉ uIcc d (d + η) := by rw [uIcc_of_le hb]; exact fun h => hd.not_ge h.1
    dsimp [E]
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inr ⟨by norm_num, he⟩)]
    norm_num only [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one, div_neg, div_one]
    have hh : 2 / L * -((d + η)⁻¹ - d⁻¹) ≤ 2 / L * d⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have : 0 ≤ (d + η)⁻¹ := by positivity
      linarith
    exact hh.trans_eq (by simp only [d, inv_inv, div_mul_cancel₀ _ (by positivity : L ≠ 0)])
  change (∫ u in (0 : ℝ)..η, (d + u)⁻¹ * seriesMaximum f T (d + u)) ≤ _
  rw [intervalIntegral.integral_comp_add_left (fun σ => σ⁻¹ * seriesMaximum f T σ) d, add_zero]
  calc
    _ ≤ ∫ σ in d..(d + η), G σ + E σ := by
      apply intervalIntegral.integral_mono_on hb (hslice hGt le_rfl hb)
        (hslice (hG.add hE) le_rfl hb)
      intro σ hσ
      have hσ0 : 0 < σ := hd.trans_le hσ.1
      have h := hζ (1 + σ) (by linarith) (by linarith [hσ.2])
      rw [add_sub_cancel_left] at h
      have hm := mul_le_mul_of_nonneg_left
        (seriesMaximum_height_le (show 0 < L by linarith) hT hσ0 f hf h) (inv_nonneg.mpr hσ0.le)
      refine hm.trans_eq ?_
      dsimp [G, E]
      rw [Real.rpow_neg hσ0.le, Real.rpow_ofNat]
      field_simp [hσ0.ne', show L ≠ 0 by positivity]
    _ = (∫ σ in d..(d + η), G σ) + ∫ σ in d..(d + η), E σ :=
      intervalIntegral.integral_add (hslice hG le_rfl hb) (hslice hE le_rfl hb)
    _ ≤ _ := add_le_add
      (intervalIntegral.integral_mono_interval le_rfl hb hbig
        (ae_restrict_mem measurableSet_Ioc |>.mono (fun σ hσ => div_nonneg
          (seriesMaximum_nonneg f hf (by linarith) (hd.trans_le hσ.1.le)) (hd.trans_le hσ.1.le).le))
        (hslice hG le_rfl (hb.trans hbig))) hEint

theorem halasz_bound : halaszBoundStatement := by
  let Δ := WidthSpec.delta
  have hΔ : 0 < Δ := by norm_num [Δ, WidthSpec.delta]
  obtain ⟨A, Xa, hA, _, HA⟩ := shared_upper Δ hΔ le_rfl
  obtain ⟨R, Xr, hR, _, HR⟩ := LocalUniformity.CommonIntegral.common_integral Δ hΔ le_rfl
  obtain ⟨ε, hε, Hζ⟩ := zeta_near_one
  obtain ⟨Xb, Hb⟩ := Filter.eventually_atTop.mp
    (large_scales (Y := 2) hΔ (lt_min (show (0 : ℝ) < 1 by norm_num) hε))
  let e := 6 / WidthSpec.rho0 Δ
  have hρ : 0 < WidthSpec.rho0 Δ := lt_min (by linarith) (by norm_num)
  have he : 0 < e := by dsimp [e]; positivity
  let C := 3 * A + R * e
  refine ⟨C, max 2 (max Xa (max Xr (max Xb (Real.exp (Real.exp 1))))),
    by dsimp [C]; positivity, le_max_left _ _, ?_⟩
  intro X hX f hf hm hf1
  have hXa := (le_max_left Xa _).trans ((le_max_right 2 _).trans hX)
  have hXr := (le_max_left Xr _).trans ((le_max_right Xa _).trans ((le_max_right 2 _).trans hX))
  have hXb' : max Xb (Real.exp (Real.exp 1)) ≤ X :=
    (le_max_right Xr _).trans ((le_max_right Xa _).trans ((le_max_right 2 _).trans hX))
  have hXb := (le_max_left Xb _).trans hXb'
  have hXX := (le_max_right Xb (Real.exp (Real.exp 1))).trans hXb' 
  let L := Real.log X
  let d := L⁻¹
  let y := splitPoint Δ X 1
  let η := shiftLimit y
  let T := truncationHeight X
  have hw : (1 : ℝ) ≤ X ^ (1 / 3 : ℝ) := Real.one_le_rpow
    ((by norm_num : (1 : ℝ) ≤ 2).trans ((le_max_left 2 _).trans hX)) (by norm_num)
  obtain ⟨hL, H⟩ := Hb X hXb
  obtain ⟨_, _, hx, _, _, _, _, hT, _, hd, _, hη, _, hsmall⟩ := H 1 X le_rfl hw (Or.inl rfl)
  have hlogL : 1 ≤ Real.log L := by
    have hl := Real.log_le_log (Real.exp_pos _) hXX
    rw [Real.log_exp] at hl
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hl
  have hlogy : Real.log y = e * Real.log L := by
    change Real.log (max 1 (L ^ e)) = _
    rw [max_eq_right (Real.one_le_rpow hL he.le), Real.log_rpow (by linarith)]
  let J := ∫ σ in d..(1 : ℝ), seriesMaximum f L σ / σ
  let I := ∫ u in (0 : ℝ)..η, (d + u)⁻¹ * seriesMaximum f T (d + u)
  have hI : I ≤ J + 2 :=
    integral_height_le hL hη.le (by linarith) (hsmall.trans_le (min_le_right _ _))
      (hsmall.le.trans (min_le_left _ _)) Hζ f hf
  have hIc : 0 ≤ I := intervalIntegral.integral_nonneg hη.le (fun u hu =>
    mul_nonneg (inv_nonneg.mpr (add_nonneg hd.le hu.1))
      (seriesMaximum_nonneg f hf (by linarith) (add_pos_of_pos_of_nonneg hd hu.1)))
  have hJ : 0 ≤ J := intervalIntegral.integral_nonneg
    ((le_add_of_nonneg_right hη.le).trans (hsmall.le.trans (min_le_left _ _)))
    (fun σ hσ => div_nonneg (seriesMaximum_nonneg f hf (by linarith) (hd.trans_le hσ.1))
      (hd.trans_le hσ.1).le)
  have hnorm := HA X 1 hXa le_rfl hw f hf hm hf1 (fun _ => 1) continuousOn_const
  have hconvert : multiplierIntegral f X y (fun _ => 1) = verticalIntegral f X y X / (X : ℂ) := by
    simp only [multiplierIntegral, verticalIntegral, mul_one, div_div]
  rw [hconvert] at hnorm
  have hbound : ‖verticalIntegral f X y X‖ / X ≤ A * (d * (J + 2)) := by
    have heq : (∫ α in (0 : ℝ)..η, ∫ u in (0 : ℝ)..η,
        X ^ (-α) * reciprocalShift X u *
          heightMaximum T (fun t =>
            ‖EulerSpec.dirichletSeries f (onLine (integrationLine X + u) t) * 1 /
              onLine (integrationLine X + u) t‖)) =
        (∫ α in (0 : ℝ)..η, X ^ (-α)) * I := by
      simp only [integrationLine, reciprocalShift, one_div, mul_one, add_assoc]
      change (∫ α in (0 : ℝ)..η, ∫ u in (0 : ℝ)..η,
        X ^ (-α) * (d + u)⁻¹ * seriesMaximum f T (d + u)) = _
      simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
      change (∫ α in (0 : ℝ)..η, X ^ (-α) * I) = _
      exact intervalIntegral.integral_mul_const I (fun α : ℝ => X ^ (-α))
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ X), heq] at hnorm
    exact hnorm.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (by simpa [d, L, one_div] using integral_decaying_power (η := η) hx)
        hI hIc hd.le) hA.le)
  have herr := (HR X 1 hXr le_rfl hw f hf hm hf1 X (Or.inl rfl)).1
  have ht := norm_add_le ((∑ n ∈ positiveUpTo X, f n) - verticalIntegral f X y X)
    (verticalIntegral f X y X)
  rw [sub_add_cancel] at ht
  have hx0 := zero_lt_one.trans hx
  dsimp only
  simp only [one_div]
  change ‖∑ n ∈ positiveUpTo X, f n‖ / X ≤ C * (d * J + Real.log L / L)
  calc
    _ ≤ ‖verticalIntegral f X y X‖ / X + (R * (X * Real.log y / L)) / X := by
      rw [← add_div, add_comm]
      exact div_le_div_of_nonneg_right (ht.trans (add_le_add herr (le_refl _))) hx0.le
    _ ≤ A * (d * (J + 2)) + (R * (X * Real.log y / L)) / X :=
      add_le_add hbound (le_refl _)
    _ ≤ _ := by
      rw [hlogy]
      have herr' : (R * (X * (e * Real.log L) / L)) / X = R * e * (Real.log L / L) := by
        field_simp [hx0.ne']
      rw [herr']
      have hh : d ≤ Real.log L / L := by
        dsimp only [d]
        rw [← one_div]
        exact div_le_div_of_nonneg_right hlogL (by linarith)
      have hp : 0 ≤ d * J := mul_nonneg hd.le hJ
      have hq : 0 ≤ Real.log L / L := hd.le.trans hh
      dsimp only [C]
      nlinarith [mul_le_mul_of_nonneg_left hh hA.le, mul_nonneg hA.le hp,
        mul_nonneg hA.le hq, mul_nonneg (mul_nonneg hR.le he.le) hp]

end

end LocalUniformity.Ghal
