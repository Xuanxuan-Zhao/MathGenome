import MathGenome.Internal.HarmonicAnalysis01.AN06.Geometry.Cubes
import MathGenome.Internal.HarmonicAnalysis01.AN06.Maximal.Balls
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Maximal.Comparison

/-! Comparisons of ball and cube Hardy–Littlewood maximal functions. -/

open MeasureTheory Metric Filter Set
open scoped ENNReal Topology

namespace AN06.Maximal

noncomputable section

open Geometry

universe v

variable {d : ℕ} {F : Type v} [NormedAddCommGroup F]

abbrev centeredCubeMaximal : Specs.AN06.Maximal.centeredCubeMaximalType :=
  @Specs.AN06.Maximal.centeredCubeMaximal

private theorem ballAverage_le_centered (f : Fourier.Euclidean d → F)
    (x : Fourier.Euclidean d) {r : ℝ} (hr : 0 < r) :
    ballAverage f x r ≤ centeredBallMaximal f x :=
  le_iSup_of_le r (le_iSup_of_le hr le_rfl)

private theorem ballAverage_le_uncentered (f : Fourier.Euclidean d → F)
    {x c : Fourier.Euclidean d} {r : ℝ} (hr : 0 < r) (hx : x ∈ ball c r) :
    ballAverage f c r ≤ uncenteredBallMaximal f x :=
  le_iSup_of_le c (le_iSup_of_le r (le_iSup_of_le hr (le_iSup_of_le hx le_rfl)))

theorem centeredBallMaximal_le_uncentered (f : Fourier.Euclidean d → F)
    (x : Fourier.Euclidean d) : centeredBallMaximal f x ≤ uncenteredBallMaximal f x := by
  exact iSup₂_le fun _ hr => ballAverage_le_uncentered f hr (mem_ball_self hr)

private theorem average_le_of_subset {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s t : Set X} {K : ℝ≥0∞} (g : X → ℝ≥0∞) (hst : s ⊆ t)
    (hs₀ : μ s ≠ 0) (hsTop : μ s ≠ ∞) (ht₀ : μ t ≠ 0) (htTop : μ t ≠ ∞)
    (hvol : μ t = K * μ s) :
    (∫⁻ y in s, g y ∂μ) / μ s ≤ K * ((∫⁻ y in t, g y ∂μ) / μ t) := by
  apply (ENNReal.div_le_iff hs₀ hsTop).2
  let N := ∫⁻ y in t, g y ∂μ
  have hcancel : (K * (N / μ t)) * μ s = N := by
    calc
      _ = (N / μ t) * (K * μ s) := by ac_rfl
      _ = N := by rw [← hvol, ENNReal.div_mul_cancel ht₀ htTop]
  rw [hcancel]
  exact lintegral_mono_set hst

private theorem volume_ball_mul (x c : Fourier.Euclidean d) {a r : ℝ} (ha : 0 < a) :
    volume (ball x (a * r)) = ENNReal.ofReal a ^ d * volume (ball c r) := by
  rw [Measure.addHaar_ball_mul_of_pos volume x ha r, finrank_euclideanSpace,
    Fintype.card_fin, ENNReal.ofReal_pow ha.le, Measure.addHaar_ball_center volume c]

private theorem volume_ball_eq (x : Fourier.Euclidean d) {r : ℝ} (hr : 0 < r) :
    volume (ball x r) = ENNReal.ofReal r ^ d * volume (ball (0 : Fourier.Euclidean d) 1) := by
  simpa only [mul_one] using volume_ball_mul x 0 (r := 1) hr

theorem uncenteredBallMaximal_le_centered (f : Fourier.Euclidean d → F)
    (x : Fourier.Euclidean d) :
    uncenteredBallMaximal f x ≤ (2 : ℝ≥0∞) ^ d * centeredBallMaximal f x := by
  refine iSup_le fun c => iSup_le fun r => iSup_le fun hr => iSup_le fun hx => ?_
  have h2r : 0 < 2 * r := by positivity
  have hsub : ball c r ⊆ ball x (2 * r) := by
    apply ball_subset_ball'
    have := mem_ball.mp hx
    rw [dist_comm]
    linarith
  have hvol : volume (ball x (2 * r)) = (2 : ℝ≥0∞) ^ d * volume (ball c r) := by
    simpa using volume_ball_mul x c (a := 2) (r := r) (by norm_num)
  apply le_trans (b := (2 : ℝ≥0∞) ^ d * ballAverage f x (2 * r))
  · exact average_le_of_subset (fun y => ‖f y‖ₑ) hsub
      (measure_ball_pos volume c hr).ne' measure_ball_lt_top.ne
      (measure_ball_pos volume x h2r).ne' measure_ball_lt_top.ne hvol
  · exact mul_le_mul_right (ballAverage_le_centered f x h2r) _

theorem centeredCubeMaximal_le_uncentered (f : Fourier.Euclidean d → ℂ)
    (x : Fourier.Euclidean d) : centeredCubeMaximal f x ≤ cubeMaximal f x := by
  refine iSup_le fun ℓ => le_iSup_of_le (x, ℓ) (le_iSup_of_le ?_ le_rfl)
  exact fun i => by simp [(div_nonneg ℓ.property.le (by norm_num : (0 : ℝ) ≤ 2))]

private theorem volume_cube (Q : Cube d) :
    volume (cubeSet Q) = ENNReal.ofReal (Q.2 : ℝ) ^ d := by
  let lower : Fin d → ℝ := fun i => Q.1 i - (Q.2 : ℝ) / 2
  let upper : Fin d → ℝ := fun i => Q.1 i + (Q.2 : ℝ) / 2
  have hbox : cubeSet Q = (fun y : Fourier.Euclidean d => fun i : Fin d => y i) ⁻¹'
      Icc lower upper := by
    ext y
    change (∀ i, |y i - Q.1 i| ≤ (Q.2 : ℝ) / 2) ↔
      (∀ i, lower i ≤ y i) ∧ (∀ i, y i ≤ upper i)
    simp only [abs_le, lower, upper]
    constructor
    · intro h
      exact ⟨fun i => by linarith [(h i).1], fun i => by linarith [(h i).2]⟩
    · rintro ⟨h₁, h₂⟩ i
      exact ⟨by linarith [h₁ i], by linarith [h₂ i]⟩
  rw [hbox, (Fourier.coordinates_measurePreserving d).measure_preimage
    measurableSet_Icc.nullMeasurableSet, ← volume_pi, Real.volume_Icc_pi]
  have hside (i : Fin d) : upper i - lower i = (Q.2 : ℝ) := by dsimp [upper, lower]; ring
  simp only [hside, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem cube_volume_pos (Q : Cube d) : 0 < volume (cubeSet Q) := by
  rw [volume_cube]
  exact ENNReal.pow_pos (ENNReal.ofReal_pos.mpr Q.2.property) _

private theorem cube_volume_lt_top (Q : Cube d) : volume (cubeSet Q) < ∞ := by
  rw [volume_cube]
  exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top

private theorem ball_subset_centeredCube {x c : Fourier.Euclidean d} {r : ℝ} (hr : 0 < r)
    (hx : x ∈ ball c r) :
    ball c r ⊆ cubeSet (x, ⟨4 * r, by positivity⟩) := by
  intro y hy i
  have hdist : dist y x < 2 * r := by
    have := mem_ball.mp hy
    have := mem_ball.mp hx
    linarith [dist_triangle_right y x c]
  have hcoord : |y i - x i| ≤ dist y x := by
    simpa only [dist_eq_norm, Real.norm_eq_abs, PiLp.sub_apply] using
      (PiLp.norm_apply_le (y - x) i)
  change |y i - x i| ≤ (4 * r) / 2
  linarith

private theorem cube_subset_centeredBall (Q : Cube d) {x : Fourier.Euclidean d}
    (hx : x ∈ cubeSet Q) :
    cubeSet Q ⊆ ball x ((Real.sqrt (d : ℝ) + 1) * (Q.2 : ℝ)) := by
  intro y hy
  have hcoord (i : Fin d) : |(y - x) i| ≤ (Q.2 : ℝ) := by
    have h₁ := hy i
    have h₂ := hx i
    change |y i - Q.1 i| ≤ (Q.2 : ℝ) / 2 at h₁
    change |x i - Q.1 i| ≤ (Q.2 : ℝ) / 2 at h₂
    rw [PiLp.sub_apply, show y i - x i = (y i - Q.1 i) - (x i - Q.1 i) by ring]
    linarith [abs_sub (y i - Q.1 i) (x i - Q.1 i)]
  have hsum : ∑ i : Fin d, ((y - x) i) ^ 2 ≤ (d : ℝ) * (Q.2 : ℝ) ^ 2 := by
    calc
      _ ≤ ∑ _i : Fin d, (Q.2 : ℝ) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) _
      _ = _ := by simp
  have hdist : dist y x ≤ Real.sqrt (d : ℝ) * (Q.2 : ℝ) := by
    rw [dist_eq_norm, Fourier.norm_eq_sqrt_sum]
    calc
      _ ≤ Real.sqrt ((d : ℝ) * (Q.2 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = _ := by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq Q.2.property.le]
  exact mem_ball.mpr (hdist.trans_lt (by nlinarith [Q.2.property]))

theorem ball_cube_maximal_comparison : Specs.AN06.Maximal.ballCubeMaximalComparisonType := by
  intro d _
  let V := volume (ball (0 : Fourier.Euclidean d) 1)
  have hV₀ : V ≠ 0 := (measure_ball_pos volume _ zero_lt_one).ne'
  have hVTop : V ≠ ∞ := measure_ball_lt_top.ne
  let A : ℝ≥0∞ := 4 ^ d / V
  let k : ℝ := Real.sqrt (d : ℝ) + 1
  let B : ℝ≥0∞ := ENNReal.ofReal k ^ d * V
  have hk : 0 < k := by dsimp [k]; positivity
  refine ⟨A, B, ENNReal.div_pos (by positivity) hVTop, ENNReal.div_lt_top (by finiteness) hV₀,
    ENNReal.mul_pos (ENNReal.pow_pos (ENNReal.ofReal_pos.mpr hk) _).ne' hV₀,
    ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hVTop.lt_top, ?_⟩
  intro f x
  change uncenteredBallMaximal f x ≤ A * centeredCubeMaximal f x ∧
    cubeMaximal f x ≤ B * centeredBallMaximal f x
  constructor
  · refine iSup_le fun c => iSup_le fun r => iSup_le fun hr => iSup_le fun hx => ?_
    let ℓ : {ℓ : ℝ // 0 < ℓ} := ⟨4 * r, by positivity⟩
    let Q : Cube d := (x, ℓ)
    have hvol : volume (cubeSet Q) = A * volume (ball c r) := by
      rw [volume_cube, volume_ball_eq c hr]
      change ENNReal.ofReal (4 * r) ^ d = (4 ^ d / V) * (ENNReal.ofReal r ^ d * V)
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), mul_pow, div_eq_mul_inv]
      have hfour : ENNReal.ofReal 4 = 4 := by norm_num
      rw [hfour]
      symm
      calc
        _ = (4 ^ d * ENNReal.ofReal r ^ d) * (V⁻¹ * V) := by ac_rfl
        _ = _ := by rw [ENNReal.inv_mul_cancel hV₀ hVTop, mul_one]
    have havg : ballAverage f c r ≤ A * absAverage f Q :=
      average_le_of_subset (fun y => ‖f y‖ₑ) (ball_subset_centeredCube hr hx)
        (measure_ball_pos volume c hr).ne' measure_ball_lt_top.ne
        (cube_volume_pos Q).ne' (cube_volume_lt_top Q).ne hvol
    exact havg.trans (mul_le_mul_right (le_iSup (fun ℓ => absAverage f (x, ℓ)) ℓ) _)
  · refine iSup_le fun Q => iSup_le fun hx => ?_
    let r : ℝ := k * (Q.2 : ℝ)
    have hr : 0 < r := mul_pos hk Q.2.property
    have hvol : volume (ball x r) = B * volume (cubeSet Q) := by
      rw [volume_ball_eq x hr, volume_cube]
      change ENNReal.ofReal (k * (Q.2 : ℝ)) ^ d * V =
        (ENNReal.ofReal k ^ d * V) * ENNReal.ofReal (Q.2 : ℝ) ^ d
      rw [ENNReal.ofReal_mul hk.le, mul_pow]
      ac_rfl
    have havg : absAverage f Q ≤ B * ballAverage f x r :=
      average_le_of_subset (fun y => ‖f y‖ₑ) (cube_subset_centeredBall Q hx)
        (cube_volume_pos Q).ne' (cube_volume_lt_top Q).ne
        (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne hvol
    exact havg.trans (mul_le_mul_right (ballAverage_le_centered f x hr) _)

theorem centeredBall_cube_maximal_comparison :
    Specs.AN06.Maximal.centeredBallCubeMaximalComparisonType := by
  intro d hd
  obtain ⟨A, B, hA₀, hATop, hB₀, hBTop, h⟩ := ball_cube_maximal_comparison hd
  refine ⟨A, B, hA₀, hATop, hB₀, hBTop, fun f x => ?_⟩
  obtain ⟨hball, hcube⟩ := h f x
  refine ⟨(centeredBallMaximal_le_uncentered f x).trans
    (hball.trans (mul_le_mul_right (centeredCubeMaximal_le_uncentered f x) A)), hcube⟩

theorem ballAverage_closedBall (f : Fourier.Euclidean d → F) (c : Fourier.Euclidean d)
    {r : ℝ} (hr : 0 < r) :
    ballAverage f c r =
      (∫⁻ y in closedBall c r, ‖f y‖ₑ) / volume (closedBall c r) := by
  have hae : ball c r =ᵐ[volume] closedBall c r := by
    apply ae_eq_set.mpr
    constructor
    · rw [sdiff_eq_empty.mpr ball_subset_closedBall, measure_empty]
    · rw [closedBall_sdiff_ball]
      exact Measure.addHaar_sphere_of_ne_zero volume c hr.ne'
  change (∫⁻ y in ball c r, ‖f y‖ₑ) / volume (ball c r) = _
  rw [Measure.restrict_congr_set hae, measure_congr hae]

theorem centeredBallMaximal_closedBall (f : Fourier.Euclidean d → F)
    (x : Fourier.Euclidean d) :
    centeredBallMaximal f x =
      ⨆ r : ℝ, ⨆ (_ : 0 < r),
        (∫⁻ y in closedBall x r, ‖f y‖ₑ) / volume (closedBall x r) :=
  iSup_congr fun _ => iSup_congr fun hr => ballAverage_closedBall f x hr

theorem uncenteredBallMaximal_closedBall (f : Fourier.Euclidean d → F)
    (x : Fourier.Euclidean d) :
    uncenteredBallMaximal f x =
      ⨆ c, ⨆ r : ℝ, ⨆ (_ : 0 < r), ⨆ (_ : x ∈ closedBall c r),
        (∫⁻ y in closedBall c r, ‖f y‖ₑ) / volume (closedBall c r) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun c => iSup_le fun r => iSup_le fun hr => iSup_le fun hx => ?_
    rw [ballAverage_closedBall f c hr]
    exact le_iSup_of_le c (le_iSup_of_le r
      (le_iSup_of_le hr (le_iSup_of_le (ball_subset_closedBall hx) le_rfl)))
  · refine iSup_le fun c => iSup_le fun r => iSup_le fun hr => iSup_le fun hx => ?_
    let M := uncenteredBallMaximal f x
    by_cases hM : M = ∞
    · change _ ≤ M
      rw [hM]
      exact le_top
    rw [← ballAverage_closedBall f c hr]
    change (∫⁻ y in ball c r, ‖f y‖ₑ) / volume (ball c r) ≤ M
    apply (ENNReal.div_le_iff (measure_ball_pos volume c hr).ne' measure_ball_lt_top.ne).2
    let V := volume (ball (0 : Fourier.Euclidean d) 1)
    have hV : V ≠ ∞ := measure_ball_lt_top.ne
    have hcont : Continuous (fun t : ℝ => (M * (ENNReal.ofReal t ^ d * V))) :=
      (ENNReal.continuous_const_mul hM).comp
        ((ENNReal.continuous_mul_const hV).comp
          ((ENNReal.continuous_pow d).comp ENNReal.continuous_ofReal))
    rw [volume_ball_eq c hr]
    apply ge_of_tendsto (hcont.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] r ≤ 𝓝 r))
    filter_upwards [self_mem_nhdsWithin] with t (ht : r < t)
    have ht₀ := hr.trans ht
    have hxt : x ∈ ball c t := mem_ball.mpr ((mem_closedBall.mp hx).trans_lt ht)
    have havg := ballAverage_le_uncentered f ht₀ hxt
    change (∫⁻ y in ball c t, ‖f y‖ₑ) / volume (ball c t) ≤ M at havg
    rw [← volume_ball_eq c ht₀]
    exact (lintegral_mono_set (ball_subset_ball ht.le)).trans
      ((ENNReal.div_le_iff (measure_ball_pos volume c ht₀).ne' measure_ball_lt_top.ne).1 havg)

theorem cubeAbsAverage_eq_integral (f : Fourier.Euclidean d → ℂ)
    (hf : LocallyIntegrable f volume) (Q : Cube d) :
    absAverage f Q =
      ENNReal.ofReal ((volume.real (cubeSet Q))⁻¹ * ∫ y in cubeSet Q, ‖f y‖) := by
  have hc : Q.1 ∈ cubeSet Q := fun i => by simp [div_nonneg Q.2.property.le]
  have hfi := (hf.integrableOn_isCompact (isCompact_closedBall Q.1
    ((Real.sqrt (d : ℝ) + 1) * (Q.2 : ℝ)))).mono_set
      ((cube_subset_centeredBall Q hc).trans ball_subset_closedBall)
  have hvol : 0 < volume.real (cubeSet Q) :=
    ENNReal.toReal_pos (cube_volume_pos Q).ne' (cube_volume_lt_top Q).ne
  change (∫⁻ y in cubeSet Q, ‖f y‖ₑ) / volume (cubeSet Q) = _
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr hvol.le),
    ofReal_integral_norm_eq_lintegral_enorm hfi, ENNReal.ofReal_inv_of_pos hvol,
    Measure.real, ENNReal.ofReal_toReal (cube_volume_lt_top Q).ne, ENNReal.div_eq_inv_mul]

theorem realToComplex_averages : Specs.AN06.Maximal.realToComplexAveragesType := by
  intro d f
  have h (y : Fourier.Euclidean d) : ‖(f y : ℂ)‖ₑ = ‖f y‖ₑ := by
    simp only [← ofReal_norm, Complex.norm_real]
  constructor
  · intro c r
    change (∫⁻ y in ball c r, ‖(f y : ℂ)‖ₑ) / volume (ball c r) = _
    simp only [h]
    rfl
  · intro Q
    change (∫⁻ y in cubeSet Q, ‖(f y : ℂ)‖ₑ) / volume (cubeSet Q) = _
    simp only [h]
    rfl

end

end AN06.Maximal
