import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Testing.CubeBMO
import MathGenome.Internal.HarmonicAnalysis01.AN06.Geometry.CubeGeometry
import MathGenome.Internal.HarmonicAnalysis01.AN06.Hardy.JohnNirenberg
import MathGenome.Internal.HarmonicAnalysis01.AN06.Maximal.Comparison
import Mathlib.MeasureTheory.Function.L2Space
import Batteries.Tactic.OpenPrivate

open MeasureTheory Metric Set
open scoped ENNReal RealInnerProductSpace

namespace FourierAN06.Testing

open AN06.Fourier (Euclidean)
open AN06.Geometry (Cube cubeSet absAverage isCompact_cubeSet volume_cubeSet)
open Specs.FourierAN06.Testing

noncomputable section

variable {d : ℕ}

abbrev cubeMean (b : Euclidean d → ℂ) (Q : Cube d) : ℂ :=
  AN06.Geometry.average b Q

def cubeMeanOscillation (b : Euclidean d → ℂ) (Q : Cube d) : ℝ≥0∞ :=
  absAverage (fun x => b x - cubeMean b Q) Q

def cubeBMOENorm (b : Euclidean d → ℂ) : ℝ≥0∞ :=
  ⨆ Q, cubeMeanOscillation b Q

theorem cubeMeanOscillation_le_cubeBMOENorm (b : Euclidean d → ℂ) (Q : Cube d) :
    cubeMeanOscillation b Q ≤ cubeBMOENorm b :=
  le_iSup (cubeMeanOscillation b) Q

private theorem volumeReal_cube (Q : Cube d) : volume.real (cubeSet Q) = (Q.2 : ℝ) ^ d := by
  rw [Measure.real, volume_cubeSet, ENNReal.toReal_pow, ENNReal.toReal_ofReal Q.2.property.le]

private theorem volumeReal_cube_pos (Q : Cube d) : 0 < volume.real (cubeSet Q) := by
  rw [volumeReal_cube]
  exact pow_pos Q.2.property _

private theorem volumeReal_ball_pos (c : Euclidean d) {r : ℝ} (hr : 0 < r) :
    0 < volume.real (ball c r) :=
  ENNReal.toReal_pos (measure_ball_pos volume c hr).ne' measure_ball_lt_top.ne

private theorem cubeMean_eq_setAverage (b : Euclidean d → ℂ) (Q : Cube d) :
    cubeMean b Q = ⨍ x in cubeSet Q, b x :=
  (setAverage_eq volume b (cubeSet Q)).symm

private theorem ballMean_eq_setAverage (b : Euclidean d → ℂ) (c : Euclidean d) (r : ℝ) :
    AN06.Hardy.ballMean b c r = ⨍ x in ball c r, b x :=
  (setAverage_eq volume b (ball c r)).symm

theorem cubeMeanOscillationFormula (b : Euclidean d → ℂ)
    (hb : LocallyIntegrable b volume) (Q : Cube d) :
    cubeMeanOscillation b Q =
      ENNReal.ofReal ((volume.real (cubeSet Q))⁻¹ *
        ∫ x in cubeSet Q, ‖b x - cubeMean b Q‖) :=
  AN06.Maximal.cubeAbsAverage_eq_integral _ (hb.sub (locallyIntegrable_const _)) Q

open private ball_subset_centeredCube cube_subset_centeredBall from
  MathGenome.Internal.HarmonicAnalysis01.AN06.Maximal.Comparison

private theorem cube_in_ball (Q : Cube d) :
    ∃ r : ℝ, 0 < r ∧ cubeSet Q ⊆ ball Q.1 r ∧
      volume.real (ball Q.1 r) =
        ((Real.sqrt (d : ℝ) + 1) ^ d * volume.real (ball (0 : Euclidean d) 1)) *
        volume.real (cubeSet Q) := by
  let k := Real.sqrt (d : ℝ) + 1
  have hk : 0 < k := by dsimp [k]; positivity
  have hc : Q.1 ∈ cubeSet Q := fun i => by simp [div_nonneg Q.2.property.le]
  refine ⟨k * Q.2, mul_pos hk Q.2.property, cube_subset_centeredBall Q hc, ?_⟩
  rw [ExpandedFA.Hardy.volume_real_ball _ (mul_pos hk Q.2.property), volumeReal_cube, mul_pow]
  dsimp [k]
  ring

private theorem ball_in_cube (c : Euclidean d) (r : ℝ) (hr : 0 < r) :
    ∃ Q : Cube d, ball c r ⊆ cubeSet Q ∧
      volume.real (cubeSet Q) =
        (4 ^ d / volume.real (ball (0 : Euclidean d) 1)) * volume.real (ball c r) := by
  let Q : Cube d := (c, ⟨4 * r, by positivity⟩)
  refine ⟨Q, ball_subset_centeredCube hr (mem_ball_self hr), ?_⟩
  rw [volumeReal_cube, ExpandedFA.Hardy.volume_real_ball _ hr]
  change (4 * r) ^ d = _
  have hV := volumeReal_ball_pos (0 : Euclidean d) zero_lt_one
  rw [mul_pow, div_mul_eq_mul_div, mul_left_comm (4 ^ d) (r ^ d), ← mul_assoc]
  field_simp

private theorem setAverage_norm_sub_le_twice {s : Set (Euclidean d)} {b : Euclidean d → ℂ}
    (h₀ : volume s ≠ 0) (htop : volume s ≠ ∞) (hb : IntegrableOn b s volume) (z : ℂ) :
    (⨍ x in s, ‖b x - (⨍ y in s, b y)‖) ≤ 2 * ⨍ x in s, ‖b x - z‖ := by
  let m : ℂ := ⨍ y in s, b y
  let _ : IsFiniteMeasure ((volume : Measure (Euclidean d)).restrict s) :=
    ⟨by simpa using htop.lt_top⟩
  have hz : IntegrableOn (fun x : Euclidean d => z) s volume := integrable_const _
  have hi : IntegrableOn (fun x => ‖b x - z‖) s volume := (hb.sub hz).norm
  have hmean : (⨍ x in s, (b x - z)) = m - z := by
    rw [setAverage_fun_sub hb hz, setAverage_const h₀ htop]
  have hm : ‖m - z‖ ≤ ⨍ x in s, ‖b x - z‖ := by
    rw [← hmean]
    simp only [setAverage_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr measureReal_nonneg)]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
      (inv_nonneg.mpr measureReal_nonneg)
  change (⨍ x in s, ‖b x - m‖) ≤ _
  calc
    _ ≤ (⨍ x in s, (‖b x - z‖ + ‖m - z‖)) := by
      simp only [setAverage_eq, smul_eq_mul]
      refine mul_le_mul_of_nonneg_left (integral_mono (hb.sub (integrable_const m)).norm
        (hi.add (integrable_const ‖m - z‖)) fun x => ?_)
        (inv_nonneg.mpr measureReal_nonneg)
      simpa only [sub_sub_sub_cancel_right] using norm_sub_le (b x - z) (m - z)
    _ = (⨍ x in s, ‖b x - z‖) + ‖m - z‖ := by
      rw [setAverage_fun_add hi (integrable_const ‖m - z‖), setAverage_const h₀ htop]
    _ ≤ _ := by linarith

private theorem setAverage_norm_sub_le_of_subset {s t : Set (Euclidean d)}
    (hst : s ⊆ t) (h₀ : volume s ≠ 0) (htop : volume s ≠ ∞)
    {R : ℝ} (hvol : volume.real t = R * volume.real s)
    {b : Euclidean d → ℂ} (hb : IntegrableOn b t volume) (hfin : volume t ≠ ∞) :
    (⨍ x in s, ‖b x - (⨍ y in s, b y)‖) ≤
      (2 * R) * ⨍ x in t, ‖b x - (⨍ y in t, b y)‖ := by
  let z : ℂ := ⨍ y in t, b y
  let _ : IsFiniteMeasure ((volume : Measure (Euclidean d)).restrict t) :=
    ⟨by simpa using hfin.lt_top⟩
  have hpos := ENNReal.toReal_pos h₀ htop
  calc
    _ ≤ 2 * ⨍ x in s, ‖b x - z‖ :=
      setAverage_norm_sub_le_twice h₀ htop (hb.mono_set hst) z
    _ ≤ 2 * ((volume.real s)⁻¹ * ∫ x in t, ‖b x - z‖) := by
      rw [setAverage_eq, smul_eq_mul]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
        (inv_nonneg.mpr measureReal_nonneg)) (by norm_num)
      exact setIntegral_mono_set (hb.sub (integrable_const z)).norm
        (Filter.Eventually.of_forall fun _ => norm_nonneg _) (Filter.Eventually.of_forall hst)
    _ = _ := by
      change _ = (2 * R) * ⨍ x in t, ‖b x - z‖
      rw [setAverage_eq, smul_eq_mul]
      have hRt : R * volume.real s ≠ 0 := by
        rw [← hvol]
        exact (ENNReal.toReal_pos (ne_of_gt ((pos_iff_ne_zero.mpr h₀).trans_le (measure_mono hst)))
          hfin).ne'
      have hsne : volume.real s ≠ 0 := hpos.ne'
      have hR : R ≠ 0 := (mul_ne_zero_iff.mp hRt).1
      rw [hvol]
      field_simp

private theorem cube_volume_ne_zero (Q : Cube d) : volume (cubeSet Q) ≠ 0 := by
  rw [volume_cubeSet]
  exact (ENNReal.pow_pos (ENNReal.ofReal_pos.mpr Q.2.property) _).ne'

private theorem cube_volume_ne_top (Q : Cube d) : volume (cubeSet Q) ≠ ∞ :=
  (isCompact_cubeSet Q).measure_lt_top.ne

theorem cubeBMOLeBallBMO : CubeBMOLeBallBMO := by
  intro d _
  let R := (Real.sqrt (d : ℝ) + 1) ^ d * volume.real (ball (0 : Euclidean d) 1)
  have hR : 0 < R := by
    dsimp [R]
    have := volumeReal_ball_pos (0 : Euclidean d) zero_lt_one
    positivity
  refine ⟨2 * R, by positivity, ?_⟩
  intro b hb
  change Euclidean d → ℂ at b
  change cubeBMOENorm b ≤ _
  refine iSup_le fun Q => ?_
  obtain ⟨r, hr, hsub, hvol⟩ := cube_in_ball Q
  have hle := setAverage_norm_sub_le_of_subset hsub
    (cube_volume_ne_zero Q) (cube_volume_ne_top Q) hvol
    (ExpandedFA.Hardy.integrableOn_ball_of_locallyIntegrable hb Q.1 r) measure_ball_lt_top.ne
  calc
    _ ≤ ENNReal.ofReal (2 * R) * AN06.Hardy.meanOscillation b Q.1 r := by
      rw [cubeMeanOscillationFormula b hb Q, AN06.Hardy.meanOscillation_formula b hb _ _ hr,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * R)]
      apply ENNReal.ofReal_le_ofReal
      rw [cubeMean_eq_setAverage, ballMean_eq_setAverage]
      simpa only [setAverage_eq, smul_eq_mul] using hle
    _ ≤ _ := mul_le_mul_right (ExpandedFA.Hardy.meanOscillation_le_bmoENorm b Q.1 hr) _

theorem ballBMOLeCubeBMO : BallBMOLeCubeBMO := by
  intro d _
  let R : ℝ := 4 ^ d / volume.real (ball (0 : Euclidean d) 1)
  have hR : 0 < R := by
    dsimp [R]
    have := volumeReal_ball_pos (0 : Euclidean d) zero_lt_one
    positivity
  refine ⟨2 * R, by positivity, ?_⟩
  intro b hb
  change Euclidean d → ℂ at b
  change (⨆ c, ⨆ r : ℝ, ⨆ (_ : 0 < r), AN06.Hardy.meanOscillation b c r) ≤ _
  refine iSup_le fun c => iSup_le fun r => iSup_le fun hr => ?_
  obtain ⟨Q, hsub, hvol⟩ := ball_in_cube c r hr
  have hle := setAverage_norm_sub_le_of_subset hsub
    (measure_ball_pos volume c hr).ne' measure_ball_lt_top.ne hvol
    (hb.integrableOn_isCompact (isCompact_cubeSet Q)) (cube_volume_ne_top Q)
  calc
    _ ≤ ENNReal.ofReal (2 * R) * cubeMeanOscillation b Q := by
      rw [cubeMeanOscillationFormula b hb Q, AN06.Hardy.meanOscillation_formula b hb _ _ hr,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * R)]
      apply ENNReal.ofReal_le_ofReal
      rw [cubeMean_eq_setAverage, ballMean_eq_setAverage]
      simpa only [setAverage_eq, smul_eq_mul] using hle
    _ ≤ _ := mul_le_mul_right (cubeMeanOscillation_le_cubeBMOENorm b Q) _

theorem cubeBMOFiniteIff : CubeBMOFiniteIff := by
  intro d hd b hb
  change Euclidean d → ℂ at b
  obtain ⟨C, _, hC⟩ := ballBMOLeCubeBMO d hd
  obtain ⟨D, _, hD⟩ := cubeBMOLeBallBMO d hd
  exact ⟨fun h => (hC b hb).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h),
    fun h => (hD b hb).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)⟩

theorem cubeOscillationInvariant : CubeOscillationInvariant := by
  rintro d b g hg ⟨c, hc⟩ Q
  change Cube d at Q
  change Euclidean d → ℂ at b g
  have h : b =ᵐ[volume] fun x => g x + c :=
    hc.mono fun x hx => (sub_eq_iff_eq_add.mp hx).trans (add_comm _ _)
  have hmean : cubeMean b Q = cubeMean g Q + c := by
    have heq : cubeMean b Q = cubeMean (fun x => g x + c) Q := by
      unfold cubeMean AN06.Geometry.average
      rw [integral_congr_ae (ae_restrict_of_ae h)]
    let _ : IsFiniteMeasure ((volume : Measure (Euclidean d)).restrict (cubeSet Q)) :=
      ⟨by simpa using (cube_volume_ne_top Q).lt_top⟩
    rw [heq, cubeMean_eq_setAverage, cubeMean_eq_setAverage,
      setAverage_fun_add (hg.integrableOn_isCompact (isCompact_cubeSet Q)) (integrable_const c),
      setAverage_const (cube_volume_ne_zero Q) (cube_volume_ne_top Q)]
  change cubeMeanOscillation b Q = cubeMeanOscillation g Q
  unfold cubeMeanOscillation absAverage
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae h] with x hx
  rw [hx, hmean, add_sub_add_right_eq_sub]

theorem cubeBMOENorm_congr_modConstants {b g : Euclidean d → ℂ}
    (hg : LocallyIntegrable g volume) (h : ∃ c : ℂ, ∀ᵐ x ∂volume, b x - g x = c) :
    cubeBMOENorm b = cubeBMOENorm g :=
  congrArg iSup (funext (cubeOscillationInvariant b g hg h))

/-- The extended cube seminorm evaluated on the shared ball BMO quotient. -/
def cubeBMOClassENorm (d : ℕ) : AN06.Hardy.BMO d → ℝ≥0∞ :=
  Quotient.lift (fun b : AN06.Hardy.BMOFunction d => cubeBMOENorm b.val)
    (fun _ g h => cubeBMOENorm_congr_modConstants g.property.1
      ((AN06.Hardy.classOf_eq_iff _ _).mp (Quotient.sound h)))

theorem cubeBMOQuotient : CubeBMOQuotient := by
  intro d
  exact ⟨cubeBMOClassENorm d, fun _ => rfl⟩

/-- In the quadratic estimate, centering at the cube mean minimizes the second moment. -/
private theorem cube_sq_oscillation_le_const (Q : Cube d) {b : Euclidean d → ℂ}
    (hb : IntegrableOn b (cubeSet Q) volume) (z : ℂ)
    (hz : IntegrableOn (fun x => ‖b x - z‖ ^ 2) (cubeSet Q) volume) :
    IntegrableOn (fun x => ‖b x - cubeMean b Q‖ ^ 2) (cubeSet Q) volume ∧
    (⨍ x in cubeSet Q, ‖b x - cubeMean b Q‖ ^ 2) ≤
      ⨍ x in cubeSet Q, ‖b x - z‖ ^ 2 := by
  let s := cubeSet Q
  let _ : IsFiniteMeasure ((volume : Measure (Euclidean d)).restrict s) :=
    ⟨by simpa [s] using (cube_volume_ne_top Q).lt_top⟩
  let f : Euclidean d → ℂ := fun x => b x - z
  let m : ℂ := ⨍ x in s, f x
  have hf : IntegrableOn f s volume := hb.sub (integrable_const z)
  have hm : m = cubeMean b Q - z := by
    dsimp only [m, f]
    rw [setAverage_fun_sub hb (integrable_const z),
      setAverage_const (cube_volume_ne_zero Q) (cube_volume_ne_top Q), cubeMean_eq_setAverage]
  have heq (x : Euclidean d) : ‖b x - cubeMean b Q‖ ^ 2 =
      ‖f x‖ ^ 2 - 2 * ⟪m, f x⟫ + ‖m‖ ^ 2 := by
    rw [← show f x - m = b x - cubeMean b Q by simp [f, hm, sub_sub_sub_cancel_right]]
    rw [norm_sub_sq_real, real_inner_comm (f x) m]
  have hinner : IntegrableOn (fun x => ⟪m, f x⟫) s volume := hf.const_inner m
  have hcross : IntegrableOn (fun x => 2 * ⟪m, f x⟫) s volume := hinner.const_mul 2
  have hsq : IntegrableOn (fun x => ‖f x‖ ^ 2) s volume := hz
  have hdiff : IntegrableOn (fun x => ‖f x‖ ^ 2 - 2 * ⟪m, f x⟫) s volume :=
    hsq.sub hcross
  have hsum : IntegrableOn (fun x => ‖f x‖ ^ 2 - 2 * ⟪m, f x⟫ + ‖m‖ ^ 2) s volume :=
    hdiff.add (integrable_const _)
  refine ⟨?_, ?_⟩
  · simpa only [heq] using hsum
  have hmean_inner : (⨍ x in s, ⟪m, f x⟫) = ‖m‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, setAverage_eq, integral_inner hf]
    change (volume.real s)⁻¹ * ⟪m, ∫ x in s, f x⟫ = ⟪m, (⨍ x in s, f x)⟫
    rw [setAverage_eq, real_inner_smul_right]
  have hmean_cross : (⨍ x in s, 2 * ⟪m, f x⟫) = 2 * ‖m‖ ^ 2 := by
    rw [← hmean_inner]
    simp only [setAverage_eq, smul_eq_mul, integral_const_mul]
    ring
  change (⨍ x in s, ‖b x - cubeMean b Q‖ ^ 2) ≤ ⨍ x in s, ‖f x‖ ^ 2
  simp_rw [heq]
  rw [setAverage_fun_add hdiff (integrable_const (‖m‖ ^ 2)),
    setAverage_fun_sub hsq hcross, hmean_cross,
    setAverage_const (cube_volume_ne_zero Q) (cube_volume_ne_top Q)]
  nlinarith [sq_nonneg ‖m‖]

theorem cubeL2MeanOscillationBound : CubeL2MeanOscillationBound := by
  intro d hd
  obtain ⟨C, hC, hJN⟩ := AN06.Hardy.johnNirenberg_moment_bound d hd
  obtain ⟨D, hD, hDC⟩ := ballBMOLeCubeBMO d hd
  let R := (Real.sqrt (d : ℝ) + 1) ^ d * volume.real (ball (0 : Euclidean d) 1)
  have hR : 0 < R := by
    dsimp [R]
    have := volumeReal_ball_pos (0 : Euclidean d) zero_lt_one
    positivity
  refine ⟨Real.sqrt R * (C * 2) * D, by positivity, ?_⟩
  intro b hb hfin Q
  change Euclidean d → ℂ at b
  change Cube d at Q
  change cubeBMOENorm b < ∞ at hfin
  let B : AN06.Hardy.BMOFunction d := ⟨b, hb, (cubeBMOFiniteIff hd b hb).mp hfin⟩
  obtain ⟨r, hr, hsub, hvol⟩ := cube_in_ball Q
  change volume.real (ball Q.1 r) = R * volume.real (cubeSet Q) at hvol
  let z := AN06.Hardy.ballMean b Q.1 r
  have hmoment :
      IntegrableOn (fun x => ‖b x - z‖ ^ 2) (ball Q.1 r) volume ∧
        Real.sqrt ((volume.real (ball Q.1 r))⁻¹ *
            ∫ x in ball Q.1 r, ‖b x - z‖ ^ 2) ≤ C * 2 * (AN06.Hardy.bmoENorm b).toReal := by
    have h := hJN B Q.1 r hr 2 (by norm_num)
    have hnorm : Specs.AN06.Hardy.bmoNorm (Specs.AN06.Hardy.classOf B) =
        (AN06.Hardy.bmoENorm b).toReal := AN06.Hardy.bmoNorm_classOf B
    rw [hnorm, ← Real.sqrt_eq_rpow] at h
    simpa only [B, z, Real.rpow_two] using h
  obtain ⟨hi, hcenter⟩ := cube_sq_oscillation_le_const Q
    (hb.integrableOn_isCompact (isCompact_cubeSet Q)) z (hmoment.1.mono_set hsub)
  change IntegrableOn (fun x => ‖b x - cubeMean b Q‖ ^ 2) (cubeSet Q) volume ∧
    Real.sqrt ((volume.real (cubeSet Q))⁻¹ *
      ∫ x in cubeSet Q, ‖b x - cubeMean b Q‖ ^ 2) ≤
      Real.sqrt R * (C * 2) * D * (cubeBMOENorm b).toReal
  refine ⟨hi, ?_⟩
  have hbmo : (AN06.Hardy.bmoENorm b).toReal ≤ D * (cubeBMOENorm b).toReal := by
    have h := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin).ne (hDC b hb)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hD.le] at h
  calc
    _ ≤ Real.sqrt ((volume.real (cubeSet Q))⁻¹ * ∫ x in cubeSet Q, ‖b x - z‖ ^ 2) := by
      apply Real.sqrt_le_sqrt
      simpa only [setAverage_eq, smul_eq_mul] using hcenter
    _ ≤ Real.sqrt ((volume.real (cubeSet Q))⁻¹ * ∫ x in ball Q.1 r, ‖b x - z‖ ^ 2) := by
      refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr measureReal_nonneg))
      exact setIntegral_mono_set hmoment.1 (Filter.Eventually.of_forall fun x => sq_nonneg _)
        (Filter.Eventually.of_forall hsub)
    _ = Real.sqrt R * Real.sqrt ((volume.real (ball Q.1 r))⁻¹ *
        ∫ x in ball Q.1 r, ‖b x - z‖ ^ 2) := by
      rw [← Real.sqrt_mul hR.le]
      congr 1
      rw [hvol]
      have hQ := (volumeReal_cube_pos Q).ne'
      field_simp
    _ ≤ Real.sqrt R * (C * 2 * (AN06.Hardy.bmoENorm b).toReal) :=
      mul_le_mul_of_nonneg_left hmoment.2 (Real.sqrt_nonneg R)
    _ ≤ _ := by
      calc
        _ ≤ Real.sqrt R * (C * 2 * (D * (cubeBMOENorm b).toReal)) := by gcongr
        _ = _ := by ring


end

end FourierAN06.Testing
