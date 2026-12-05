import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Paraproducts.ParaproductEmbedding
import Mathlib.Analysis.InnerProductSpace.Adjoint
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Paraproducts.ParaproductData
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Testing.CubeBMO
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Testing.ReproducingKernels
import MathGenome.Internal.HarmonicAnalysis01.AN06.Geometry.CubeCovering
import MathGenome.Internal.HarmonicAnalysis01.AN06.Geometry.Dyadic
import MathGenome.Internal.HarmonicAnalysis01.AN06.Maximal.HardyLittlewood
import MathGenome.Internal.HarmonicAnalysis01.AN06.Maximal.Comparison
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Data.Int.Log
import Batteries.Tactic.OpenPrivate

noncomputable section

open MeasureTheory Metric Set Filter Function
open scoped ENNReal InnerProductSpace

namespace FourierAN06.Paraproducts

open FourierAN06.Testing (cubeMean cubeMeanOscillation cubeBMOENorm
  cubeMeanOscillationFormula cubeMeanOscillation_le_cubeBMOENorm cubeL2MeanOscillationBound)
open FourierAN06.Testing.Reproducing
open AN06.Geometry (Cube cubeSet isCompact_cubeSet measurableSet_cubeSet volume_cubeSet
  cubeDilate volume_cubeDilate)
open Specs.FourierAN06.Paraproducts (BMOConvolutionBound ParaproductCarlesonBound
  ParaproductEmbeddingBound ParaproductIntegrable ParaproductOperatorBound testAsL2)

open private integral_scale_pair L2_norm_sq
  from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Testing.ReproducingKernels

variable {d : ℕ}

private instance : SigmaFinite scaleMeasure := by unfold scaleMeasure; infer_instance

private theorem scale_pos_ae : ∀ᵐ t ∂scaleMeasure, 0 < t := by
  unfold scaleMeasure
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

private theorem convolution_reflected (H f : Space d → ℂ) (x : Space d) :
    convolution H f x = ∫ y, H (x - y) * f y := by
  change (∫ y, H y * f (x - y)) = _
  simpa only [sub_sub_cancel] using
    integral_sub_left_eq_self (fun y => H (x - y) * f y) volume x

private theorem convolution_congr_right (H : Space d → ℂ) {f g : Space d → ℂ}
    (h : f =ᵐ[volume] g) (x : Space d) :
    convolution H f x = convolution H g x := by
  rw [convolution_reflected, convolution_reflected]
  exact integral_congr_ae (h.mono fun y hy => congrArg (H (x - y) * ·) hy)

private theorem scaleConvolution_measurable (H : Kernel d) {f : Space d → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    Measurable (fun z : Space d × ℝ => convolution (scale H z.2) f z.1) := by
  let g := hf.mk f
  have hg : Measurable g := hf.stronglyMeasurable_mk.measurable
  have hEq (z : Space d × ℝ) :
      convolution (scale H z.2) f z.1 =
        ∫ y, scale H z.2 (z.1 - y) * g y := by
    rw [convolution_congr_right _ hf.ae_eq_mk, convolution_reflected]
  simp_rw [hEq]
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  change Measurable (fun p : (Space d × ℝ) × Space d =>
    ((p.1.2 ^ d)⁻¹ : ℝ) • H (p.1.2⁻¹ • (p.1.1 - p.2)) * g p.2)
  exact (((measurable_snd.comp measurable_fst).pow_const d).inv.smul
    (H.continuous.measurable.comp
      ((measurable_snd.comp measurable_fst).inv.smul
        ((measurable_fst.comp measurable_fst).sub measurable_snd)))).mul
    (hg.comp measurable_snd)

private theorem scale_norm_le (H : Kernel d) {t : ℝ} (ht : 0 < t) (x : Space d) :
    ‖scale H t x‖ ≤ (t ^ d)⁻¹ * SchwartzMap.seminorm ℝ 0 0 H := by
  rw [scale, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (H.norm_le_seminorm ℝ _) (by positivity)

private theorem scale_eq_zero {H : Kernel d} (hH : tsupport H ⊆ closedBall 0 1)
    {t : ℝ} (ht : 0 < t) {x : Space d} (hx : t < ‖x‖) : scale H t x = 0 := by
  have hz : t⁻¹ • x ∉ closedBall (0 : Space d) 1 := by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
      ← div_eq_inv_mul]
    exact not_le.mpr ((lt_div_iff₀ ht).2 (by simpa using hx))
  rw [scale, image_eq_zero_of_notMem_tsupport (fun h => hz (hH h)), smul_zero]

private def centeredCube (x : Space d) (r : ℝ) (hr : 0 < r) : Cube d := (x, ⟨r, hr⟩)

private theorem closedBall_subset_centeredCube (x : Space d) {t : ℝ} (ht : 0 < t) :
    closedBall x t ⊆ cubeSet (centeredCube x (2 * t) (by positivity)) := by
  intro y hy i
  change |(y - x) i| ≤ 2 * t / 2
  calc
    _ ≤ ‖y - x‖ := PiLp.norm_apply_le (y - x) i
    _ ≤ t := by simpa only [mem_closedBall, dist_eq_norm] using hy
    _ = _ := by ring

private theorem closedBall_subset_fivefold (I : Cube d) {x : Space d} (hx : x ∈ cubeSet I)
    {t : ℝ} (ht : t ≤ (I.2 : ℝ)) :
    closedBall x t ⊆ cubeSet (cubeDilate 5 (by norm_num) I) := by
  intro y hy i
  change |y i - I.1 i| ≤ 5 * (I.2 : ℝ) / 2
  have hcoord : |(y - x) i| ≤ t :=
    (PiLp.norm_apply_le (y - x) i).trans (by simpa only [mem_closedBall, dist_eq_norm] using hy)
  change |y i - x i| ≤ t at hcoord
  have hxi := hx i
  have hl := abs_add_le (y i - x i) (x i - I.1 i)
  rw [sub_add_sub_cancel] at hl
  linarith [I.2.property]

private theorem reflected_integrableOn (H : Kernel d) {t : ℝ} (ht : 0 < t)
    (x : Space d) {f : Space d → ℂ} {s : Set (Space d)} (hf : IntegrableOn f s) :
    IntegrableOn (fun y => scale H t (x - y) * f y) s :=
  by
  apply hf.bdd_mul (c := (t ^ d)⁻¹ * SchwartzMap.seminorm ℝ 0 0 H)
  · exact ((dilate H ht.ne').continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · exact .of_forall fun y => scale_norm_le H ht (x - y)

private theorem convolution_eq_setIntegral (H : Kernel d)
    (hH : tsupport H ⊆ closedBall 0 1) {t : ℝ} (ht : 0 < t) {x : Space d}
    {s : Set (Space d)} (hs : MeasurableSet s) (hsub : closedBall x t ⊆ s) (f : Space d → ℂ) :
    convolution (scale H t) f x = ∫ y in s, scale H t (x - y) * f y := by
  rw [convolution_reflected, ← integral_indicator hs]
  congr 1
  ext y
  by_cases hy : y ∈ s
  · rw [indicator_of_mem hy]
  · have hy' : t < ‖x - y‖ := by
      rw [← dist_eq_norm, dist_comm]
      exact lt_of_not_ge (fun h => hy (hsub h))
    rw [indicator_of_notMem hy, scale_eq_zero hH ht hy', zero_mul]

private theorem norm_convolution_le_setIntegral (H : Kernel d)
    (hH : tsupport H ⊆ closedBall 0 1) {t : ℝ} (ht : 0 < t) {x : Space d}
    {s : Set (Space d)} (hs : MeasurableSet s) (hsub : closedBall x t ⊆ s)
    {f : Space d → ℂ} (hf : IntegrableOn f s) :
    ‖convolution (scale H t) f x‖ ≤
      ((t ^ d)⁻¹ * SchwartzMap.seminorm ℝ 0 0 H) * ∫ y in s, ‖f y‖ := by
  rw [convolution_eq_setIntegral H hH ht hs hsub, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono (reflected_integrableOn H ht x hf).norm (hf.norm.const_mul _)
  intro y
  dsimp only
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (scale_norm_le H ht _) (norm_nonneg _)

private theorem convolution_sub_constant (H : Kernel d) (hH : tsupport H ⊆ closedBall 0 1)
    (hmean : ∫ y, H y = 0) {t : ℝ} (ht : 0 < t) (x : Space d)
    {f : Space d → ℂ} (hf : LocallyIntegrable f volume) (c : ℂ) :
    convolution (scale H t) (fun y => f y - c) x = convolution (scale H t) f x := by
  let s := closedBall x t
  have hs : MeasurableSet s := measurableSet_closedBall
  rw [convolution_eq_setIntegral H hH ht hs Subset.rfl,
    convolution_eq_setIntegral H hH ht hs Subset.rfl]
  simp_rw [mul_sub]
  rw [integral_sub (reflected_integrableOn H ht x
    (hf.integrableOn_isCompact (isCompact_closedBall x t)))
    (reflected_integrableOn H ht x (integrableOn_const (isCompact_closedBall x t).measure_lt_top.ne))]
  have he : (∫ y in s, scale H t (x - y) * c) = 0 := by
    rw [← convolution_eq_setIntegral H hH ht hs Subset.rfl (fun _ => c)]
    change (∫ y, scale H t y * c) = 0
    rw [integral_scale_pair H ht, integral_mul_const, hmean, zero_mul]
  rw [he, sub_zero]

open private volumeReal_cube volumeReal_cube_pos from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Testing.CubeBMO

theorem bmoConvolutionBound : BMOConvolutionBound := by
  intro d K
  let A := SchwartzMap.seminorm ℝ 0 0 K.ψ
  refine ⟨(A + 1) * 2 ^ d, by positivity, ?_⟩
  intro b hb t ht x
  let I := centeredCube x (2 * t) (by positivity)
  let c := cubeMean b.val I
  let B := (cubeBMOENorm b.val).toReal
  change cubeBMOENorm b.val < ∞ at hb
  have hlin : (∫ y in cubeSet I, ‖b.val y - c‖) ≤ (2 * t) ^ d * B := by
    have heq := cubeMeanOscillationFormula b.val b.property I
    have hle := cubeMeanOscillation_le_cubeBMOENorm b.val I
    rw [heq] at hle
    have hnon : 0 ≤ (volume.real (cubeSet I))⁻¹ * ∫ y in cubeSet I, ‖b.val y - c‖ :=
      mul_nonneg (inv_nonneg.mpr (measureReal_nonneg)) (integral_nonneg fun _ => norm_nonneg _)
    have hr := ENNReal.toReal_mono hb.ne hle
    rw [ENNReal.toReal_ofReal hnon] at hr
    have h : (∫ y in cubeSet I, ‖b.val y - c‖) ≤ B * volume.real (cubeSet I) := by
      apply (div_le_iff₀ (volumeReal_cube_pos I)).1
      rw [div_eq_inv_mul]
      exact hr
    simpa only [volumeReal_cube, I, centeredCube, mul_comm] using h
  change ‖convolution (scale K.ψ t) b.val x‖ ≤ (A + 1) * 2 ^ d * B
  rw [← convolution_sub_constant K.ψ K.reproducing.normalized.support
    K.reproducing.normalized.meanZero ht x b.property c]
  calc
    _ ≤ ((t ^ d)⁻¹ * A) * ∫ y in cubeSet I, ‖b.val y - c‖ :=
      norm_convolution_le_setIntegral K.ψ K.reproducing.normalized.support ht
        (measurableSet_cubeSet I) (closedBall_subset_centeredCube x ht)
        ((b.property.sub (locallyIntegrable_const c)).integrableOn_isCompact (isCompact_cubeSet I))
    _ ≤ ((t ^ d)⁻¹ * A) * ((2 * t) ^ d * B) :=
      mul_le_mul_of_nonneg_left hlin (by positivity)
    _ = (A * 2 ^ d) * B := by
      rw [mul_pow]
      calc
        _ = ((t ^ d)⁻¹ * t ^ d) * (A * 2 ^ d * B) := by ring
        _ = _ := by rw [inv_mul_cancel₀ (pow_ne_zero _ ht.ne'), one_mul]
    _ ≤ _ := by gcongr; linarith

private theorem ofReal_sq_norm (a : ℂ) :
    ENNReal.ofReal (‖a‖ ^ (2 : ℕ)) = ‖a‖ₑ ^ (2 : ℕ) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem ennreal_rpow_half_sq (x : ℝ≥0∞) :
    (x ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private theorem eLpNorm_two_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ (2 : ℕ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, ennreal_rpow_half_sq]

private theorem L2_lintegral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℂ 2 μ) : (∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) ∂μ) = ENNReal.ofReal (‖f‖ ^ 2) := by
  rw [← eLpNorm_two_sq (Lp.aestronglyMeasurable f), Lp.norm_def,
    ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f)]

private theorem square_lintegral (K : Kernels d) (f : L2 d) :
    (∫⁻ z : Space d × ℝ, ‖Q K z.2 f z.1‖ₑ ^ (2 : ℕ) ∂volume.prod scaleMeasure) =
      ENNReal.ofReal (‖f‖ ^ 2) := by
  have hm : Measurable (fun z : Space d × ℝ => ‖Q K z.2 f z.1‖ₑ ^ (2 : ℕ)) :=
    (scaleConvolution_measurable K.ψ (Lp.aestronglyMeasurable f)).enorm.pow_const _
  obtain ⟨hi, he⟩ := square_identity_L2 d K.dimension_pos K.ψ K.reproducing.normalized f
  rw [lintegral_prod_symm' _ hm, ← he, ofReal_integral_eq_lintegral_ofReal hi
    (.of_forall fun _ => sq_nonneg _)]
  apply lintegral_congr_ae
  filter_upwards [scale_pos_ae] with t ht
  refine Eq.trans (lintegral_congr_ae ?_) (L2_lintegral_sq (convolutionL2 K.ψ t f))
  filter_upwards [(convolution_memL2 d K.ψ t ht f).2] with x hx
  exact congrArg (fun a : ℂ => ‖a‖ₑ ^ (2 : ℕ)) hx.symm

private theorem cube_oscillation_L2 (C : ℝ) (hC : 0 < C)
    (hB : ∀ (b : Space d → ℂ), LocallyIntegrable b volume → cubeBMOENorm b < ∞ →
      ∀ J : Cube d,
        IntegrableOn (fun x => ‖b x - cubeMean b J‖ ^ (2 : ℕ)) (cubeSet J) ∧
        Real.sqrt ((volume.real (cubeSet J))⁻¹ * ∫ x in cubeSet J, ‖b x - cubeMean b J‖ ^ (2 : ℕ))
          ≤ C * (cubeBMOENorm b).toReal)
    (b : Symbol d) (hb : cubeBMOENorm b.val < ∞) (J : Cube d) :
    ∃ f : L2 d,
      (f : Space d → ℂ) =ᵐ[volume] (cubeSet J).indicator (fun x => b.val x - cubeMean b.val J) ∧
      ENNReal.ofReal (‖f‖ ^ 2) ≤ ENNReal.ofReal (C ^ 2) * cubeBMOENorm b.val ^ 2 * volume (cubeSet J) := by
  let u := (cubeSet J).indicator (fun x => b.val x - cubeMean b.val J)
  obtain ⟨hi, he⟩ := hB b.val b.property hb J
  have hu : AEStronglyMeasurable u volume :=
    (b.property.aestronglyMeasurable.sub aestronglyMeasurable_const).indicator (measurableSet_cubeSet J)
  have hs (x : Space d) : ‖u x‖ ^ (2 : ℕ) =
      (cubeSet J).indicator (fun y => ‖b.val y - cubeMean b.val J‖ ^ (2 : ℕ)) x := by
    by_cases hx : x ∈ cubeSet J <;> simp [u, hx]
  have hui : Integrable (fun x => ‖u x‖ ^ (2 : ℕ)) := by
    simpa only [hs] using (integrable_indicator_iff (measurableSet_cubeSet J)).2 hi
  let hum := (memLp_two_iff_integrable_sq_norm hu).2 hui
  let f := hum.toLp u
  refine ⟨f, hum.coeFn_toLp, ?_⟩
  have hf : ‖f‖ ^ 2 = ∫ x in cubeSet J, ‖b.val x - cubeMean b.val J‖ ^ (2 : ℕ) := by
    rw [L2_norm_sq, ← integral_indicator (measurableSet_cubeSet J)]
    exact integral_congr_ae (hum.coeFn_toLp.mono fun x hx => by
      change ‖f x‖ ^ 2 = _
      change f x = u x at hx
      rw [hx, hs])
  have hsq : ‖f‖ ^ 2 ≤ C ^ 2 * (cubeBMOENorm b.val).toReal ^ 2 * volume.real (cubeSet J) := by
    rw [← hf] at he
    have h := (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hC.le ENNReal.toReal_nonneg)).2 he
    rw [Real.sq_sqrt (by positivity), mul_pow] at h
    rwa [← div_eq_inv_mul, div_le_iff₀ (volumeReal_cube_pos J)] at h
  have ht := ENNReal.ofReal_le_ofReal hsq
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hb.ne,
    Measure.real, ENNReal.ofReal_toReal (isCompact_cubeSet J).measure_lt_top.ne] at ht
  exact ht

theorem paraproductCarlesonBound : ParaproductCarlesonBound := by
  intro d K
  obtain ⟨C, hC, hB⟩ := cubeL2MeanOscillationBound d K.dimension_pos
  refine ⟨C ^ 2 * 5 ^ d, by positivity, ?_⟩
  intro b hb I
  change cubeBMOENorm b.val < ∞ at hb
  change Cube d at I
  let J := cubeDilate 5 (by norm_num) I
  obtain ⟨f, hf, hf_bound⟩ := cube_oscillation_L2 C hC hB b hb J
  let S := cubeSet I ×ˢ Ioc 0 (I.2 : ℝ)
  have hS : MeasurableSet S := (measurableSet_cubeSet I).prod measurableSet_Ioc
  have hQ (z : Space d × ℝ) (hz : z ∈ S) : Q K z.2 b.val z.1 = Q K z.2 f z.1 := by
    have ht : 0 < z.2 := hz.2.1
    have hsub : closedBall z.1 z.2 ⊆ cubeSet J := closedBall_subset_fivefold I hz.1 hz.2.2
    let c := cubeMean b.val J
    change convolution (scale K.ψ z.2) b.val z.1 = convolution (scale K.ψ z.2) f z.1
    rw [← convolution_sub_constant K.ψ K.reproducing.normalized.support
      K.reproducing.normalized.meanZero ht z.1 b.property c, convolution_congr_right _ hf]
    rw [convolution_eq_setIntegral K.ψ K.reproducing.normalized.support ht
      (measurableSet_cubeSet J) hsub, convolution_eq_setIntegral K.ψ K.reproducing.normalized.support
      ht (measurableSet_cubeSet J) hsub]
    exact setIntegral_congr_fun (measurableSet_cubeSet J) fun x hx => by rw [indicator_of_mem hx]
  change paraproductMeasure K b S ≤
    ENNReal.ofReal (C ^ 2 * 5 ^ d) * cubeBMOENorm b.val ^ 2 * volume (cubeSet I)
  calc
    _ = ∫⁻ z in S, ‖Q K z.2 b.val z.1‖ₑ ^ (2 : ℕ) ∂volume.prod scaleMeasure := by
      change ((volume.prod scaleMeasure).withDensity
        (fun z => ENNReal.ofReal (‖Q K z.2 b.val z.1‖ ^ 2))) S = _
      rw [withDensity_apply _ hS]
      simp only [ofReal_sq_norm]
    _ = ∫⁻ z in S, ‖Q K z.2 f z.1‖ₑ ^ (2 : ℕ) ∂volume.prod scaleMeasure :=
      lintegral_congr_ae ((ae_restrict_mem hS).mono fun z hz => congrArg (fun a : ℂ => ‖a‖ₑ ^ (2 : ℕ)) (hQ z hz))
    _ ≤ ∫⁻ z : Space d × ℝ, ‖Q K z.2 f z.1‖ₑ ^ (2 : ℕ) ∂volume.prod scaleMeasure :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ENNReal.ofReal (‖f‖ ^ 2) := square_lintegral K f
    _ ≤ ENNReal.ofReal (C ^ 2) * cubeBMOENorm b.val ^ 2 * volume (cubeSet J) := hf_bound
    _ = _ := by
      rw [volume_cubeDilate, ENNReal.ofReal_mul (sq_nonneg C), ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 5)]
      ac_rfl

section Embedding

open AN06.Geometry (absAverage cubeMaximal standardDyadicGrid standard_isDyadicGrid
  dyadicContaining dyadicContaining_spec dyadicAncestor dyadicAncestor_of_inter
  dyadicAncestor_spec dyadicBox mem_dyadicBox measurableSet_dyadicBox volume_dyadicBox
  dyadicBox_ae_eq measurable_cubeMaximal)
open AN06.Maximal (centeredBallMaximal centeredBallMaximal_measurable centeredBallMaximal_strong_finite
  ball_cube_maximal_comparison)

private theorem cubeMaximal_lintegral_sq (hd : 0 < d) :
    ∃ D : ℝ≥0∞, D < ∞ ∧ ∀ f : L2 d,
      (∫⁻ x, cubeMaximal f x ^ (2 : ℕ)) ≤ D * ENNReal.ofReal (‖f‖ ^ 2) := by
  obtain ⟨_, B, _, _, _, hB, hcompare⟩ := ball_cube_maximal_comparison hd
  obtain ⟨C, hC⟩ := centeredBallMaximal_strong_finite.{0} d hd 2 one_lt_two
  refine ⟨(B * (C : ℝ≥0∞)) ^ 2, by finiteness, ?_⟩
  intro f
  have h := (hC (f : Space d → ℂ) (by simpa using Lp.memLp f)).1
  have hM := (centeredBallMaximal_measurable d hd (f : Space d → ℂ)).pow_const (2 : ℕ)
  have h' := pow_le_pow_left' h 2
  simp only [ENNReal.ofReal_ofNat, mul_pow, ENNReal.rpow_two, ennreal_rpow_half_sq,
    eLpNorm_two_sq (Lp.aestronglyMeasurable f), L2_lintegral_sq f] at h'
  calc
    _ ≤ ∫⁻ x, (B * centeredBallMaximal f x) ^ (2 : ℕ) :=
      lintegral_mono fun x => pow_le_pow_left' (hcompare f x).2 2
    _ = B ^ 2 * ∫⁻ x, centeredBallMaximal f x ^ (2 : ℕ) := by
      simp_rw [mul_pow]
      rw [lintegral_const_mul _ hM]
    _ ≤ B ^ 2 * ((C : ℝ≥0∞) ^ 2 * ENNReal.ofReal (‖f‖ ^ 2)) := mul_le_mul_right h' _
    _ = _ := by rw [mul_pow, mul_assoc]

private theorem dyadicBox_subset_cube (I : Cube d) : dyadicBox I ⊆ cubeSet I := by
  intro u hu i
  have h := (mem_dyadicBox I u).1 hu i
  change I.1 i - (I.2 : ℝ) / 2 ≤ u i ∧
    u i < I.1 i - (I.2 : ℝ) / 2 + (I.2 : ℝ) at h
  exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩

private theorem averaging_le_maximal (K : Kernels d) (f : L2 d) {I : Cube d} {x u : Space d}
    (hx : x ∈ dyadicBox I) (hu : u ∈ dyadicBox I) {t : ℝ} (ht : 0 < t)
    (hlo : t ≤ (I.2 : ℝ)) (hhi : (I.2 : ℝ) ≤ 2 * t) :
    ‖P K t f x‖ₑ ≤ ENNReal.ofReal (6 ^ d * SchwartzMap.seminorm ℝ 0 0 K.φ) * cubeMaximal f u := by
  let J := cubeDilate 3 (by norm_num) I
  have hj : closedBall x t ⊆ cubeSet J := by
    intro y hy i
    have hdist : ‖y - x‖ ≤ t := by simpa only [mem_closedBall, dist_eq_norm] using hy
    have hcoord : |y i - x i| ≤ t := (PiLp.norm_apply_le (y - x) i).trans hdist
    have hxi := dyadicBox_subset_cube I hx i
    have he := (abs_add_le (y i - x i) (x i - I.1 i))
    rw [sub_add_sub_cancel] at he
    change |y i - I.1 i| ≤ 3 * (I.2 : ℝ) / 2
    linarith
  have huJ : u ∈ cubeSet J := fun i => (dyadicBox_subset_cube I hu i).trans (by
    change (I.2 : ℝ) / 2 ≤ 3 * (I.2 : ℝ) / 2
    linarith [I.2.property])
  let A := SchwartzMap.seminorm ℝ 0 0 K.φ
  let m := (t ^ d)⁻¹ * A
  have hm : 0 ≤ m := by dsimp [m, A]; positivity
  have hf : LocallyIntegrable (f : Space d → ℂ) volume :=
    (Lp.memLp f).locallyIntegrable (by norm_num)
  have hi := hf.integrableOn_isCompact (isCompact_cubeSet J)
  have hP := norm_convolution_le_setIntegral K.φ K.averaging.2.1 ht
    (measurableSet_cubeSet J) hj hi
  have hv : volume (cubeSet J) = ENNReal.ofReal ((3 * (I.2 : ℝ)) ^ d) := by
    rw [volume_cubeSet, ENNReal.ofReal_pow (mul_nonneg (by norm_num) I.2.property.le)]
    rfl
  have havg : (∫⁻ y in cubeSet J, ‖f y‖ₑ) =
      volume (cubeSet J) * absAverage f J := by
    unfold absAverage
    have hvol : volume (cubeSet J) ≠ 0 := by
      rw [hv]
      exact (ENNReal.ofReal_pos.mpr (pow_pos (mul_pos (by norm_num) I.2.property) _)).ne'
    rw [mul_comm, ENNReal.div_mul_cancel hvol (by rw [hv]; finiteness)]
  have hcoeff : ENNReal.ofReal m * volume (cubeSet J) ≤ ENNReal.ofReal (6 ^ d * A) := by
    rw [hv, ← ENNReal.ofReal_mul hm]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ m * (6 * t) ^ d := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg (by norm_num) I.2.property.le) (by linarith) _) hm
      _ = _ := by
        dsimp [m]
        rw [mul_pow]
        calc
          _ = ((t ^ d)⁻¹ * t ^ d) * (6 ^ d * A) := by ring
          _ = _ := by rw [inv_mul_cancel₀ (pow_ne_zero _ ht.ne'), one_mul]
  calc
    _ ≤ ENNReal.ofReal m * ∫⁻ y in cubeSet J, ‖f y‖ₑ := by
      have hlin : ENNReal.ofReal (∫ y in cubeSet J, ‖f y‖) = ∫⁻ y in cubeSet J, ‖f y‖ₑ := by
        rw [ofReal_integral_eq_lintegral_ofReal hi.norm (.of_forall fun _ => norm_nonneg _)]
        simp only [ofReal_norm]
      rw [← hlin, ← ENNReal.ofReal_mul hm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hP
    _ = (ENNReal.ofReal m * volume (cubeSet J)) * absAverage f J := by rw [havg, mul_assoc]
    _ ≤ _ := by
      apply mul_le_mul' hcoeff
      exact le_iSup_of_le J (le_iSup (fun _ : u ∈ cubeSet J => absAverage f J) huJ)

/-- A maximal dyadic subcube of a finite-measure level set exists above each of its
dyadic subcubes. The maximal cubes have pairwise disjoint half-open carriers. -/
private theorem dyadic_box_cover (hd : 0 < d) (μ : Measure (Space d × ℝ)) (L : ℝ≥0∞)
    (hbox : ∀ I : Cube d, μ (cubeSet I ×ˢ Ioc 0 (I.2 : ℝ)) ≤ L * volume (cubeSet I))
    (U : Set (Space d)) (hU : volume U < ∞) (V : Set (Space d × ℝ))
    (hV : ∀ z ∈ V, ∃ I : (standardDyadicGrid d).Index,
      z.1 ∈ dyadicBox ((standardDyadicGrid d).cube I) ∧
      z.2 ∈ Ioc 0 ((standardDyadicGrid d).cube I).2.val ∧
      dyadicBox ((standardDyadicGrid d).cube I) ⊆ U) :
    μ V ≤ L * volume U := by
  let G := standardDyadicGrid d
  let hG := standard_isDyadicGrid d
  let _ : Countable G.Index := hG.countable
  let box : G.Index → Set (Space d) := fun q => dyadicBox (G.cube q)
  let R : ℤ := Int.clog 2 ((volume U).toReal + 1)
  have hside (q : G.Index) : ((G.cube q).2 : ℝ) = (2 : ℝ) ^ G.level q := by
    simpa [G, standardDyadicGrid, Specs.AN06.Geometry.standardDyadicGridValue,
      Specs.AN06.Geometry.latticeDyadicGridValue] using hG.side_eq q
  have hgood (q : G.Index) (hq : box q ⊆ U) : G.level q ≤ R := by
    by_contra! hn
    have hbig : (volume U).toReal + 1 ≤ ((G.cube q).2 : ℝ) := by
      rw [hside]
      exact (Int.le_zpow_iff_clog_le (by decide : 1 < (2 : ℕ))
        (by positivity : 0 < (volume U).toReal + 1)).mpr hn.le
    have hvol := ENNReal.toReal_mono hU.ne (measure_mono hq)
    change (volume (dyadicBox (G.cube q))).toReal ≤ _ at hvol
    rw [volume_dyadicBox, ENNReal.toReal_pow, ENNReal.toReal_ofReal (G.cube q).2.property.le] at hvol
    have hp := pow_le_pow_right₀ (show (1 : ℝ) ≤ (G.cube q).2.val by
      linarith [ENNReal.toReal_nonneg (a := volume U)]) (show 1 ≤ d from hd)
    rw [pow_one] at hp
    linarith
  let M := {q : G.Index | box q ⊆ U ∧
    ∀ r : G.Index, box r ⊆ U → (box q ∩ box r).Nonempty → G.level r ≤ G.level q}
  have hcover (q : G.Index) (hq : box q ⊆ U) :
      ∃ r ∈ M, box q ⊆ box r ∧ ((G.cube q).2 : ℝ) ≤ ((G.cube r).2 : ℝ) := by
    obtain ⟨k, ⟨r, hr, hqr, hkr⟩, hk⟩ :=
      Int.exists_greatest_of_bdd
        (P := fun n => ∃ s : G.Index, box s ⊆ U ∧ box q ⊆ box s ∧ G.level s = n)
        ⟨R, fun n ⟨s, hs, _, hn⟩ => hn ▸ hgood s hs⟩ ⟨G.level q, q, hq, Subset.rfl, rfl⟩
    have hqk := hk (G.level q) ⟨q, hq, Subset.rfl, rfl⟩
    refine ⟨r, ⟨hr, ?_⟩, hqr, ?_⟩
    · intro s hs hrs
      by_contra! hlt
      have h := dyadicAncestor_of_inter G hG r s hlt.le hrs
      have hsub : box r ⊆ box s := h ▸ (dyadicAncestor_spec G hG r _).2
      have := hk (G.level s) ⟨s, hs, hqr.trans hsub, rfl⟩
      omega
    · rw [hside, hside]
      exact zpow_le_zpow_right₀ (by norm_num) (hkr ▸ hqk)
  have hdis : Pairwise (Disjoint on fun q : M => box q.val) := by
    intro q r hqr
    by_contra hn
    have hi := not_disjoint_iff_nonempty_inter.mp hn
    have h₁ := q.property.2 r.val r.property.1 hi
    have h₂ := r.property.2 q.val q.property.1 (by simpa only [inter_comm] using hi)
    have he := dyadicAncestor_of_inter G hG q.val r.val h₂ hi
    have hz : (G.level r.val - G.level q.val).toNat = 0 := by omega
    rw [hz] at he
    exact hqr (Subtype.ext he)
  let T : M → Set (Space d × ℝ) := fun q => box q.val ×ˢ Ioc 0 ((G.cube q.val).2 : ℝ)
  have hVT : V ⊆ ⋃ q, T q := by
    intro z hz
    obtain ⟨q, hx, ht, hq⟩ := hV z hz
    obtain ⟨r, hr, hqr, htr⟩ := hcover q hq
    exact mem_iUnion.mpr ⟨⟨r, hr⟩, hqr hx, ht.1, ht.2.trans htr⟩
  calc
    _ ≤ μ (⋃ q, T q) := measure_mono hVT
    _ ≤ ∑' q, μ (T q) := measure_iUnion_le _
    _ ≤ ∑' q : M, L * volume (box q.val) := by
      apply ENNReal.tsum_le_tsum
      intro q
      have hsub : T q ⊆ cubeSet (G.cube q.val) ×ˢ Ioc 0 ((G.cube q.val).2 : ℝ) :=
        Set.prod_mono_left (dyadicBox_subset_cube (G.cube q.val))
      have h := (measure_mono (μ := μ) hsub).trans (hbox (G.cube q.val))
      have hv : volume (dyadicBox (G.cube q.val)) = volume (cubeSet (G.cube q.val)) :=
        measure_congr (dyadicBox_ae_eq (G.cube q.val))
      change μ (T q) ≤ L * volume (dyadicBox (G.cube q.val))
      rw [hv]
      exact h
    _ = L * volume (⋃ q : M, box q.val) := by
      rw [measure_iUnion hdis (fun q => measurableSet_dyadicBox (G.cube q.val)), ENNReal.tsum_mul_left]
    _ ≤ _ := mul_le_mul_right (measure_mono (iUnion_subset fun q : M => q.property.1)) L


private theorem product_scale_pos_ae :
    ∀ᵐ z ∂(volume : Measure (Space d)).prod scaleMeasure, 0 < z.2 :=
  (Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.preimage measurable_snd)).2
    (.of_forall fun _ => scale_pos_ae)

private theorem paraproductMeasure_pos_ae (K : Kernels d) (b : Symbol d) :
    ∀ᵐ z ∂paraproductMeasure K b, 0 < z.2 :=
  (withDensity_absolutelyContinuous _ _).ae_le product_scale_pos_ae

private theorem paraproduct_superlevel (K : Kernels d) (b : Symbol d)
    (L : ℝ≥0∞)
    (hbox : ∀ I : Cube d, paraproductMeasure K b (cubeSet I ×ˢ Ioc 0 (I.2 : ℝ)) ≤ L * volume (cubeSet I))
    (f : L2 d) (A : ℝ≥0∞)
    (hA : ENNReal.ofReal (6 ^ d * SchwartzMap.seminorm ℝ 0 0 K.φ) ≤ A)
    (r : ℝ) (hr₀ : 0 < r)
    (hU : volume {u | ENNReal.ofReal r < (A * cubeMaximal f u) ^ (2 : ℕ)} < ∞) :
    paraproductMeasure K b {z | r < ‖P K z.2 f z.1‖ ^ (2 : ℕ)} ≤
      L * volume {u | ENNReal.ofReal r < (A * cubeMaximal f u) ^ (2 : ℕ)} := by
  let V : Set (Space d × ℝ) := {z | 0 < z.2 ∧ r < ‖P K z.2 f z.1‖ ^ (2 : ℕ)}
  have hV : paraproductMeasure K b {z | r < ‖P K z.2 f z.1‖ ^ (2 : ℕ)} =
      paraproductMeasure K b V :=
    measure_congr ((paraproductMeasure_pos_ae K b).mono fun z hz => by simp [V, hz])
  rw [hV]
  apply dyadic_box_cover K.dimension_pos _ L hbox _ hU V
  intro z hz
  obtain ⟨ht, hr⟩ := hz
  let G := standardDyadicGrid d
  let hG := standard_isDyadicGrid d
  let k := Int.clog 2 z.2
  let q := dyadicContaining G hG k z.1
  obtain ⟨hq, hx⟩ := dyadicContaining_spec G hG k z.1
  have hside : ((G.cube q).2 : ℝ) = (2 : ℝ) ^ k := by
    rw [hG.side_eq, hq]
    change 1 * (2 : ℝ) ^ k = _
    exact one_mul _
  have hlo : z.2 ≤ ((G.cube q).2 : ℝ) := by
    rw [hside]
    exact Int.self_le_zpow_clog (by decide : 1 < (2 : ℕ)) _
  have hhi : ((G.cube q).2 : ℝ) ≤ 2 * z.2 := by
    have h := (Int.zpow_lt_iff_lt_clog (by decide : 1 < (2 : ℕ)) ht).2 (show k - 1 < k by omega)
    rw [Nat.cast_ofNat, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one] at h
    rw [hside]
    linarith
  refine ⟨q, hx, ⟨ht, hlo⟩, ?_⟩
  intro u hu
  have h := averaging_le_maximal K f hx hu ht hlo hhi
  have h' := (ENNReal.ofReal_lt_ofReal_iff (hr₀.trans hr)).2 hr
  rw [ofReal_sq_norm] at h'
  exact h'.trans_le (pow_le_pow_left' (h.trans (mul_le_mul_left hA _)) 2)

theorem paraproductEmbeddingBound : ParaproductEmbeddingBound := by
  intro d K
  obtain ⟨C, hC, hc⟩ := paraproductCarlesonBound K
  obtain ⟨D, hD, hd⟩ := cubeMaximal_lintegral_sq K.dimension_pos
  let A : ℝ≥0∞ := ENNReal.ofReal (6 ^ d * SchwartzMap.seminorm ℝ 0 0 K.φ + 1)
  let H : ℝ≥0∞ := ENNReal.ofReal C * A ^ 2 * (D + 1)
  have hA : 0 < A := ENNReal.ofReal_pos.mpr (by positivity)
  have hH : H < ∞ := by dsimp [H, A]; finiteness
  refine ⟨H.toReal, ENNReal.toReal_pos (by positivity) hH.ne, ?_⟩
  intro b hb f
  let L := ENNReal.ofReal C * cubeBMOENorm b.val ^ 2
  let μ := paraproductMeasure K b
  let M : Space d → ℝ≥0∞ := fun x => (A * cubeMaximal f x) ^ (2 : ℕ)
  have hf : LocallyIntegrable (f : Space d → ℂ) volume :=
    (Lp.memLp f).locallyIntegrable (by norm_num)
  have hmax := measurable_cubeMaximal hf
  have hm : Measurable M := (measurable_const.mul hmax).pow_const _
  have hM : (∫⁻ x, M x) ≤ A ^ 2 * (D * ENNReal.ofReal (‖f‖ ^ 2)) := by
    dsimp only [M]
    simp_rw [mul_pow]
    rw [lintegral_const_mul _ (hmax.pow_const _)]
    exact mul_le_mul_right (hd f) _
  have hMf : (∫⁻ x, M x) < ∞ := hM.trans_lt (by dsimp [A]; finiteness)
  have hmfinite : ∀ᵐ x ∂volume, M x < ∞ := ae_lt_top hm hMf.ne
  let F : Space d × ℝ → ℝ := fun z => ‖P K z.2 f z.1‖ ^ (2 : ℕ)
  have hF : Measurable F := (scaleConvolution_measurable K.φ (Lp.aestronglyMeasurable f)).norm.pow_const _
  have htail (r : ℝ) (hr : 0 < r) : μ {z | r < F z} ≤ L * volume {x | r < (M x).toReal} := by
    have hU : volume {x | ENNReal.ofReal r < M x} < ∞ := by
      calc
        _ ≤ volume {x | ENNReal.ofReal r ≤ M x} := measure_mono fun x (hx : ENNReal.ofReal r < M x) => hx.le
        _ ≤ (∫⁻ x, M x) / ENNReal.ofReal r :=
          meas_ge_le_lintegral_div hm.aemeasurable (ENNReal.ofReal_ne_zero_iff.mpr hr)
            ENNReal.ofReal_ne_top
        _ < ∞ := ENNReal.div_lt_top hMf.ne (ENNReal.ofReal_ne_zero_iff.mpr hr)
    have hv : volume {x | ENNReal.ofReal r < M x} = volume {x | r < (M x).toReal} := by
      apply measure_congr
      filter_upwards [hmfinite] with x hx
      exact propext (ENNReal.ofReal_lt_iff_lt_toReal hr.le hx.ne)
    rw [← hv]
    exact paraproduct_superlevel K b L (hc b hb) f A (ENNReal.ofReal_le_ofReal (by linarith))
      r hr hU
  change (∫⁻ z, ‖P K z.2 f z.1‖ₑ ^ (2 : ℕ) ∂μ) ≤
    ENNReal.ofReal H.toReal * cubeBMOENorm b.val ^ 2 * ENNReal.ofReal (‖f‖ ^ 2)
  calc
    _ = ∫⁻ z, ENNReal.ofReal (F z) ∂μ := by simp only [F, ofReal_sq_norm]
    _ = ∫⁻ r in Ioi 0, μ {z | r < F z} :=
      lintegral_eq_lintegral_meas_lt μ (.of_forall fun _ => sq_nonneg _) hF.aemeasurable
    _ ≤ ∫⁻ r in Ioi 0, L * volume {x | r < (M x).toReal} :=
      lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono htail)
    _ = L * ∫⁻ r in Ioi 0, volume {x | r < (M x).toReal} :=
      lintegral_const_mul' _ _ (by dsimp [L]; finiteness)
    _ = L * ∫⁻ x, M x := by
      rw [← lintegral_eq_lintegral_meas_lt volume (.of_forall fun _ => ENNReal.toReal_nonneg)
        hm.ennreal_toReal.aemeasurable]
      congr 1
      exact lintegral_congr_ae (hmfinite.mono fun x hx => ENNReal.ofReal_toReal hx.ne)
    _ ≤ L * (A ^ 2 * (D * ENNReal.ofReal (‖f‖ ^ 2))) := mul_le_mul_right hM _
    _ ≤ _ := by
      rw [ENNReal.ofReal_toReal hH.ne]
      dsimp [H, L]
      calc
        _ = (ENNReal.ofReal C * A ^ 2 * D) * cubeBMOENorm b.val ^ 2 *
            ENNReal.ofReal (‖f‖ ^ 2) := by ac_rfl
        _ ≤ _ := by gcongr; exact le_self_add

end Embedding

section Operator

private abbrev productMeasure (d : ℕ) : Measure (Space d × ℝ) :=
  (volume : Measure (Space d)).prod scaleMeasure

private abbrev ProductL2 (d : ℕ) := Lp ℂ 2 (productMeasure d)

private theorem convolution_add_L2 (H : Kernel d) (hH : tsupport H ⊆ closedBall 0 1)
    {t : ℝ} (ht : 0 < t) (x : Space d) (f g : L2 d) :
    convolution (scale H t) (f + g : L2 d) x =
      convolution (scale H t) f x + convolution (scale H t) g x := by
  rw [convolution_congr_right _ (Lp.coeFn_add f g)]
  let s := closedBall x t
  have hs : MeasurableSet s := measurableSet_closedBall
  iterate 3 rw [convolution_eq_setIntegral H hH ht hs Subset.rfl]
  simp only [Pi.add_apply, mul_add]
  have h (u : L2 d) : IntegrableOn (fun y => scale H t (x - y) * u y) s :=
    reflected_integrableOn H ht x
      (((Lp.memLp u).locallyIntegrable (by norm_num)).integrableOn_isCompact
        (isCompact_closedBall x t))
  exact integral_add (h f) (h g)

private theorem convolution_smul_L2 (H : Kernel d) (t : ℝ) (x : Space d) (c : ℂ) (f : L2 d) :
    convolution (scale H t) (c • f : L2 d) x = c • convolution (scale H t) f x := by
  rw [convolution_congr_right _ (Lp.coeFn_smul c f), convolution_reflected, convolution_reflected,
    ← integral_smul]
  congr 1
  ext y
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- If the squared norm integral is bounded, turn a weighted scale convolution into
a continuous linear map to the product (L^2) space. -/
private theorem exists_weightedConvolutionMap (H : Kernel d) (hH : tsupport H ⊆ closedBall 0 1)
    (w : Space d × ℝ → ℂ) (hw : Measurable w) (c : ℝ) (hc : 0 ≤ c)
    (hbound : ∀ f : L2 d, (∫⁻ z, ‖w z * convolution (scale H z.2) f z.1‖ₑ ^ (2 : ℕ)
      ∂productMeasure d) ≤ ENNReal.ofReal ((c * ‖f‖) ^ 2)) :
    ∃ A : L2 d →L[ℂ] ProductL2 d, ‖A‖ ≤ c ∧ ∀ f : L2 d,
      (A f : Space d × ℝ → ℂ) =ᵐ[productMeasure d]
        fun z => w z * convolution (scale H z.2) f z.1 := by
  let F (f : L2 d) (z : Space d × ℝ) := w z * convolution (scale H z.2) f z.1
  have hF (f : L2 d) : AEStronglyMeasurable (F f) (productMeasure d) :=
    (hw.mul (scaleConvolution_measurable H (Lp.aestronglyMeasurable f))).aestronglyMeasurable
  have hf (f : L2 d) : MemLp (F f) 2 (productMeasure d) := by
    rw [memLp_iff]
    have h := (hbound f).trans_lt ENNReal.ofReal_lt_top
    change (∫⁻ z, ‖F f z‖ₑ ^ (2 : ℕ) ∂productMeasure d) < ∞ at h
    rw [← eLpNorm_two_sq (hF f)] at h
    simpa using h
  let A : L2 d →ₗ[ℂ] ProductL2 d :=
    { toFun := fun f => (hf f).toLp (F f)
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [(hf (f + g)).coeFn_toLp, (hf f).coeFn_toLp, (hf g).coeFn_toLp,
          Lp.coeFn_add ((hf f).toLp (F f)) ((hf g).toLp (F g)), product_scale_pos_ae]
          with z hfg hfz hgz hadd ht
        dsimp only [Pi.add_apply] at hadd
        rw [hadd, hfg, hfz, hgz]
        dsimp only [F]
        rw [convolution_add_L2 H hH ht, mul_add]
      map_smul' := by
        intro a f
        apply Lp.ext
        filter_upwards [(hf (a • f)).coeFn_toLp, (hf f).coeFn_toLp,
          Lp.coeFn_smul a ((hf f).toLp (F f))] with z haf hfz hsmul
        dsimp only [Pi.smul_apply] at hsmul
        rw [RingHom.id_apply, hsmul, haf, hfz]
        dsimp only [F]
        rw [convolution_smul_L2 H]
        simp only [smul_eq_mul]
        ring }
  have hA (f : L2 d) : ‖A f‖ ≤ c * ‖f‖ := by
    have he : ENNReal.ofReal (‖A f‖ ^ 2) = ∫⁻ z, ‖F f z‖ₑ ^ (2 : ℕ) ∂productMeasure d := by
      rw [← L2_lintegral_sq]
      exact lintegral_congr_ae ((hf f).coeFn_toLp.mono
        fun z hz => congrArg (fun a : ℂ => ‖a‖ₑ ^ (2 : ℕ)) hz)
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).1
    have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top (he.symm ▸ hbound f)
    simpa only [ENNReal.toReal_ofReal (sq_nonneg (‖A f‖)),
      ENNReal.toReal_ofReal (sq_nonneg (c * ‖f‖))] using hb
  exact ⟨A.mkContinuous c hA, LinearMap.mkContinuous_norm_le A hc hA, fun f => (hf f).coeFn_toLp⟩

private theorem testAsL2_ae (f : Testing.Test d) :
    (testAsL2 f : Space d → ℂ) =ᵐ[volume] (f : Space d → ℂ) :=
  MemLp.coeFn_toLp _

private theorem exists_paraproduct_operator (K : Kernels d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : Symbol d), cubeBMOENorm b.val < ∞ →
      ∃ T : L2 d →L[ℂ] L2 d, ‖T‖ ≤ C * (cubeBMOENorm b.val).toReal ∧
        (∀ f g : L2 d, Integrable (fun z => pairingIntegrand K b f g z.1 z.2) (productMeasure d) ∧
          ⟪g, T f⟫_ℂ = ∫ t, (∫ x, pairingIntegrand K b f g x t ∂volume) ∂scaleMeasure) ∧
        (∀ f g : Testing.Test d, ⟪testAsL2 g, T (testAsL2 f)⟫_ℂ = pairing K b f g) := by
  obtain ⟨C, hC, hEmbed⟩ := paraproductEmbeddingBound K
  refine ⟨Real.sqrt C, Real.sqrt_pos.2 hC, ?_⟩
  intro b hb
  let W : Space d × ℝ → ℂ := fun z => Q K z.2 b.val z.1
  have hW : Measurable W := scaleConvolution_measurable K.ψ b.property.aestronglyMeasurable
  let c : ℝ := Real.sqrt C * (cubeBMOENorm b.val).toReal
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hA (f : L2 d) :
      (∫⁻ z, ‖W z * P K z.2 f z.1‖ₑ ^ (2 : ℕ) ∂productMeasure d) ≤
        ENNReal.ofReal ((c * ‖f‖) ^ 2) := by
    calc
      _ = ∫⁻ z, ‖P K z.2 f z.1‖ₑ ^ (2 : ℕ) ∂paraproductMeasure K b := by
        have hP : Measurable (fun z : Space d × ℝ => P K z.2 f z.1) :=
          scaleConvolution_measurable K.φ (Lp.aestronglyMeasurable f)
        change _ = ∫⁻ z, ‖P K z.2 f z.1‖ₑ ^ (2 : ℕ) ∂(productMeasure d).withDensity
          (fun z => ENNReal.ofReal (‖W z‖ ^ 2))
        simp_rw [ofReal_sq_norm]
        rw [lintegral_withDensity_eq_lintegral_mul (productMeasure d)
          (hW.enorm.pow_const (2 : ℕ)) (hP.enorm.pow_const (2 : ℕ))]
        simp only [Pi.mul_apply, enorm_mul, mul_pow]
      _ ≤ ENNReal.ofReal C * cubeBMOENorm b.val ^ 2 * ENNReal.ofReal (‖f‖ ^ 2) := hEmbed b hb f
      _ = _ := by
        rw [show (c * ‖f‖) ^ 2 = C * (cubeBMOENorm b.val).toReal ^ 2 * ‖f‖ ^ 2 by
          dsimp [c]; rw [mul_pow, mul_pow, Real.sq_sqrt hC.le]]
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hC.le, ENNReal.ofReal_pow
          ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hb.ne]
  obtain ⟨A, hAb, hAf⟩ := exists_weightedConvolutionMap K.φ K.averaging.2.1 W hW c hc hA
  have hB (g : L2 d) :
      (∫⁻ z : Space d × ℝ, ‖(1 : ℂ) * Q K z.2 g z.1‖ₑ ^ (2 : ℕ) ∂productMeasure d) ≤
        ENNReal.ofReal ((1 * ‖g‖) ^ 2) := by
    simpa only [one_mul] using (square_lintegral K g).le
  obtain ⟨B, hBb, hBf⟩ := exists_weightedConvolutionMap K.ψ K.reproducing.normalized.support
    (fun _ => 1) measurable_const 1 zero_le_one hB
  let T := B.adjoint ∘L A
  have hTb : ‖T‖ ≤ c := by
    calc
      _ ≤ ‖B.adjoint‖ * ‖A‖ := B.adjoint.opNorm_comp_le A
      _ = ‖B‖ * ‖A‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
      _ ≤ 1 * c := mul_le_mul hBb hAb (norm_nonneg _) zero_le_one
      _ = c := one_mul c
  have hrepr (f g : L2 d) :
      (fun z => ⟪B g z, A f z⟫_ℂ) =ᵐ[productMeasure d]
        fun z => pairingIntegrand K b f g z.1 z.2 := by
    filter_upwards [hBf g, hAf f] with z hg hf
    change B g z = 1 * Q K z.2 g z.1 at hg
    change A f z = W z * P K z.2 f z.1 at hf
    change A f z * star (B g z) = _
    rw [hg, hf, one_mul]
    rfl
  have hpair (f g : L2 d) :
      Integrable (fun z => pairingIntegrand K b f g z.1 z.2) (productMeasure d) ∧
      ⟪g, T f⟫_ℂ = ∫ t, (∫ x, pairingIntegrand K b f g x t ∂volume) ∂scaleMeasure := by
    have hi := (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (B g) (A f)).congr (hrepr f g)
    refine ⟨hi, ?_⟩
    change ⟪g, B.adjoint (A f)⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right, MeasureTheory.L2.inner_def,
      integral_congr_ae (hrepr f g)]
    exact integral_prod_symm _ hi
  refine ⟨T, hTb, hpair, ?_⟩
  intro f g
  rw [(hpair (testAsL2 f) (testAsL2 g)).2]
  unfold pairing Specs.FourierAN06.Paraproducts.pairing
  apply integral_congr_ae
  apply Eventually.of_forall
  intro t
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  change Q K t b.val x * P K t (testAsL2 f) x * star (Q K t (testAsL2 g) x) =
      Q K t b.val x * P K t f x * star (Q K t g x)
  rw [show P K t (testAsL2 f) x = P K t f x from
      convolution_congr_right _ (testAsL2_ae f) x,
    show Q K t (testAsL2 g) x = Q K t g x from
      convolution_congr_right _ (testAsL2_ae g) x]

theorem paraproductIntegrable : ParaproductIntegrable := by
  intro d K b hb f g
  obtain ⟨_, _, h⟩ := exists_paraproduct_operator K
  obtain ⟨_, _, hp, _⟩ := h b hb
  exact (hp f g).1

theorem paraproductOperatorBound : ParaproductOperatorBound := by
  intro d K
  obtain ⟨C, hC, h⟩ := exists_paraproduct_operator K
  exact ⟨C, hC, fun b hb => by
    obtain ⟨T, hT, hp, ht⟩ := h b hb
    exact ⟨T, hT, fun f g => (hp f g).2, ht⟩⟩

end Operator

end FourierAN06.Paraproducts
