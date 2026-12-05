import MathGenome.Internal.HarmonicAnalysis01.AN06.Maximal.Comparison
import MathGenome.Internal.HarmonicAnalysis01.AN06.SingularIntegrals.StandardWeakBound
import MathGenome.Internal.HarmonicAnalysis01.AN06.SingularIntegrals.WeakMoment
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.SingularIntegrals.Cotlar
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.MeanInequalitiesPow

open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal

namespace AN06.SingularIntegrals

open AN06.Fourier (Euclidean)
open AN06.Maximal (ballAverage centeredBallMaximal ballAverage_closedBall)
open private ballAverage_le_centered volume_ball_mul volume_ball_eq from MathGenome.Internal.HarmonicAnalysis01.AN06.Maximal.Comparison
open Interpolation (weakSize)

noncomputable section

variable {d : ℕ}

theorem cubeMaximal_norm_rpow_congr :
    Specs.AN06.SingularIntegrals.cubeMaximalNormRpowCongrType := by
  intro d g h heq δ
  funext x
  refine iSup_congr fun Q => iSup_congr fun _ => ?_
  unfold Specs.AN06.Geometry.absAverageValue
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae heq] with y hy
  rw [hy]

private lemma ball_mass_le (f : Euclidean d → ℂ) (x : Euclidean d) {r : ℝ}
    (hr : 0 < r) :
    (∫⁻ y in ball x r, ‖f y‖ₑ) ≤ volume (ball x r) * centeredBallMaximal f x := by
  rw [mul_comm]
  exact (ENNReal.div_le_iff (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne).mp
    (ballAverage_le_centered f x hr)

private lemma shell_coefficient (d : ℕ) (α ε : ℝ) (hε : 0 < ε)
    (A : ℝ≥0) (n : ℕ) :
    let r := (2 : ℝ) ^ n * ε
    ENNReal.ofReal ((A : ℝ) * ε ^ α / r ^ ((d : ℝ) + α)) *
        ENNReal.ofReal (2 * r) ^ d =
      (A : ℝ≥0∞) * (2 : ℝ≥0∞) ^ d * (ENNReal.ofReal ((2 : ℝ) ^ (-α))) ^ n := by
  dsimp only
  have hr : 0 < (2 : ℝ) ^ n * ε := by positivity
  have htwo : (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) := by norm_num
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_pow (by positivity), htwo,
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.rpow_add hr, Real.rpow_natCast,
    Real.mul_rpow (by positivity : 0 ≤ (2 : ℝ) ^ n) hε.le,
    ← Real.rpow_natCast_mul (by norm_num : 0 ≤ (2 : ℝ)),
    ← Real.rpow_natCast ((2 : ℝ) ^ (-α)) n,
    ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)), mul_comm (-α),
    mul_neg, Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ))]
  simp only [mul_pow]
  field_simp

/-- First-variable regularity on the strict exterior, integrated over
dyadic shells centered at the point of truncation. -/
private lemma far_oscillation_lintegral {K : Kernel d} {A : ℝ≥0} {α : ℝ}
    (hα : 0 < α) (hreg : KernelFirstRegularity K α A) :
    ∃ L : ℝ≥0∞, L ≠ ∞ ∧
      ∀ (f : Euclidean d → ℂ) (x z : Euclidean d) {ε : ℝ}, 0 < ε →
        z ∈ ball x (ε / 2) →
        (∫⁻ y in (closedBall x ε)ᶜ, ‖(K x y - K z y) * f y‖ₑ) ≤
          L * centeredBallMaximal f x := by
  let q := ENNReal.ofReal ((2 : ℝ) ^ (-α))
  let V := volume (ball (0 : Euclidean d) 1)
  let D := (A : ℝ≥0∞) * (2 : ℝ≥0∞) ^ d * V
  have hq : q < 1 := by
    rw [show q = _ from rfl, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hα))
  refine ⟨D * (∑' n : ℕ, q ^ n), ENNReal.mul_ne_top ?_
    (tsum_geometric_lt_top.mpr hq).ne, ?_⟩
  · exact ENNReal.mul_ne_top (by finiteness) measure_ball_lt_top.ne
  intro f x z ε hε hz
  let r (n : ℕ) := (2 : ℝ) ^ n * ε
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  let S (n : ℕ) := {y : Euclidean d | ε < dist y x ∧ r n ≤ dist y x ∧ dist y x < r (n+1)}
  have hS (n : ℕ) : MeasurableSet (S n) :=
    (measurableSet_lt measurable_const (measurable_id.dist measurable_const)).inter
      ((measurableSet_le measurable_const (measurable_id.dist measurable_const)).inter
      (measurableSet_lt (measurable_id.dist measurable_const) measurable_const))
  have hcover : (closedBall x ε)ᶜ ⊆ ⋃ n, S n := by
    intro y hy
    have hy' : ε < dist y x := lt_of_not_ge (fun h => hy (mem_closedBall.mpr h))
    obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near
      ((le_div_iff₀ hε).mpr (by simpa using hy'.le)) (show (1 : ℝ) < 2 by norm_num)
    exact mem_iUnion.mpr ⟨n, hy', (le_div_iff₀ hε).mp hn, (div_lt_iff₀ hε).mp hn'⟩
  let G (y : Euclidean d) := ‖(K x y - K z y) * f y‖ₑ
  have hterm (n : ℕ) : (∫⁻ y in S n, G y) ≤ (D * q ^ n) * centeredBallMaximal f x := by
    let c := ENNReal.ofReal ((A : ℝ) * ε ^ α / (r n) ^ ((d : ℝ) + α))
    have hc : c ≠ ∞ := ENNReal.ofReal_ne_top
    have hsub : S n ⊆ ball x (r (n+1)) := fun _ hy => hy.2.2
    have hz' : ‖x - z‖ < ε / 2 := by
      simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hz
    calc
      _ ≤ ∫⁻ y in S n, c * ‖f y‖ₑ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (hS n)] with y hy
        have hy' : ε < ‖x - y‖ := by
          simpa [dist_eq_norm, norm_sub_rev] using hy.1
        have hxy : x ≠ y := sub_ne_zero.mp (norm_pos_iff.mp (hε.trans hy'))
        have hyn : r n ≤ ‖x - y‖ := by
          simpa [dist_eq_norm, norm_sub_rev] using hy.2.1
        dsimp only [G]
        rw [enorm_mul, ← ofReal_norm (K x y - K z y)]
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        exact (hreg x y z hxy (by linarith)).trans
          (div_le_div₀
            (by positivity)
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (norm_nonneg _) (by linarith) hα.le) A.coe_nonneg)
            (Real.rpow_pos_of_pos (hr n) _)
            (Real.rpow_le_rpow (hr n).le hyn (by positivity)))
      _ = c * ∫⁻ y in S n, ‖f y‖ₑ := lintegral_const_mul' c _ hc
      _ ≤ c * (volume (ball x (r (n+1))) * centeredBallMaximal f x) :=
        mul_le_mul' le_rfl ((lintegral_mono_set hsub).trans (ball_mass_le f x (hr _)))
      _ = _ := by
        have hrnext : r (n+1) = 2 * r n := by dsimp only [r]; rw [pow_succ]; ring
        rw [hrnext, volume_ball_eq x (by positivity : 0 < 2 * r n), ← mul_assoc,
          ← mul_assoc, show c * ENNReal.ofReal (2 * r n) ^ d = _ from
            shell_coefficient d α ε hε A n]
        dsimp only [D, V, q]
        ac_rfl
  calc
    _ ≤ ∫⁻ y in ⋃ n, S n, G y := lintegral_mono_set hcover
    _ ≤ ∑' n, ∫⁻ y in S n, G y := lintegral_iUnion_le S G
    _ ≤ ∑' n : ℕ, (D * q ^ n) * centeredBallMaximal f x := ENNReal.tsum_le_tsum hterm
    _ = _ := by rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]

private lemma kernel_section_measurable {K : Kernel d} (hK : KernelMeasurable K)
    (x : Euclidean d) : Measurable (K x) := by
  have hm : Measurable (zeroDiagonal K x) :=
    ((kernelMeasurable_iff K).mp hK).comp (measurable_const.prodMk measurable_id)
  have hpatch : Measurable fun y => if y = x then K x x else zeroDiagonal K x y :=
    Measurable.ite (measurableSet_singleton x) measurable_const hm
  convert hpatch using 1
  funext y
  by_cases h : y = x
  · subst y
    simp
  · simp [h, zeroDiagonal, Specs.AN06.SingularIntegrals.zeroDiagonal, Ne.symm h]

private lemma kernel_integrable_exterior {K : Kernel d} {A : ℝ≥0}
    (hm : KernelMeasurable K) (hsize : KernelSize K A)
    {f : Euclidean d → ℂ} (hf : Integrable f volume)
    {p : Euclidean d} {E : Set (Euclidean d)} (hE : MeasurableSet E)
    {r : ℝ} (hr : 0 < r) (hsep : ∀ y ∈ E, r ≤ ‖p - y‖) :
    IntegrableOn (fun y => K p y * f y) E volume := by
  have hdom := (hf.norm.const_mul ((A : ℝ) / r ^ d)).integrableOn (s := E)
  apply hdom.mono' (((kernel_section_measurable hm p).aestronglyMeasurable.mul
    hf.aestronglyMeasurable).restrict)
  filter_upwards [ae_restrict_mem hE] with y hy
  have hpy : p ≠ y := sub_ne_zero.mp (norm_pos_iff.mp (hr.trans_le (hsep y hy)))
  change ‖K p y * f y‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right
    ((hsize p y hpy).trans (div_le_div₀ A.coe_nonneg le_rfl
      (pow_pos hr _) (pow_le_pow_left₀ hr.le (hsep y hy) _))) (norm_nonneg _)

/-- For each fixed cutoff, the far input has a compact a.e. support
disjoint from the smaller ball where the comparison is made. -/
private lemma ae_far_oscillation {T : Operator d} {K : Kernel d} {α : ℝ} {A : ℝ≥0}
    (hK : StandardKernel T K α A)
    {f : Euclidean d → ℂ} (hf : Integrable f volume) (hcf : HasCompactSupport f)
    (x : Euclidean d) {ε : ℝ} (hε : 0 < ε)
    (h₂ : MemLp ((closedBall x ε)ᶜ.indicator f) 2 volume)
    (L : ℝ≥0∞)
    (hosc : ∀ z ∈ ball x (ε / 2),
      (∫⁻ y in (closedBall x ε)ᶜ, ‖(K x y - K z y) * f y‖ₑ) ≤ L) :
    ∀ᵐ z ∂volume.restrict (ball x (ε / 2)),
      ‖radialTruncation K f ε x - T (h₂.toLp _) z‖ₑ ≤ L := by
  let E := (closedBall x ε)ᶜ
  have hE : MeasurableSet E := isClosed_closedBall.measurableSet.compl
  let S := tsupport f ∩ (ball x ε)ᶜ
  have hS : IsCompact S := hcf.inter_right isOpen_ball.isClosed_compl
  have hzero : ∀ᵐ y ∂volume, y ∉ S → E.indicator f y = 0 := by
    refine ae_of_all _ fun y hy => ?_
    by_cases hyE : y ∈ E
    · have hyB : y ∉ ball x ε := fun h => hyE (ball_subset_closedBall h)
      rw [indicator_of_mem hyE]
      exact image_eq_zero_of_notMem_tsupport (fun h => hy ⟨h, hyB⟩)
    · exact indicator_of_notMem hyE _
  have hrep := hK.offSupport (E.indicator f) h₂ S hS hzero
  filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hrep] with z hz hrepz
  have hz' : dist z x < ε / 2 := mem_ball.mp hz
  have hzS : z ∉ S := fun h => h.2 (mem_ball.mpr (by linarith))
  have hprod : (fun y => K z y * E.indicator f y) =
      E.indicator (fun y => K z y * f y) := by
    funext y
    by_cases hy : y ∈ E <;> simp [hy]
  rw [hrepz hzS, hprod, integral_indicator hE]
  have hcut : {y : Euclidean d | ε < ‖x - y‖} = E := by
    ext y
    simp [E, mem_closedBall, dist_eq_norm, norm_sub_rev]
  change ‖(∫ y in {y | ε < ‖x - y‖}, K x y * f y) - ∫ y in E, K z y * f y‖ₑ ≤ L
  rw [hcut]
  have hdist (y : Euclidean d) (hy : y ∈ E) : ε < dist y x :=
    lt_of_not_ge (fun h => hy (mem_closedBall.mpr h))
  have hxint := kernel_integrable_exterior hK.measurable hK.size hf hE hε
    (p := x) (fun y hy => by simpa [dist_eq_norm, norm_sub_rev] using (hdist y hy).le)
  have hzint := kernel_integrable_exterior hK.measurable hK.size hf hE
    (show 0 < ε / 2 by positivity) (p := z) (fun y hy => by
      rw [← dist_eq_norm]
      have htri := dist_triangle y z x
      rw [dist_comm y z] at htri
      linarith [hdist y hy])
  rw [← integral_sub hxint hzint]
  simp_rw [← sub_mul]
  exact (enorm_integral_le_lintegral_enorm _).trans (hosc z hz)

/-- The weak distribution bound on the initial domain controls the
weak size used by the normalized moment estimate. -/
private lemma weakSize_apply_le {T : Operator d} {C : ℝ≥0}
    (hT : P102.U2.CZWeak.CoreBound T C) (f : Euclidean d → ℂ)
    (h₁ : MemLp f 1 volume) (h₂ : MemLp f 2 volume) :
    weakSize volume 1 (fun z => T (h₂.toLp f) z) ≤ (C : ℝ≥0∞) * eLpNorm f 1 volume := by
  change (⨆ t : ℝ, ⨆ (_ : 0 < t),
    ENNReal.ofReal t * P102.U2.distribution volume (fun z => T (h₂.toLp f) z) t ^
      (1 / (1 : ℝ))) ≤ _
  refine iSup₂_le fun t ht => ?_
  rw [div_one, ENNReal.rpow_one]
  calc
    _ ≤ ENNReal.ofReal t * (ENNReal.ofReal ((C : ℝ) / t) * eLpNorm f 1 volume) :=
      mul_le_mul' le_rfl (hT f h₁ h₂ t ht)
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul ht.le,
        show t * ((C : ℝ) / t) = C by field_simp, ENNReal.ofReal_coe_nnreal]

private lemma local_input_mass (f : Euclidean d → ℂ) (hf : MemLp f 1 volume)
    (x : Euclidean d) {ε : ℝ} (hε : 0 < ε) :
    eLpNorm ((closedBall x ε).indicator f) 1 volume / volume (ball x (ε / 2)) ≤
      (2 : ℝ≥0∞) ^ d * centeredBallMaximal f x := by
  have hB₀ := (measure_ball_pos volume x (show 0 < ε / 2 by positivity)).ne'
  have hBfin : volume (ball x (ε / 2)) ≠ ∞ := measure_ball_lt_top.ne
  have hball : volume (ball x ε) =
      (2 : ℝ≥0∞) ^ d * volume (ball x (ε / 2)) := by
    simpa only [show 2 * (ε / 2) = ε by ring, show ENNReal.ofReal 2 = 2 by norm_num]
      using volume_ball_mul x x (r := ε / 2) (a := 2) (by norm_num)
  have hclosed : volume (closedBall x ε) = volume (ball x ε) := by
    apply measure_congr
    apply ae_eq_set.mpr
    constructor
    · rw [closedBall_sdiff_ball]
      exact Measure.addHaar_sphere_of_ne_zero volume x hε.ne'
    · rw [sdiff_eq_empty.mpr ball_subset_closedBall, measure_empty]
  rw [eLpNorm_indicator_eq_eLpNorm_restrict isClosed_closedBall.measurableSet.nullMeasurableSet,
    eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable.restrict]
  apply (ENNReal.div_le_iff hB₀ hBfin).mpr
  calc
    _ = ballAverage f x ε * volume (closedBall x ε) := by
      rw [ballAverage_closedBall f x hε,
        ENNReal.div_mul_cancel (by rw [hclosed]; exact (measure_ball_pos volume x hε).ne')
          measure_closedBall_lt_top.ne]
    _ ≤ centeredBallMaximal f x * volume (closedBall x ε) :=
      mul_le_mul' (ballAverage_le_centered f x hε) le_rfl
    _ = _ := by rw [hclosed, hball]; ac_rfl

private lemma average_rpow_triangle {E : Set (Euclidean d)}
    (hE₀ : volume E ≠ 0) (hEfin : volume E ≠ ∞)
    {a : ℂ} {g h : Euclidean d → ℂ} {D : ℝ≥0∞} {δ : ℝ}
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hg : AEMeasurable (fun y => ‖g y‖ₑ) (volume.restrict E))
    (hbound : ∀ᵐ y ∂volume.restrict E, ‖a‖ₑ ≤ ‖g y‖ₑ + ‖h y‖ₑ + D) :
    ‖a‖ₑ ^ δ ≤ (∫⁻ y in E, ‖g y‖ₑ ^ δ) / volume E +
      (∫⁻ y in E, ‖h y‖ₑ ^ δ) / volume E + D ^ δ := by
  calc
    _ = (∫⁻ _ in E, ‖a‖ₑ ^ δ) / volume E := by
      rw [setLIntegral_const, ENNReal.mul_div_cancel_right hE₀ hEfin]
    _ ≤ (∫⁻ y in E, (‖g y‖ₑ ^ δ + ‖h y‖ₑ ^ δ) + D ^ δ) / volume E := by
      apply ENNReal.div_le_div_right _ _
      apply lintegral_mono_ae
      filter_upwards [hbound] with y hy
      exact (ENNReal.rpow_le_rpow hy hδ).trans
        ((ENNReal.rpow_add_le_add_rpow _ _ hδ hδ₁).trans
          (add_le_add (ENNReal.rpow_add_le_add_rpow _ _ hδ hδ₁) le_rfl))
    _ = _ := by
      rw [lintegral_add_right (fun y => ‖g y‖ₑ ^ δ + ‖h y‖ₑ ^ δ)
        (g := fun _ => D ^ δ) measurable_const, lintegral_add_left' (hg.pow_const δ),
        setLIntegral_const, ENNReal.add_div, ENNReal.add_div,
        ENNReal.mul_div_cancel_right hE₀ hEfin]

private lemma ofReal_norm_rpow (u : ℂ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ENNReal.ofReal (‖u‖ ^ δ) = ‖u‖ₑ ^ δ := by
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hδ, ofReal_norm]

private lemma norm_real_rpow_enorm (u : ℂ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ‖((‖u‖ ^ δ : ℝ) : ℂ)‖ₑ = ‖u‖ₑ ^ δ := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), ofReal_norm_rpow u hδ]

/-- The Cotlar inequality for the common radial truncations and cube maximal
function, with the L² action on smooth compactly supported test functions. -/
theorem cotlar_inequality : Specs.AN06.SingularIntegrals.cotlarInequalityType := by
  intro d hd T K α A hK δ hδ hδ₁
  obtain ⟨weakConstant, hweak⟩ := standard_weak_extension
  let Cw := weakConstant d α A ‖T‖₊
  have hw : P102.U2.CZWeak.CoreBound T Cw :=
    (hweak d hd T K α A hK.alpha_pos hK.alpha_le_one hK.measurable hK.offSupport
      hK.size hK.secondRegularity).1
  obtain ⟨L, hL, hosc⟩ := far_oscillation_lintegral hK.alpha_pos hK.firstRegularity
  obtain ⟨B, _, _, hBfin, _, _, hcomp⟩ := AN06.Maximal.centeredBall_cube_maximal_comparison hd
  let N := (Cw : ℝ≥0∞) * (2 : ℝ≥0∞) ^ d * B
  let F := L * B
  let P := ENNReal.ofReal (1 / (1 - δ))
  let D := 1 + (B + P * N ^ δ + F ^ δ)
  have hN : N ≠ ∞ := ENNReal.mul_ne_top (by finiteness) hBfin.ne
  have hF : F ≠ ∞ := ENNReal.mul_ne_top hL hBfin.ne
  have hD : D ≠ ∞ := by
    dsimp only [D]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
      ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hBfin.ne,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg hδ.le hN)⟩,
        ENNReal.rpow_ne_top_of_nonneg hδ.le hF⟩⟩
  let C := D ^ (1 / δ)
  have hC : C ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hD
  have hCcoe : (C.toNNReal : ℝ≥0∞) = C := ENNReal.coe_toNNReal hC
  have hCpos : 0 < C := by
    have hDpos : 0 < D := lt_of_lt_of_le zero_lt_one le_self_add
    exact ENNReal.rpow_pos hDpos hD
  have hroot (u : ℝ≥0∞) : (u ^ (1 / δ)) ^ δ = u := by
    rw [← ENNReal.rpow_mul, show (1 / δ) * δ = 1 by field_simp, ENNReal.rpow_one]
  refine ⟨C.toNNReal, ?_, ?_⟩
  · exact ENNReal.coe_pos.mp (hCcoe ▸ hCpos)
  intro f hf hcf x
  let hf₂ : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hcf
  let tf := T (hf₂.toLp f)
  let g (y : Euclidean d) : ℂ := ((‖tf y‖ ^ δ : ℝ) : ℂ)
  let U := Specs.AN06.Geometry.cubeMaximalValue g x
  let M := Specs.AN06.Geometry.cubeMaximalValue f x
  change maximalTruncation K f x ≤ (C.toNNReal : ℝ≥0∞) * (U ^ (1 / δ) + M)
  rw [hCcoe]
  have hMf : centeredBallMaximal f x ≤ B * M := (hcomp f x).1
  have hMg : centeredBallMaximal g x ≤ B * U := (hcomp g x).1
  have hfi : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hcf
  have hf₁ : MemLp f 1 volume := memLp_one_iff_integrable.mpr hfi
  refine iSup₂_le fun ε hε => ?_
  let E := closedBall x ε
  let b := ball x (ε / 2)
  let f₁ := E.indicator f
  let f₂ := Eᶜ.indicator f
  have hE : MeasurableSet E := isClosed_closedBall.measurableSet
  have hb : MeasurableSet b := measurableSet_ball
  have hb₀ : 0 < volume b := measure_ball_pos volume x (by positivity)
  have hbfin : volume b < ∞ := measure_ball_lt_top
  have h₁₁ : MemLp f₁ 1 volume := hf₁.indicator hE.nullMeasurableSet
  have h₁₂ : MemLp f₁ 2 volume := hf₂.indicator hE.nullMeasurableSet
  have h₂₂ : MemLp f₂ 2 volume := hf₂.indicator hE.compl.nullMeasurableSet
  let t₁ := T (h₁₂.toLp f₁)
  let t₂ := T (h₂₂.toLp f₂)
  have hsplit : f₁ + f₂ = f := by
    funext y
    by_cases hy : y ∈ E <;> simp [f₁, f₂, Pi.add_apply, hy]
  have hTsplit : tf = t₁ + t₂ := by
    have : hf₂.toLp f = h₁₂.toLp f₁ + h₂₂.toLp f₂ := by
      rw [← MemLp.toLp_add]
      exact MemLp.toLp_congr _ _ (ae_of_all _ (congrFun hsplit.symm))
    exact (congrArg T this).trans (map_add T _ _)
  have hfar : ∀ᵐ z ∂volume.restrict b, ‖radialTruncation K f ε x - t₂ z‖ₑ ≤ F * M := by
    apply ae_far_oscillation hK hfi hcf x hε h₂₂
    intro z hz
    exact (hosc f x z hε hz).trans
      (by dsimp only [F]; rw [mul_assoc]; exact mul_le_mul' le_rfl hMf)
  have htriangle : ∀ᵐ z ∂volume.restrict b,
      ‖radialTruncation K f ε x‖ₑ ≤ ‖tf z‖ₑ + ‖t₁ z‖ₑ + F * M := by
    filter_upwards [hfar, ae_restrict_of_ae (hTsplit ▸ Lp.coeFn_add t₁ t₂)] with z hz heq
    have hnear : ‖t₂ z‖ₑ ≤ ‖tf z‖ₑ + ‖t₁ z‖ₑ := by
      have hsub : t₂ z = tf z - t₁ z := by
        rw [heq]
        simp [Pi.add_apply]
      rw [hsub]
      exact enorm_sub_le
    calc
      ‖radialTruncation K f ε x‖ₑ =
          ‖(radialTruncation K f ε x - t₂ z) + t₂ z‖ₑ := by rw [sub_add_cancel]
      _ ≤ ‖radialTruncation K f ε x - t₂ z‖ₑ + ‖t₂ z‖ₑ := enorm_add_le _ _
      _ ≤ _ := by rw [add_comm]; exact add_le_add hnear hz
  have hmoment := average_rpow_triangle hb₀.ne' hbfin.ne hδ.le hδ₁.le
    (Lp.aestronglyMeasurable tf).enorm.restrict htriangle
  have hmain : (∫⁻ z in b, ‖tf z‖ₑ ^ δ) / volume b ≤ B * U := by
    have heq : (∫⁻ z in b, ‖tf z‖ₑ ^ δ) / volume b = ballAverage g x (ε / 2) := by
      change _ = (∫⁻ z in b, ‖g z‖ₑ) / volume b
      simp only [g, norm_real_rpow_enorm _ hδ.le]
    rw [heq]
    exact (ballAverage_le_centered g x (by positivity)).trans hMg
  have hlocal : weakSize volume 1 (fun z => t₁ z) / volume b ≤ N * M := by
    calc
      _ ≤ ((Cw : ℝ≥0∞) * eLpNorm f₁ 1 volume) / volume b :=
        ENNReal.div_le_div_right (weakSize_apply_le hw f₁ h₁₁ h₁₂) _
      _ = (Cw : ℝ≥0∞) * (eLpNorm f₁ 1 volume / volume b) := mul_div_assoc _ _ _
      _ ≤ (Cw : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ d * centeredBallMaximal f x) :=
        mul_le_mul' le_rfl (local_input_mass f hf₁ x hε)
      _ ≤ N * M := by
        simp only [N, mul_assoc]
        exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hMf)
  have hmoment_local : (∫⁻ z in b, ‖t₁ z‖ₑ ^ δ) / volume b ≤ P * (N * M) ^ δ := by
    have hv := localWeakL1Moment volume (fun z => t₁ z)
      (Lp.aestronglyMeasurable t₁).norm.aemeasurable δ hδ hδ₁ b hb hb₀ hbfin
    simp only [ofReal_norm_rpow _ hδ.le] at hv
    exact hv.trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hlocal hδ.le))
  let R := U ^ (1 / δ) + M
  have hUR : U ≤ R ^ δ := by
    rw [← hroot U]
    exact ENNReal.rpow_le_rpow (by simp [R]) hδ.le
  have hMR : M ^ δ ≤ R ^ δ := ENNReal.rpow_le_rpow (by simp [R]) hδ.le
  apply (ENNReal.rpow_le_rpow_iff hδ).mp
  change ‖radialTruncation K f ε x‖ₑ ^ δ ≤ (C * R) ^ δ
  rw [ENNReal.mul_rpow_of_nonneg _ _ hδ.le, show C ^ δ = D from hroot D]
  calc
    _ ≤ B * U + P * (N * M) ^ δ + (F * M) ^ δ :=
      hmoment.trans (add_le_add (add_le_add hmain hmoment_local) le_rfl)
    _ ≤ (B + P * N ^ δ + F ^ δ) * R ^ δ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hδ.le, ENNReal.mul_rpow_of_nonneg F _ hδ.le,
        ← mul_assoc, add_mul, add_mul]
      exact add_le_add (add_le_add (mul_le_mul' le_rfl hUR) (mul_le_mul' le_rfl hMR))
        (mul_le_mul' le_rfl hMR)
    _ ≤ D * R ^ δ := mul_le_mul' (le_add_of_nonneg_left (show (0 : ℝ≥0∞) ≤ 1 from zero_le)) le_rfl

end

end AN06.SingularIntegrals
