import MathGenome.Internal.HarmonicAnalysis01.AN06.SingularIntegrals.Kernels
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.SingularIntegrals.StandardWeakBound
import MathGenome.Internal.FourierSobolev.P102.U2.CZWeakExtension

/-!
# The weak endpoint for standard kernels

The mean of each bad piece vanishes. Off its enlarged support, the
second-variable difference has a uniformly integrable radial majorant.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace AN06.SingularIntegrals

open AN06.Fourier (Euclidean L2)
open ExpandedFA.SingularIntegrals
open ExpandedFA.SingularIntegrals.CZWeak
open P102.U2.CZWeak (CoreBound)

noncomputable section

private def tailConstant (d : ℕ) (α : ℝ) : ℝ≥0 :=
  Real.toNNReal ((d : ℝ) * volume.real (Metric.ball (0 : Euclidean d) 1) / α)

/-- The factor `R ^ α` from the oscillation on a ball cancels the radial
tail factor `R ^ (-α)`. The computation uses the native normalization of Lebesgue measure. -/
private lemma radial_tail_lintegral {d : ℕ} (hd : 0 < d) {α R : ℝ}
    (hα : 0 < α) (hR : 0 < R) :
    (∫⁻ z : Euclidean d, ENNReal.ofReal
      ((Ioi R).indicator (fun r : ℝ => r ^ (-(d : ℝ) - α)) ‖z‖)) =
        ENNReal.ofReal (R ^ (-α)) * (tailConstant d α : ℝ≥0∞) := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let g : ℝ → ℝ := (Ioi R).indicator (fun r : ℝ => r ^ (-(d : ℝ) - α))
  let k : ℝ → ℝ := (Ioi R).indicator (fun r : ℝ => r ^ (-1 - α))
  have hweight (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) : r ^ (d - 1) * g r = k r := by
    by_cases h : r ∈ Ioi R
    · simp only [g, k, indicator_of_mem h]
      rw [← Real.rpow_natCast, ← Real.rpow_add hr, Nat.cast_sub (by omega : 1 ≤ d)]
      push_cast
      congr 1
      ring
    · simp [g, k, h]
  have hk : IntegrableOn k (Ioi 0) :=
    ((integrableOn_Ioi_rpow_of_lt (by linarith : -1 - α < -1) hR).integrable_indicator
      measurableSet_Ioi).integrableOn
  have hi : Integrable (fun z : Euclidean d => g ‖z‖) volume := by
    rw [integrable_fun_norm_addHaar volume]
    simpa [Euclidean, Specs.AN06.Fourier.Euclidean, smul_eq_mul] using
      (hk.congr_fun (fun r hr => (hweight r hr).symm) measurableSet_Ioi)
  have hn : ∀ r, 0 ≤ g r :=
    fun r => indicator_nonneg (fun u hu =>
      Real.rpow_nonneg (hR.le.trans (show R ≤ u from le_of_lt hu)) _) r
  change (∫⁻ z : Euclidean d, ENNReal.ofReal (g ‖z‖)) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z => hn ‖z‖),
    integral_fun_norm_addHaar volume]
  simp only [Euclidean, Specs.AN06.Fourier.Euclidean, finrank_euclideanSpace,
    Fintype.card_fin, smul_eq_mul, nsmul_eq_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi hweight]
  dsimp only [k]
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    Set.inter_eq_left.mpr (Ioi_subset_Ioi hR.le),
    integral_Ioi_rpow_of_lt (by linarith : -1 - α < -1) hR,
    show -1 - α + 1 = -α by ring, neg_div_neg_eq,
    tailConstant, ← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal _ (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- Integral control of the second-variable difference on the exterior of
twice the supporting ball. -/
private lemma kernel_difference_lintegral {d : ℕ} (hd : 0 < d) {K : Kernel d}
    {α : ℝ} {A : ℝ≥0} (hα : 0 < α) (hK : KernelSecondRegularity K α A)
    (c y : Euclidean d) {R : ℝ} (hR : 0 < R) (hy : y ∈ Metric.closedBall c R) :
    (∫⁻ x in (Metric.closedBall c (2 * R))ᶜ, ‖K x y - K x c‖ₑ) ≤
      ((A * tailConstant d α : ℝ≥0) : ℝ≥0∞) := by
  let g : Euclidean d → ℝ≥0∞ := fun z =>
    ENNReal.ofReal ((Ioi R).indicator (fun r : ℝ => r ^ (-(d : ℝ) - α)) ‖z‖)
  have hg : Measurable g := (ENNReal.measurable_ofReal.comp
    ((measurable_id.pow_const _).indicator measurableSet_Ioi)).comp measurable_norm
  have hy' : ‖c - y‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hy
  let E := (Metric.closedBall c (2 * R))ᶜ
  have hE : MeasurableSet E := Metric.isClosed_closedBall.measurableSet.compl
  calc
    (∫⁻ x in E, ‖K x y - K x c‖ₑ) ≤
        ∫⁻ x in E, ENNReal.ofReal ((A : ℝ) * R ^ α) * g (x - c) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hE] with x hx
      have hx' : 2 * R < ‖x - c‖ := by
        simpa [E, Metric.mem_closedBall, dist_eq_norm] using hx
      have hxc : 0 < ‖x - c‖ := (show 0 < 2 * R by positivity).trans hx'
      have hRxc : ‖x - c‖ ∈ Ioi R := lt_trans (by linarith) hx'
      rw [← ofReal_norm, show ‖K x y - K x c‖ = ‖K x c - K x y‖ from norm_sub_rev _ _]
      simp only [g, indicator_of_mem hRxc]
      rw [← ENNReal.ofReal_mul (by positivity), show -(d : ℝ) - α = -((d : ℝ) + α) by ring,
        Real.rpow_neg hxc.le, ← div_eq_mul_inv]
      apply ENNReal.ofReal_le_ofReal
      exact (hK x c y (sub_ne_zero.mp (norm_pos_iff.mp hxc)) (by linarith)).trans
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hy' hα.le) A.coe_nonneg)
          (by positivity))
    _ ≤ ∫⁻ x, ENNReal.ofReal ((A : ℝ) * R ^ α) * g (x - c) :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := by
      have hg' : Measurable (fun x => g (x - c)) := hg.comp (measurable_id.sub_const c)
      have htranslate : (∫⁻ x, g (x - c)) = ∫⁻ z, g z :=
        (measurePreserving_sub_right (volume : Measure (Euclidean d)) c).lintegral_comp hg
      rw [lintegral_const_mul _ hg', htranslate]
      change ENNReal.ofReal ((A : ℝ) * R ^ α) * (∫⁻ z, g z) = _
      rw [show (∫⁻ z, g z) = _ from radial_tail_lintegral hd hα hR,
        ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_assoc,
        ← Real.rpow_add hR, add_neg_cancel, Real.rpow_zero, mul_one,
        ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul]

/-- Mean-zero inputs have a uniform exterior L¹ bound. Tonelli first
gives integrability of the subtracted kernel against the bad piece. -/
private lemma cancellation_outside_support_ball {d : ℕ} (hd : 0 < d)
    {T : Operator d} {K : Kernel d} {α : ℝ} {A : ℝ≥0} (hα : 0 < α)
    (hm : Measurable (Function.uncurry K)) (hrep : OffSupport T K)
    (hreg : KernelSecondRegularity K α A)
    (c : Euclidean d) {R : ℝ} (hR : 0 < R)
    (b : Euclidean d → ℂ) (hb : Integrable b volume) (h2 : MemLp b 2 volume)
    (hs : ∀ᵐ y ∂volume, y ∉ Metric.closedBall c R → b y = 0)
    (hz : (∫ y, b y) = 0) :
    eLpNorm (T (h2.toLp b) : Euclidean d → ℂ) 1
      (volume.restrict (Metric.closedBall c (2 * R))ᶜ) ≤
        ((A * tailConstant d α : ℝ≥0) : ℝ≥0∞) * eLpNorm b 1 volume := by
  let E := (Metric.closedBall c (2 * R))ᶜ
  let μ : Measure (Euclidean d) := volume.restrict E
  let H : Euclidean d × Euclidean d → ℂ := fun p => (K p.1 p.2 - K p.1 c) * b p.2
  let D : ℝ≥0∞ := ↑(A * tailConstant d α)
  have hH : AEStronglyMeasurable H (μ.prod volume) := by
    have hdiff : Measurable (fun p : Euclidean d × Euclidean d => K p.1 p.2 - K p.1 c) :=
      hm.sub (hm.comp (measurable_fst.prodMk measurable_const))
    exact hdiff.aestronglyMeasurable.mul
      (hb.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := volume)))
  have htotal : (∫⁻ x, ∫⁻ y, ‖H (x, y)‖ₑ ∂volume ∂μ) ≤ D * eLpNorm b 1 volume := by
    rw [lintegral_lintegral_swap hH.enorm,
      eLpNorm_one_eq_lintegral_enorm hb.aestronglyMeasurable,
      ← lintegral_const_mul'' _ hb.aestronglyMeasurable.enorm]
    apply lintegral_mono_ae
    filter_upwards [hs] with y hy
    by_cases hyS : y ∈ Metric.closedBall c R
    · simp only [H, enorm_mul]
      rw [lintegral_mul_const' _ _ (by simp)]
      exact mul_le_mul' (kernel_difference_lintegral hd hα hreg c y hR hyS) le_rfl
    · simp [H, hy hyS]
  have hiH : Integrable H (μ.prod volume) := by
    refine ⟨hH, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ hH.enorm]
    exact htotal.trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top (memLp_one_iff_integrable.mpr hb).eLpNorm_lt_top)
  have hformula := hrep b h2 (Metric.closedBall c R) (isCompact_closedBall c R) hs
  have heq : ∀ᵐ x ∂μ, T (h2.toLp b) x = ∫ y, H (x, y) := by
    filter_upwards [hiH.prod_right_ae, ae_restrict_of_ae hformula,
      ae_restrict_mem (Metric.isClosed_closedBall.measurableSet.compl)] with x hx hrepX hxE
    have hxS : x ∉ Metric.closedBall c R :=
      fun hxS => hxE (Metric.closedBall_subset_closedBall (by linarith) hxS)
    have hc : Integrable (fun y => K x c * b y) := hb.const_mul _
    rw [hrepX hxS]
    have hsplit : (fun y => K x y * b y) = fun y => H (x, y) + K x c * b y := by
      funext y
      dsimp [H]
      ring
    rw [hsplit, integral_add hx hc, integral_const_mul, hz, mul_zero, add_zero]
  rw [eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable _).restrict]
  refine le_trans (lintegral_mono_ae ?_) htotal
  filter_upwards [heq] with x hx
  rw [hx]
  exact enorm_integral_le_lintegral_enorm _

/-- Sum the exterior bounds on the common exterior, and use lower
semicontinuity there for the image of the L² sum. -/
private lemma bad_series_bound {d : ℕ} (hd : 0 < d)
    {T : Operator d} {K : Kernel d} {α : ℝ} {A : ℝ≥0} (hα : 0 < α)
    (hm : Measurable (Function.uncurry K)) (hrep : OffSupport T K)
    (hreg : KernelSecondRegularity K α A)
    {f g : Euclidean d → ℂ} {t : ℝ} {Q : Set (CZ.DyadicCube d)}
    (hD : CZ.Decomposition f t Q g) (hf2 : MemLp f 2 volume) :
    ∃ hg2 : MemLp g 2 volume,
      eLpNorm (T (hf2.toLp f - hg2.toLp g) : Euclidean d → ℂ) 1
        (volume.restrict (⋃ q : Q, enlargedCube q.1)ᶜ) ≤
          (2 * ((A * tailConstant d α : ℝ≥0) : ℝ≥0∞)) * eLpNorm f 1 volume := by
  classical
  obtain ⟨hg2, hb2, _, hs⟩ := hD.series_two hf2
  let E := (⋃ q : Q, enlargedCube q.1)ᶜ
  let D : ℝ≥0∞ := ↑(A * tailConstant d α)
  let u : Q → L2 d := fun q => T ((hb2 q).toLp (CZ.badPiece f q.1))
  have hu : HasSum u (T (hf2.toLp f - hg2.toLp g)) := by
    simpa only [MemLp.toLp_sub hf2 hg2] using T.hasSum hs
  have hp (q : Q) : eLpNorm (u q : Euclidean d → ℂ) 1 (volume.restrict E) ≤
      D * eLpNorm (CZ.badPiece f q.1) 1 volume := by
    have hsupp : ∀ᵐ y ∂volume, y ∉ Metric.closedBall (cubeCenter q.1) (cubeRadius q.1) →
        CZ.badPiece f q.1 y = 0 :=
      ae_of_all _ fun y hy => not_not.mp (fun hn =>
        hy (cube_subset_closedBall _ (hD.bad_support q hn)))
    have hsub : E ⊆ (Metric.closedBall (cubeCenter q.1) (2 * cubeRadius q.1))ᶜ :=
      fun _ hx hball => hx (mem_iUnion.mpr ⟨q, closedBall_subset_enlargedCube _ hball⟩)
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)).trans
      (cancellation_outside_support_ball hd hα hm hrep hreg _ (cubeRadius_pos q.1) _
        (hD.bad_integrable q) (hb2 q) hsupp (hD.bad_mean q))
  refine ⟨hg2, eLpNorm_one_le_of_hasSum_L2 u _ hu E _ (fun s => ?_)⟩
  calc
    eLpNorm (∑ q ∈ s, (u q : Euclidean d → ℂ)) 1 (volume.restrict E) ≤
        ∑ q ∈ s, eLpNorm (u q : Euclidean d → ℂ) 1 (volume.restrict E) :=
      eLpNorm_sum_le le_rfl
    _ ≤ ∑ q ∈ s, D * eLpNorm (CZ.badPiece f q.1) 1 volume :=
      Finset.sum_le_sum fun q _ => hp q
    _ ≤ D * (2 * eLpNorm f 1 volume) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul' le_rfl ((ENNReal.sum_le_tsum s).trans hD.bad_one_bound)
    _ = (2 * D) * eLpNorm f 1 volume := by ac_rfl

private def coreConstant (d : ℕ) (α : ℝ) (A N : ℝ≥0) : ℝ≥0 :=
  ⟨4 * (N : ℝ) ^ 2 * 2 ^ d + (6 * Real.sqrt (d + 1 : ℝ)) ^ d +
    4 * (↑(A * tailConstant d α) : ℝ), by positivity⟩

private lemma standard_kernel_core {d : ℕ} (hd : 0 < d)
    {T : Operator d} {K : Kernel d} {α : ℝ} {A : ℝ≥0} (hα : 0 < α)
    (hm : Measurable (Function.uncurry K)) (hrep : OffSupport T K)
    (hreg : KernelSecondRegularity K α A) :
    CoreBound T (coreConstant d α A ‖T‖₊) := by
  classical
  intro f hf1 hf2 t ht
  have hf := memLp_one_iff_integrable.mp hf1
  obtain ⟨Q, g, _, hdisj, _, hmeasure, hout, hin, _, hgi, hgInf, hg1, hb, hb1, hs1, hs2⟩ :=
    P102.U2.CZDecomposition.decomposition d hd f hf t ht
  have hD : CZ.Decomposition f t Q g := {
    disjoint := hdisj
    good_outside := hout
    good_inside := hin
    measure_bound := hmeasure
    good_integrable := hgi
    good_infinity := hgInf
    good_one := hg1
    bad_integrable q := (hb q).1
    bad_mean q := (hb q).2.1
    bad_support q := (hb q).2.2
    bad_one_bound := hb1
    series_one := hs1
    series_two := hs2 }
  obtain ⟨hg2, hbad⟩ := bad_series_bound hd hα hm hrep hreg hD hf2
  let G := T (hg2.toLp g)
  let B := T (hf2.toLp f - hg2.toLp g)
  let F : Set (Euclidean d) := ⋃ q : Q, enlargedCube q.1
  let Gc : ℝ := 4 * ‖T‖ ^ 2 * 2 ^ d
  let Fc : ℝ := (6 * Real.sqrt (d + 1 : ℝ)) ^ d
  let D : ℝ≥0 := A * tailConstant d α
  have henergy : ‖hg2.toLp g‖ ^ 2 ≤ (2 : ℝ) ^ d * t * ∫ x, ‖f x‖ := by
    rw [norm_L2_sq, integral_congr_ae (hg2.coeFn_toLp.mono (fun x hx => by rw [hx]))]
    exact (good_energy_bound f hf t ht Q g hD).2
  have hgood : volume {x | t / 2 < ‖G x‖} ≤ ENNReal.ofReal (Gc / t) * eLpNorm f 1 volume := by
    have hG : ‖G‖ ^ 2 ≤ ‖T‖ ^ 2 * ((2 : ℝ) ^ d * t * ∫ x, ‖f x‖) := by
      calc
        ‖G‖ ^ 2 ≤ (‖T‖ * ‖hg2.toLp g‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) _
        _ = ‖T‖ ^ 2 * ‖hg2.toLp g‖ ^ 2 := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left henergy (sq_nonneg _)
    apply (measure_norm_gt_le_L2 G (t / 2) (by positivity)).trans
    rw [eLpNorm_one_eq_integral_norm hf, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_div_of_nonneg_right hG (sq_nonneg _)).trans_eq
    dsimp [Gc]
    field_simp
    ring
  have hregion : volume F ≤ ENNReal.ofReal (Fc / t) * eLpNorm f 1 volume := by
    calc
      volume F ≤ ∑' q : Q, volume (enlargedCube q.1) := measure_iUnion_le _
      _ ≤ ∑' q : Q, ENNReal.ofReal Fc * volume (CZ.cube q.1) :=
        ENNReal.tsum_le_tsum fun q => enlargedCube_volume_le q.1
      _ = ENNReal.ofReal Fc * ∑' q : Q, volume (CZ.cube q.1) := ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal Fc * (eLpNorm f 1 volume / ENNReal.ofReal t) :=
        mul_le_mul' le_rfl hmeasure
      _ = _ := by
        rw [ENNReal.ofReal_div_of_pos ht]
        simp only [div_eq_mul_inv]
        ac_rfl
  have hbadlevel : (volume.restrict Fᶜ) {x | t / 2 < ‖B x‖} ≤
      ENNReal.ofReal (4 * (D : ℝ) / t) * eLpNorm f 1 volume := by
    apply (measure_norm_gt_le_one (volume.restrict Fᶜ) B (t / 2) (by positivity)).trans
    apply (mul_le_mul' le_rfl hbad).trans_eq
    have htwoD : 2 * (D : ℝ≥0∞) = ENNReal.ofReal (2 * (D : ℝ)) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]
    rw [← mul_assoc, ← ENNReal.ofReal_inv_of_pos (by positivity : 0 < t / 2),
      htwoD, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    field_simp
    ring
  have he : T (hf2.toLp f) = G + B := by
    dsimp [G, B]
    rw [← map_add, add_sub_cancel]
  rw [he]
  apply (level_triangle G B t).trans
  apply (add_le_add hgood
    ((measure_level_le_region volume B (Lp.stronglyMeasurable B) (t / 2) F).trans
      (add_le_add hregion hbadlevel))).trans_eq
  rw [← add_assoc, ← add_mul, ← add_mul,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2
  change Gc / t + Fc / t + (4 * (D : ℝ)) / t = (Gc + Fc + 4 * (D : ℝ)) / t
  ring

/-- A jointly measurable kernel with the off-support formula and
second-variable Hölder control gives a compatible weak (1,1) extension. -/
theorem standard_weak_extension : Specs.AN06.SingularIntegrals.standardWeakExtensionType := by
  refine ⟨fun d α A N => 2 * coreConstant d α A N, ?_⟩
  intro d hd T K α A hα _ hm hrep _ hreg
  let L := zeroDiagonal K
  have hKL (x y : Euclidean d) (hxy : x ≠ y) : K x y = L x y :=
    (ite_eq_right hxy).symm
  have hmL : Measurable (Function.uncurry L) := (kernelMeasurable_iff K).mp hm
  have hrepL : OffSupport T L := (offSupport_congr T hKL).mp hrep
  have hregL : KernelSecondRegularity L α A := by
    intro x y y' hxy hdist
    have hxy' : x ≠ y' := by
      rintro rfl
      rw [norm_sub_rev y x] at hdist
      have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      linarith
    rw [← hKL x y hxy, ← hKL x y' hxy']
    exact hreg x y y' hxy hdist
  have hc := standard_kernel_core hd hα hmL hrepL hregL
  have hn : 0 ≤ (coreConstant d α A ‖T‖₊ : ℝ) := NNReal.coe_nonneg _
  obtain ⟨S, hS, hw, _, ha, hu, _⟩ :=
    P102.U2.CZWeakExtension.abstract_extension d T _ hn hc
  simp only [NNReal.coe_mul, NNReal.coe_ofNat]
  exact ⟨P102.U2.CZWeakExtension.coreBound_mono (by linarith) hc, S, hS, hw, ha, hu⟩

end

end AN06.SingularIntegrals
