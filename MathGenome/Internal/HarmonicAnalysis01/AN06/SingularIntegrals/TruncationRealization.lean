import MathGenome.Internal.HarmonicAnalysis01.AN06.SingularIntegrals.Kernels
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.SingularIntegrals.TruncationRealization
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.Rat

/-!
# Realization of the radial and maximal truncations
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology

namespace AN06.SingularIntegrals

open AN06.Fourier (Euclidean)

noncomputable section

variable {d : ℕ}

abbrev cutoffKernel : Specs.AN06.SingularIntegrals.cutoffKernelType :=
  Specs.AN06.SingularIntegrals.cutoffKernel

private theorem measurableSet_radial (ε : ℝ) (x : Euclidean d) :
    MeasurableSet {y | ε < ‖x - y‖} :=
  measurableSet_lt measurable_const ((continuous_const.sub continuous_id).norm.measurable)

private theorem cutoffKernel_jointlyMeasurable {K : Kernel d} (hK : KernelMeasurable K)
    {ε : ℝ} (hε : 0 < ε) : Measurable (Function.uncurry (cutoffKernel K ε)) := by
  let S : Set (Euclidean d × Euclidean d) := {z | ε < ‖z.1 - z.2‖}
  have hS : MeasurableSet S :=
    measurableSet_lt measurable_const ((continuous_fst.sub continuous_snd).norm.measurable)
  have hzero := (kernelMeasurable_iff K).mp hK
  convert hzero.indicator hS using 1
  ext z
  by_cases hz : ε < ‖z.1 - z.2‖
  · have hne : z.1 ≠ z.2 := sub_ne_zero.mp (norm_pos_iff.mp (hε.trans hz))
    simp [Function.uncurry, cutoffKernel, Specs.AN06.SingularIntegrals.cutoffKernel,
      S, hz, zeroDiagonal, Specs.AN06.SingularIntegrals.zeroDiagonal, hne]
  · simp [Function.uncurry, cutoffKernel, Specs.AN06.SingularIntegrals.cutoffKernel, S, hz]

private theorem cutoffKernel_measurable {K : Kernel d} (hK : KernelMeasurable K)
    {ε : ℝ} (hε : 0 < ε) (x : Euclidean d) : Measurable (cutoffKernel K ε x) :=
  Measurable.of_uncurry_left (f := cutoffKernel K ε) (cutoffKernel_jointlyMeasurable hK hε)

private theorem integral_cutoffKernel_mul (K : Kernel d) (f : Euclidean d → ℂ)
    (ε : ℝ) (x : Euclidean d) :
    (∫ y, cutoffKernel K ε x y * f y ∂volume) = radialTruncation K f ε x := by
  change _ = ∫ y in {y | ε < ‖x - y‖}, K x y * f y ∂volume
  rw [← integral_indicator (measurableSet_radial ε x)]
  apply integral_congr_ae
  apply ae_of_all _
  intro y
  by_cases hy : ε < ‖x - y‖ <;>
    simp [cutoffKernel, Specs.AN06.SingularIntegrals.cutoffKernel, hy]

/-- At every center, the cutoff is essentially bounded by the explicit endpoint constant. -/
theorem cutoffKernel_linfty : Specs.AN06.SingularIntegrals.cutoffKernelLinftyType := by
  intro d K A hK hsize ε hε x
  have hb : ∀ y, ‖cutoffKernel K ε x y‖ ≤ (A : ℝ) / ε ^ d := by
    intro y
    by_cases hy : ε < ‖x - y‖
    · have hne : x ≠ y := sub_ne_zero.mp (norm_pos_iff.mp (hε.trans hy))
      simp only [cutoffKernel, Specs.AN06.SingularIntegrals.cutoffKernel,
        indicator_of_mem (show y ∈ {y | ε < ‖x - y‖} from hy)]
      exact (hsize x y hne).trans
        (div_le_div_of_nonneg_left A.coe_nonneg (pow_pos hε _) (pow_le_pow_left₀ hε.le hy.le _))
    · simp [cutoffKernel, Specs.AN06.SingularIntegrals.cutoffKernel, hy, div_nonneg,
        A.coe_nonneg, hε.le]
  have hm : AEStronglyMeasurable (cutoffKernel K ε x) volume :=
    (cutoffKernel_measurable hK hε x).aestronglyMeasurable
  change MemLp (cutoffKernel K ε x) ∞ volume ∧
    eLpNorm (cutoffKernel K ε x) ∞ volume ≤ ENNReal.ofReal ((A : ℝ) / ε ^ d)
  refine ⟨memLp_top_of_bound hm _ (ae_of_all _ hb), ?_⟩
  rw [eLpNorm_exponent_top hm]
  exact eLpNormEssSup_le_of_ae_bound (ae_of_all _ hb)

/-- Polar coordinates reduce the tail to the integrable power
(r^{d-1-a}) on the positive half-line beyond the cutoff. -/
private theorem radialTail_integrable (hd : 0 < d) {a ε : ℝ}
    (ha : (d : ℝ) < a) (hε : 0 < ε) :
    IntegrableOn (fun z : Euclidean d => ‖z‖ ^ (-a)) {z | ε < ‖z‖} volume := by
  let : NeZero d := ⟨hd.ne'⟩
  have hi : IntegrableOn (fun r : ℝ => r ^ ((d : ℝ) - 1 - a)) (Ioi ε) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hε
  have hpred : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d)]
    norm_num
  have hj : Integrable (fun z : Euclidean d =>
      (Ioi ε).indicator (fun r : ℝ => r ^ (-a)) ‖z‖) volume := by
    apply (integrable_fun_norm_addHaar volume).mpr
    apply (hi.integrable_indicator measurableSet_Ioi).integrableOn.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    by_cases he : ε < r
    · simp only [smul_eq_mul, indicator_of_mem (show r ∈ Ioi ε from he),
        finrank_euclideanSpace_fin, ← Real.rpow_natCast, hpred]
      rw [← Real.rpow_add hr]
      congr 1
    · simp [he]
  rw [← integrable_indicator_iff
    (measurableSet_lt measurable_const continuous_norm.measurable)]
  convert hj using 1
  ext z
  simp [indicator]

/-- A finite-exponent radial majorant at the origin. Translation and reflection
transport this single majorant to every center. -/
private theorem radialMajorant_memLp (hd : 0 < d) (A : ℝ≥0) {q ε : ℝ}
    (hq : 1 < q) (hε : 0 < ε) :
    MemLp ({z : Euclidean d | ε < ‖z‖}.indicator
      (fun z => (A : ℝ) * ‖z‖ ^ (-(d : ℝ)))) (ENNReal.ofReal q) volume := by
  let S : Set (Euclidean d) := {z | ε < ‖z‖}
  have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_norm.measurable
  have hm : Measurable (S.indicator (fun z => (A : ℝ) * ‖z‖ ^ (-(d : ℝ)))) :=
    (measurable_const.mul (continuous_norm.measurable.pow_const _)).indicator hS
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hdq : (d : ℝ) < (d : ℝ) * q := by
    nlinarith [show (0 : ℝ) < d by exact_mod_cast hd]
  have hi : Integrable (S.indicator (fun z => ‖z‖ ^ (-((d : ℝ) * q)))) volume :=
    (radialTail_integrable hd hdq hε).integrable_indicator hS
  apply (integrable_norm_rpow_iff hm.aestronglyMeasurable (by simp [hq0]) (by simp)).mp
  rw [ENNReal.toReal_ofReal hq0.le]
  apply (hi.const_mul ((A : ℝ) ^ q)).congr
  apply ae_of_all _
  intro z
  by_cases hz : z ∈ S
  · simp only [indicator_of_mem hz, Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg A.coe_nonneg (Real.rpow_nonneg (norm_nonneg _) _))]
    rw [Real.mul_rpow A.coe_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul (norm_nonneg _), neg_mul]
  · simp [hz, ne_of_gt hq0]

/-- For each finite exponent greater than one, the cutoff norm is bounded
uniformly in the center and in all kernels with the indicated size constant. -/
theorem cutoffKernel_lp : Specs.AN06.SingularIntegrals.cutoffKernelLpType := by
  intro d hd A q hq hqt ε hε
  have hqr : 1 < q.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hqt.ne).mpr hq
  let w : Euclidean d → ℝ :=
    {z | ε < ‖z‖}.indicator (fun z => (A : ℝ) * ‖z‖ ^ (-(d : ℝ)))
  have hw : MemLp w q volume := by
    simpa only [w, ENNReal.ofReal_toReal hqt.ne] using radialMajorant_memLp hd A hqr hε
  refine ⟨(eLpNorm w q volume).toNNReal, ?_⟩
  intro K hK hsize x
  have hmp := (volume : Measure (Euclidean d)).measurePreserving_sub_left x
  have hm : AEStronglyMeasurable (cutoffKernel K ε x) volume :=
    (cutoffKernel_measurable hK hε x).aestronglyMeasurable
  have hnorm : ∀ᵐ y ∂volume, ‖cutoffKernel K ε x y‖ ≤ ‖(w ∘ (x - ·)) y‖ := by
    apply ae_of_all _
    intro y
    by_cases hy : ε < ‖x - y‖
    · have hne : x ≠ y := sub_ne_zero.mp (norm_pos_iff.mp (hε.trans hy))
      have hy' : y ∈ {y | ε < ‖x - y‖} := hy
      have hz : x - y ∈ {z | ε < ‖z‖} := hy
      simp only [cutoffKernel, Specs.AN06.SingularIntegrals.cutoffKernel, indicator_of_mem hy',
        Function.comp_apply, w, indicator_of_mem hz, Real.norm_eq_abs,
        Real.rpow_neg (norm_nonneg _), Real.rpow_natCast]
      rw [abs_of_nonneg (by positivity)]
      simpa only [div_eq_mul_inv] using hsize x y hne
    · simp [cutoffKernel, Specs.AN06.SingularIntegrals.cutoffKernel, w, hy]
  refine ⟨(hw.comp_measurePreserving hmp).mono hm hnorm, ?_⟩
  rw [ENNReal.coe_toNNReal hw.eLpNorm_ne_top,
    ← eLpNorm_comp_measurePreserving hw.aestronglyMeasurable hmp]
  exact eLpNorm_mono_ae hm hnorm

private theorem cutoffKernel_conjugate_bound (hd : 0 < d) (A : ℝ≥0) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p < ∞) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0, ∀ {K : Kernel d}, KernelMeasurable K → KernelSize K A → ∀ x,
      MemLp (cutoffKernel K ε x) (ENNReal.conjExponent p) volume ∧
      eLpNorm (cutoffKernel K ε x) (ENNReal.conjExponent p) volume ≤ (C : ℝ≥0∞) := by
  obtain rfl | hp' := hp.eq_or_lt
  · let C : ℝ≥0 := ⟨(A : ℝ) / ε ^ d, by positivity⟩
    refine ⟨C, ?_⟩
    intro K hK hsize x
    have hC : ENNReal.ofReal ((A : ℝ) / ε ^ d) = (C : ℝ≥0∞) := by
      change ENNReal.ofReal (C : ℝ) = (C : ℝ≥0∞)
      simp
    have hq : ENNReal.conjExponent 1 = ∞ := by simp [ENNReal.conjExponent]
    rw [hq, ← hC]
    exact cutoffKernel_linfty hK hsize hε x
  · let q := ENNReal.conjExponent p
    let : ENNReal.HolderConjugate p q := ENNReal.HolderConjugate.conjExponent hp
    have hq : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).mp hpt
    have hqt : q < ∞ := (ENNReal.HolderConjugate.lt_top_iff_one_lt q p).mpr hp'
    exact cutoffKernel_lp hd A hq hqt hε

/-- Every positive-radius truncation of a finite (L^p) input is an
absolutely convergent integral at every center. -/
theorem radialTruncation_integrable : Specs.AN06.SingularIntegrals.radialTruncationIntegrableType := by
  intro d hd K A hK hsize p hp hpt f hf ε hε x
  obtain ⟨_, hC⟩ := cutoffKernel_conjugate_bound hd A hp hpt hε
  let : ENNReal.HolderConjugate p (ENNReal.conjExponent p) :=
    ENNReal.HolderConjugate.conjExponent hp
  let : ENNReal.HolderConjugate (ENNReal.conjExponent p) p :=
    ENNReal.HolderTriple.symm
  have hi := (hC hK hsize x).1.integrable_mul hf
  rw [← integrable_indicator_iff (measurableSet_radial ε x)]
  apply hi.congr
  apply ae_of_all _
  intro y
  by_cases hy : ε < ‖x - y‖ <;>
    simp [cutoffKernel, Specs.AN06.SingularIntegrals.cutoffKernel, hy]

/-- An a.e. change in the input changes no fixed-center truncation value. -/
theorem radialTruncation_congr_ae : Specs.AN06.SingularIntegrals.radialTruncationCongrAeType := by
  intro d K f g hfg ε x
  apply setIntegral_congr_ae (measurableSet_radial ε x)
  filter_upwards [hfg] with y hy _
  rw [hy]

theorem maximalTruncation_congr_ae : Specs.AN06.SingularIntegrals.maximalTruncationCongrAeType := by
  intro d K f g hfg
  funext x
  simp only [Specs.AN06.SingularIntegrals.maximalTruncation,
    radialTruncation_congr_ae K hfg]

/-- The actual parameter integral is Borel measurable, even for an input
given only by an a.e. measurable representative. -/
theorem radialTruncation_measurable : Specs.AN06.SingularIntegrals.radialTruncationMeasurableType := by
  intro d K hK f hf ε hε
  have hprod : Measurable (fun z : Euclidean d × Euclidean d =>
      cutoffKernel K ε z.1 z.2 * hf.mk f z.2) :=
    (cutoffKernel_jointlyMeasurable hK hε).mul (hf.stronglyMeasurable_mk.measurable.comp measurable_snd)
  have hm := (hprod.stronglyMeasurable.integral_prod_right' (ν :=
    (volume : Measure (Euclidean d)))).measurable
  have heq (x : Euclidean d) :
      (∫ y, cutoffKernel K ε x y * hf.mk f y ∂volume) = radialTruncation K f ε x :=
    (integral_cutoffKernel_mul K (hf.mk f) ε x).trans
      (radialTruncation_congr_ae K hf.ae_eq_mk.symm ε x)
  simpa only [heq] using hm

/-- Once all positive tails are integrable, continuity in the radius follows
by domination at half the limiting radius and nullity of the boundary sphere. -/
theorem radialTruncation_continuousAt_of_integrable (K : Kernel d) (f : Euclidean d → ℂ)
    (x : Euclidean d)
    (hi : ∀ r : ℝ, 0 < r → IntegrableOn (fun y => K x y * f y) {y | r < ‖x - y‖} volume)
    {ε : ℝ} (hε : 0 < ε) : ContinuousAt (fun r => radialTruncation K f r x) ε := by
  let F := fun y => K x y * f y
  have hhalf : 0 < ε / 2 := half_pos hε
  have hev : ∀ᶠ r : ℝ in 𝓝 ε, ε / 2 < r := eventually_gt_nhds (half_lt_self hε)
  change Tendsto (fun r => ∫ y in {y | r < ‖x - y‖}, F y ∂volume) (𝓝 ε)
    (𝓝 (∫ y in {y | ε < ‖x - y‖}, F y ∂volume))
  simp_rw [← integral_indicator (measurableSet_radial _ x)]
  apply tendsto_integral_filter_of_dominated_convergence
    ({y | ε / 2 < ‖x - y‖}.indicator (fun y => ‖F y‖))
  · filter_upwards [hev] with r hr
    exact ((hi r (hhalf.trans hr)).integrable_indicator (measurableSet_radial r x)).aestronglyMeasurable
  · filter_upwards [hev] with r hr
    exact ae_of_all _ fun y => by
      rw [norm_indicator_eq_indicator_norm]
      exact indicator_le_indicator_of_subset
        (fun y hy => hr.trans hy) (fun y => norm_nonneg (F y)) y
  · have hn : IntegrableOn (fun y => ‖F y‖) {y | ε / 2 < ‖x - y‖} volume :=
      (hi (ε / 2) hhalf).norm
    exact hn.integrable_indicator (measurableSet_radial _ x)
  · have hnull : (volume : Measure (Euclidean d)) (sphere x ε) = 0 :=
      Measure.addHaar_sphere_of_ne_zero volume x hε.ne'
    filter_upwards [compl_mem_ae_iff.mpr hnull] with y hy
    have hn : ‖x - y‖ ≠ ε := by
      simpa [mem_sphere, dist_eq_norm_sub, norm_sub_rev] using hy
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_nhds hlt] with r hr
      simp [not_lt.mpr hlt.le, not_lt.mpr hr.le]
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_lt_nhds hgt] with r hr
      simp [hgt, hr]

theorem radialTruncation_continuous_radius :
    Specs.AN06.SingularIntegrals.radialTruncationContinuousRadiusType := by
  intro d hd K A hK hsize p hp hpt f hf x ε hε
  exact (radialTruncation_continuousAt_of_integrable K f x
    (fun _ hr => radialTruncation_integrable hd hK hsize hp hpt hf hr x) hε).continuousWithinAt

/-- Density of positive rational radii gives the same extended supremum. -/
theorem maximalTruncation_eq_rat : Specs.AN06.SingularIntegrals.maximalTruncationEqRatType := by
  intro d K f x hc
  apply le_antisymm
  · refine iSup_le fun ε => iSup_le fun hε => ?_
    obtain ⟨u, _, hu, hlim⟩ := Rat.denseRange_cast.exists_seq_strictMono_tendsto_of_lt
      (show Monotone (fun r : ℚ => (r : ℝ)) from Rat.cast_strictMono.monotone) hε
    have ht : Tendsto (fun n => ‖radialTruncation K f (u n : ℝ) x‖ₑ) atTop
        (𝓝 ‖radialTruncation K f ε x‖ₑ) := by
      apply Tendsto.enorm
      apply (hc ε hε).tendsto.comp
      exact tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall (fun n => (hu n).1)⟩
    exact le_of_tendsto ht (Eventually.of_forall fun n =>
      le_iSup₂_of_le (u n) (by exact_mod_cast (hu n).1) le_rfl)
  · refine iSup_le fun r => iSup_le fun hr => ?_
    exact le_iSup₂_of_le (r : ℝ) (by exact_mod_cast hr) le_rfl

theorem maximalTruncation_measurable : Specs.AN06.SingularIntegrals.maximalTruncationMeasurableType := by
  intro d hd K A hK hsize p hp hpt f hf
  have heq : maximalTruncation K f = fun x =>
      ⨆ (r : ℚ) (_ : 0 < r), ‖radialTruncation K f (r : ℝ) x‖ₑ :=
    funext fun x => maximalTruncation_eq_rat K f x
      (radialTruncation_continuous_radius hd hK hsize hp hpt hf x)
  change Measurable (maximalTruncation K f)
  rw [heq]
  exact Measurable.iSup fun r => Measurable.iSup fun hr =>
    (radialTruncation_measurable hK hf.aestronglyMeasurable (by exact_mod_cast hr)).enorm

private theorem norm_radialTruncation_sub_le {K : Kernel d} {p q : ℝ≥0∞}
    [ENNReal.HolderConjugate q p] {ε : ℝ} {x : Euclidean d}
    (hk : MemLp (cutoffKernel K ε x) q volume) {f g : Euclidean d → ℂ}
    (hf : MemLp f p volume) (hg : MemLp g p volume) {C : ℝ≥0∞}
    (hC : C ≠ ∞) (hbound : eLpNorm (cutoffKernel K ε x) q volume ≤ C) :
    ‖radialTruncation K f ε x - radialTruncation K g ε x‖ ≤
      C.toReal * ‖hf.toLp f - hg.toLp g‖ := by
  let w := cutoffKernel K ε x
  have hd := hf.sub hg
  have hif : Integrable (fun y => w y * f y) volume := hk.integrable_mul hf
  have hig : Integrable (fun y => w y * g y) volume := hk.integrable_mul hg
  have hid : Integrable (fun y => w y * (f y - g y)) volume := hk.integrable_mul hd
  have heq : radialTruncation K f ε x - radialTruncation K g ε x =
      ∫ y, w y * (f y - g y) ∂volume := by
    rw [← integral_cutoffKernel_mul, ← integral_cutoffKernel_mul]
    change (∫ y, w y * f y ∂volume) - (∫ y, w y * g y ∂volume) = _
    rw [← integral_sub hif hig]
    simp only [mul_sub]
  have hholder : eLpNorm (fun y => w y * (f y - g y)) 1 volume ≤
      C * eLpNorm (f - g) p volume := by
    exact (eLpNorm_smul_le_mul_eLpNorm hk.aestronglyMeasurable hd.aestronglyMeasurable).trans
      (mul_le_mul' hbound le_rfl)
  rw [heq]
  calc
    ‖∫ y, w y * (f y - g y) ∂volume‖ ≤ ∫ y, ‖w y * (f y - g y)‖ ∂volume :=
      norm_integral_le_integral_norm _
    _ ≤ (C * eLpNorm (f - g) p volume).toReal := by
      rw [integral_norm_eq_lintegral_enorm hid.aestronglyMeasurable,
        ← eLpNorm_one_eq_lintegral_enorm hid.aestronglyMeasurable]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top hC hd.eLpNorm_ne_top) hholder
    _ = C.toReal * ‖hf.toLp f - hg.toLp g‖ := by
      rw [ENNReal.toReal_mul, ← hf.toLp_sub hg, Lp.norm_toLp]

/-- The endpoint truncation estimate has the exact factor from the size bound. -/
theorem radialTruncation_lipschitz_one :
    Specs.AN06.SingularIntegrals.radialTruncationLipschitzOneType := by
  intro d K A hK hsize ε hε f g hf hg x
  obtain ⟨hk, hbound⟩ := cutoffKernel_linfty hK hsize hε x
  simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ (A : ℝ) / ε ^ d)] using
    norm_radialTruncation_sub_le hk hf hg ENNReal.ofReal_ne_top hbound

theorem radialTruncation_lipschitz : Specs.AN06.SingularIntegrals.radialTruncationLipschitzType := by
  intro d hd A p hp hpt ε hε
  obtain ⟨C, hC⟩ := cutoffKernel_conjugate_bound hd A hp hpt hε
  refine ⟨C, ?_⟩
  intro K hK hsize f g hf hg x
  let : ENNReal.HolderConjugate p (ENNReal.conjExponent p) :=
    ENNReal.HolderConjugate.conjExponent hp
  let : ENNReal.HolderConjugate (ENNReal.conjExponent p) p := ENNReal.HolderTriple.symm
  obtain ⟨hk, hbound⟩ := hC hK hsize x
  simpa only [ENNReal.coe_toReal] using
    norm_radialTruncation_sub_le hk hf hg ENNReal.coe_ne_top hbound

/-- At a fixed positive radius, convergence in (L^p) is uniform in the center. -/
theorem radialTruncation_tendstoUniformly :
    Specs.AN06.SingularIntegrals.radialTruncationTendstoUniformlyType := by
  intro d hd K A hK hsize p hp hpt u hu f hf
  let : Fact (1 ≤ p) := ⟨hp⟩
  intro ht ε hε
  obtain ⟨C, hC⟩ := radialTruncation_lipschitz hd A hp hpt hε
  have hnorm : Tendsto (fun n => (C : ℝ) * ‖hf.toLp f - (hu n).toLp (u n)‖) atTop (𝓝 0) := by
    have hconst : Tendsto (fun _ : ℕ => hf.toLp f) atTop (𝓝 (hf.toLp f)) :=
      tendsto_const_nhds
    simpa using (hconst.sub ht).norm.const_mul (C : ℝ)
  refine Metric.tendstoUniformly_iff.mpr fun δ hδ => ?_
  filter_upwards [hnorm.eventually (gt_mem_nhds hδ)] with n hn x
  rw [dist_eq_norm]
  exact (hC hK hsize hf (hu n) x).trans_lt hn

/-- The full supremum is pointwise lower semicontinuous under (L^p) approximation. -/
theorem maximalTruncation_le_liminf : Specs.AN06.SingularIntegrals.maximalTruncationLeLiminfType := by
  intro d hd K A hK hsize p hp hpt u hu f hf
  let : Fact (1 ≤ p) := ⟨hp⟩
  intro ht x
  refine iSup_le fun ε => iSup_le fun hε => ?_
  have hl := ((radialTruncation_tendstoUniformly hd hK hsize hp hpt u hu hf ht hε).tendsto_at x).enorm
  rw [← hl.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun n => le_iSup₂_of_le ε hε le_rfl)

end

end AN06.SingularIntegrals
