import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Weighted.SingularMaximalTruncation
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Weighted.SingularOperator
import MathGenome.Internal.HarmonicAnalysis01.AN06.SingularIntegrals.Cotlar
import MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.Maximal
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

import MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.SingularOperator
/-! The weighted maximal estimate for the supremum of strict radial truncations. -/

open MeasureTheory Set Filter Metric
open scoped ContDiff ENNReal NNReal Topology

namespace AN06.Weighted

open AN06.Geometry AN06.SingularIntegrals
open Specs.AN06.Geometry (Point)

noncomputable section

open private kernel_section_measurable from MathGenome.Internal.HarmonicAnalysis01.AN06.SingularIntegrals.Cotlar
open private aestronglyMeasurable_volume from MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.MaximalWeakType
open private ofReal_dual weight_cube_ne_top from MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.SubsetsDoublingDuality

variable {d : ℕ} {p : ℝ} {w : Point d → ℝ} {K : Kernel d} {A : ℝ≥0}

private def exterior (x : Point d) (r : ℝ) : Set (Point d) :=
  {y | r < ‖x - y‖}

private theorem measurableSet_exterior (x : Point d) (r : ℝ) :
    MeasurableSet (exterior x r) :=
  measurableSet_lt measurable_const (by fun_prop : Measurable fun y : Point d => ‖x - y‖)

private def cutKernel (K : Kernel d) (x : Point d) (r : ℝ) : Point d → ℂ :=
  (exterior x r).indicator (K x)

private theorem measurable_cutKernel (hm : KernelMeasurable K) (x : Point d) (r : ℝ) :
    Measurable (cutKernel K x r) :=
  (kernel_section_measurable hm x).indicator (measurableSet_exterior x r)

private theorem dyadic_cover_exterior (x : Point d) {r : ℝ} (hr : 0 < r) :
    exterior x r ⊆ ⋃ n : ℕ, {y | r * 2 ^ n < ‖x - y‖ ∧ ‖x - y‖ ≤ r * 2 ^ (n + 1)} := by
  intro y hy
  have hex : ∃ n : ℕ, ‖x - y‖ ≤ r * 2 ^ n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (‖x - y‖ / r) (by norm_num : (1 : ℝ) < 2)
    exact ⟨n, (div_le_iff₀ hr).mp hn.le |>.trans_eq (mul_comm _ _)⟩
  let n := Nat.find hex
  have hn : n ≠ 0 := by
    intro hn
    have hs := Nat.find_spec hex
    change ‖x - y‖ ≤ r * 2 ^ n at hs
    simp [hn] at hs
    exact (not_le_of_gt hy) hs
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn
  refine mem_iUnion.mpr ⟨m, lt_of_not_ge (Nat.find_min hex (by omega : m < n)), ?_⟩
  have hnle : ‖x - y‖ ≤ r * 2 ^ n := Nat.find_spec hex
  simpa [hm] using hnle

/-- The open property of the dual weight makes the kernel-size estimate
summable over the annuli outside the cutoff. -/
private theorem cutKernel_memLp_dual (hd : 0 < d) (hp : 1 < p) (hw : IsAp p w)
    (hm : KernelMeasurable K) (hsize : KernelSize K A) (x : Point d) {r : ℝ} (hr : 0 < r) :
    MemLp (cutKernel K x r) (ENNReal.ofReal (holderConjugate p))
      (weightMeasure (dualWeight p w)) := by
  let s := holderConjugate p
  let σ := dualWeight p w
  let μ := weightMeasure σ
  have hs : 1 < s := (Real.HolderConjugate.conjExponent hp).symm.lt
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hσ : IsAp s σ := (hw.duality hp).1
  obtain ⟨q, hq, hqs, hσq⟩ := hσ.open_property hs
  let Q : Cube d := (x, ⟨2 * r, by positivity⟩)
  let b : ℝ≥0∞ := ENNReal.ofReal r
  let L : ℝ≥0∞ := (A : ℝ≥0∞) / b ^ d
  let G : ℝ≥0∞ := apCharacteristic q σ * μ (cubeSet Q)
  let a : ℝ := (d : ℝ) * q
  let c : ℝ := (d : ℝ) * s
  let S : ℕ → Set (Point d) := fun n =>
    {y | r * 2 ^ n < ‖x - y‖ ∧ ‖x - y‖ ≤ r * 2 ^ (n + 1)}
  let F : Point d → ℝ≥0∞ := fun y => ‖K x y‖ₑ ^ s
  have hG : G ≠ ⊤ := ENNReal.mul_ne_top hσq.2.2.ne (weight_cube_ne_top hσq.2.1 Q)
  have hL : L ≠ ⊤ := ENNReal.div_ne_top ENNReal.coe_ne_top (by
    exact pow_ne_zero _ (ENNReal.ofReal_pos.mpr hr).ne')
  have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) (zero_lt_one.trans hq).le
  have hac : a < c := mul_lt_mul_of_pos_left hqs (Nat.cast_pos.mpr hd)
  have hterm (n : ℕ) : (∫⁻ y in S n, F y ∂μ) ≤
      (L ^ s * G * (2 : ℝ≥0∞) ^ a) * ((2 : ℝ≥0∞) ^ (a - c)) ^ n := by
    have hn : (1 : ℝ) ≤ 2 ^ (n + 1) := one_le_pow₀ (by norm_num)
    have hnpos : 0 < (2 : ℝ) ^ (n + 1) := zero_lt_one.trans_le hn
    have hS : S n ⊆ cubeSet (cubeDilate (2 ^ (n + 1)) hnpos Q) := by
      intro y hy i
      have hy' : ‖x - y‖ ≤ r * 2 ^ (n + 1) := hy.2
      change |y i - x i| ≤ 2 ^ (n + 1) * (2 * r) / 2
      have hi := (PiLp.norm_apply_le (x - y) i).trans hy'
      change |x i - y i| ≤ _ at hi
      rw [abs_sub_comm] at hi
      convert hi using 1
      ring
    have hmass : μ (S n) ≤ G * ((2 : ℝ≥0∞) ^ (n + 1)) ^ a := by
      refine (measure_mono hS).trans ((hσq.doubling Q hn).trans_eq ?_)
      rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num only [ENNReal.ofReal_ofNat]
      change apCharacteristic q σ * _ ^ ((d : ℝ) * q) * μ (cubeSet Q) =
        (apCharacteristic q σ * μ (cubeSet Q)) * _ ^ ((d : ℝ) * q)
      ac_rfl
    have hpt (y : Point d) (hy : y ∈ S n) :
        F y ≤ (L / ((2 : ℝ≥0∞) ^ n) ^ d) ^ s := by
      have hrn : 0 < r * (2 : ℝ) ^ n := by positivity
      have hdist : r * 2 ^ n < ‖x - y‖ := hy.1
      have hne : x ≠ y := sub_ne_zero.mp (norm_pos_iff.mp (hrn.trans hdist))
      apply ENNReal.rpow_le_rpow _ hs0.le
      rw [← ofReal_norm]
      have hbnd := (hsize x y hne).trans
        (div_le_div₀ A.coe_nonneg le_rfl (pow_pos hrn _) (pow_le_pow_left₀ hrn.le hdist.le _))
      refine (ENNReal.ofReal_le_ofReal hbnd).trans_eq ?_
      rw [ENNReal.ofReal_div_of_pos (pow_pos hrn _), ENNReal.ofReal_pow hrn.le,
        ENNReal.ofReal_mul hr.le, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
        mul_pow, ENNReal.ofReal_coe_nnreal]
      norm_num only [ENNReal.ofReal_ofNat]
      have hb2 : ((2 : ℝ≥0∞) ^ n) ^ d ≠ ⊤ := by finiteness
      have hb1 : (b ^ d) ≠ ⊤ := by dsimp [b]; finiteness
      simp only [L, b, div_eq_mul_inv]
      rw [ENNReal.mul_inv (Or.inr hb2) (Or.inl hb1), mul_assoc]
    calc
      _ ≤ (L / ((2 : ℝ≥0∞) ^ n) ^ d) ^ s * μ (S n) := by
        rw [← setLIntegral_const]
        apply lintegral_mono_ae
        have hSn : MeasurableSet (S n) :=
          (measurableSet_exterior x _).inter (measurableSet_le (by fun_prop : Measurable fun y : Point d => ‖x - y‖) measurable_const)
        filter_upwards [ae_restrict_mem hSn] using hpt
      _ ≤ (L / ((2 : ℝ≥0∞) ^ n) ^ d) ^ s * (G * ((2 : ℝ≥0∞) ^ (n + 1)) ^ a) :=
        mul_le_mul_right hmass _
      _ = _ := by
        let u : ℝ≥0∞ := 2 ^ n
        have hu₀ : u ≠ 0 := by dsimp [u]; positivity
        have hutop : u ≠ ⊤ := by dsimp [u]; finiteness
        rw [pow_succ]
        change (L / u ^ d) ^ s * (G * (u * 2) ^ a) = _
        rw [div_eq_mul_inv, ENNReal.mul_rpow_of_nonneg _ _ hs0.le,
          ← (ENNReal.rpow_natCast u d), ← ENNReal.rpow_neg,
          ← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ ha]
        rw [neg_mul]
        change (L ^ s * u ^ (-c)) * (G * (u ^ a * 2 ^ a)) = _
        calc
          _ = (L ^ s * G * 2 ^ a) * (u ^ a * u ^ (-c)) := by ac_rfl
          _ = _ := by
            rw [← ENNReal.rpow_add _ _ hu₀ hutop, ← sub_eq_add_neg]
            dsimp [u]
            rw [← ENNReal.rpow_natCast_mul, mul_comm (n : ℝ), ENNReal.rpow_mul_natCast]
  have hratio : (2 : ℝ≥0∞) ^ (a - c) < 1 := by
    rw [← (ENNReal.rpow_zero : (2 : ℝ≥0∞) ^ (0 : ℝ) = 1)]
    exact ENNReal.rpow_lt_rpow_of_exponent_lt (by norm_num) (by simp) (sub_neg.mpr hac)
  have hex : (∫⁻ y in exterior x r, F y ∂μ) < ⊤ := calc
    _ ≤ ∫⁻ y in ⋃ n, S n, F y ∂μ := lintegral_mono_set (dyadic_cover_exterior x hr)
    _ ≤ ∑' n, ∫⁻ y in S n, F y ∂μ := lintegral_iUnion_le S F
    _ ≤ ∑' n : ℕ, (L ^ s * G * (2 : ℝ≥0∞) ^ a) * ((2 : ℝ≥0∞) ^ (a - c)) ^ n :=
      ENNReal.tsum_le_tsum hterm
    _ < ⊤ := by
      rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg hs0.le hL) hG.lt_top)
        (ENNReal.rpow_lt_top_of_nonneg ha (by simp)))
        (by
          rw [ENNReal.tsum_geometric]
          exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hratio))
  show eLpNorm (cutKernel K x r) (ENNReal.ofReal s) μ < ⊤
  have hzero : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.mpr hs0).ne'
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hzero ENNReal.ofReal_ne_top
    (measurable_cutKernel hm x r).aestronglyMeasurable, ENNReal.toReal_ofReal hs0.le]
  have hF : (fun y => ‖cutKernel K x r y‖ₑ ^ s) = (exterior x r).indicator F := by
    funext y
    by_cases hy : y ∈ exterior x r
    · simp [cutKernel, F, hy]
    · simp [cutKernel, hy, ENNReal.zero_rpow_of_pos hs0]
  rw [hF, lintegral_indicator (measurableSet_exterior x r)]
  exact hex

private theorem eLpNorm_real_exponent {F : Type*} [ENorm F] [TopologicalSpace F]
    {μ : Measure (Point d)} {f : Point d → F} {s : ℝ} (hs : 0 < s)
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f (ENNReal.ofReal s) μ = (∫⁻ y, ‖f y‖ₑ ^ s ∂μ) ^ (1 / s) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hs).ne'
    ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hs.le]

private theorem weightedHolder (hp : 1 < p) (hw : IsWeight w)
    {f g : Point d → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) (weightMeasure w))
    (hg : MemLp g (ENNReal.ofReal (holderConjugate p)) (weightMeasure (dualWeight p w)))
    (hg₀ : AEStronglyMeasurable g volume) :
    (∫⁻ y, ‖g y * f y‖ₑ) ≤
      weightedLpNorm p w f * weightedLpNorm (holderConjugate p) (dualWeight p w) g := by
  let ρ : Point d → ℝ≥0∞ := fun y => ENNReal.ofReal (w y)
  let a : Point d → ℝ≥0∞ := fun y => ‖f y‖ₑ * ρ y ^ (1 / p)
  let b : Point d → ℝ≥0∞ := fun y => ‖g y‖ₑ * ρ y ^ (-(1 / p))
  let s := holderConjugate p
  have hc : p.HolderConjugate s := Real.HolderConjugate.conjExponent hp
  have hf₀ := aestronglyMeasurable_volume hw hf.aestronglyMeasurable
  have hρ : AEMeasurable ρ volume :=
    hw.2.1.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hσ : AEMeasurable (fun y => ENNReal.ofReal (dualWeight p w y)) volume := by
    unfold dualWeight
    exact (hw.2.1.aestronglyMeasurable.aemeasurable.pow_const _).ennreal_ofReal
  have hab : (fun y => a y * b y) =ᵐ[volume] fun y => ‖g y * f y‖ₑ := by
    filter_upwards [hw.2.2] with y hy
    have hρy : ρ y ≠ 0 := (ENNReal.ofReal_pos.mpr hy).ne'
    calc
      _ = (‖g y‖ₑ * ‖f y‖ₑ) * (ρ y ^ (1 / p) * ρ y ^ (-(1 / p))) := by dsimp [a, b]; ac_rfl
      _ = _ := by rw [← ENNReal.rpow_add _ _ hρy ENNReal.ofReal_ne_top, add_neg_cancel,
        ENNReal.rpow_zero, mul_one, enorm_mul]
  have ha (y : Point d) : a y ^ p = ρ y * ‖f y‖ₑ ^ p := by
    dsimp [a]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hc.nonneg, one_div,
      ENNReal.rpow_inv_rpow hc.ne_zero, mul_comm]
  have hb : (fun y => b y ^ s) =ᵐ[volume]
      (fun y => ENNReal.ofReal (dualWeight p w y) * ‖g y‖ₑ ^ s) := by
    have hsub : (p - 1) * s = p := hc.sub_one_mul_conj
    have hexp : -(1 / p) * s = -(1 / (p - 1)) := by
      field_simp [hc.ne_zero, hc.sub_one_ne_zero]
      linear_combination -hsub
    filter_upwards [hw.2.2] with y hy
    dsimp [b]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hc.symm.nonneg, ← ENNReal.rpow_mul, hexp,
      ofReal_dual p hy, mul_comm]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure (Point d)) hc
    (hf₀.enorm.mul (hρ.pow_const (1 / p)) : AEMeasurable a volume)
    (hg₀.enorm.mul (hρ.pow_const (-(1 / p))) : AEMeasurable b volume)
  change (∫⁻ y, a y * b y) ≤ (∫⁻ y, a y ^ p) ^ (1 / p) * (∫⁻ y, b y ^ s) ^ (1 / s) at h
  simp only [ha] at h
  have hfw : (∫⁻ y, ‖f y‖ₑ ^ p ∂weightMeasure w) = (∫⁻ y, ρ y * ‖f y‖ₑ ^ p) :=
    lintegral_withDensity_eq_lintegral_mul₀ hρ (hf₀.enorm.pow_const p)
  have hgw : (∫⁻ y, ‖g y‖ₑ ^ s ∂weightMeasure (dualWeight p w)) =
      (∫⁻ y, ENNReal.ofReal (dualWeight p w y) * ‖g y‖ₑ ^ s) :=
    lintegral_withDensity_eq_lintegral_mul₀ hσ (hg₀.enorm.pow_const s)
  rw [lintegral_congr_ae hab, lintegral_congr_ae hb, ← hfw, ← hgw] at h
  change _ ≤ eLpNorm f (ENNReal.ofReal p) (weightMeasure w) *
    eLpNorm g (ENNReal.ofReal s) (weightMeasure (dualWeight p w))
  rw [eLpNorm_real_exponent hc.pos hf.aestronglyMeasurable,
    eLpNorm_real_exponent hc.symm.pos hg.aestronglyMeasurable]
  exact h

private theorem integrable_cutKernel_mul (hd : 0 < d) (hp : 1 < p) (hw : IsAp p w)
    (hm : KernelMeasurable K) (hsize : KernelSize K A) {f : Point d → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) (weightMeasure w)) (x : Point d) {r : ℝ} (hr : 0 < r) :
    Integrable (fun y => cutKernel K x r y * f y) volume ∧
      ‖radialTruncation K f r x‖ₑ ≤ weightedLpNorm p w f *
        weightedLpNorm (holderConjugate p) (dualWeight p w) (cutKernel K x r) := by
  have hK := cutKernel_memLp_dual hd hp hw hm hsize x hr
  have hKm := (measurable_cutKernel hm x r).aestronglyMeasurable (μ := volume)
  have hle := weightedHolder hp hw.2.1 hf hK hKm
  have hind : (exterior x r).indicator (fun y => K x y * f y) =
      (fun y => cutKernel K x r y * f y) := by
    funext y
    by_cases hy : y ∈ exterior x r <;> simp [cutKernel, hy]
  have hint : Integrable (fun y => cutKernel K x r y * f y) volume :=
    ⟨hKm.mul (aestronglyMeasurable_volume hw.2.1 hf.aestronglyMeasurable),
      hasFiniteIntegral_iff_enorm.mpr (hle.trans_lt
        (ENNReal.mul_lt_top hf.eLpNorm_lt_top hK.eLpNorm_lt_top))⟩
  refine ⟨hint, ?_⟩
  change ‖∫ y in exterior x r, K x y * f y ∂volume‖ₑ ≤ _
  rw [← integral_indicator (measurableSet_exterior x r), hind]
  exact (enorm_integral_le_lintegral_enorm _).trans hle

private theorem radial_integrableOn (hd : 0 < d) (hp : 1 < p) (hw : IsAp p w)
    (hm : KernelMeasurable K) (hsize : KernelSize K A) {f : Point d → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) (weightMeasure w)) (x : Point d) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun y => K x y * f y) (exterior x r) volume := by
  rw [← integrable_indicator_iff (measurableSet_exterior x r)]
  convert (integrable_cutKernel_mul hd hp hw hm hsize hf x hr).1 using 1
  funext y
  by_cases hy : y ∈ exterior x r <;> simp [cutKernel, hy]

private theorem continuousOn_radialTruncation {f : Point d → ℂ} {x : Point d}
    (hint : ∀ r, 0 < r → IntegrableOn (fun y => K x y * f y) (exterior x r) volume) :
    ContinuousOn (fun r => radialTruncation K f r x) (Ioi 0) := by
  intro r (hr : 0 < r)
  apply ContinuousAt.continuousWithinAt
  let g : Point d → ℂ := fun y => K x y * f y
  let F : ℝ → Point d → ℂ := fun t => (exterior x t).indicator g
  have heq (t : ℝ) : radialTruncation K f t x = ∫ y, F t y ∂volume :=
    (integral_indicator (measurableSet_exterior x t)).symm
  simp only [heq]
  have hnear : ∀ᶠ t in 𝓝 r, r / 2 < t := Ioi_mem_nhds (by linarith)
  have hInt (t : ℝ) (ht : 0 < t) : Integrable (F t) volume :=
    (integrable_indicator_iff (measurableSet_exterior x t)).2 (hint t ht)
  have hdom : Integrable (F (r / 2)) volume := hInt _ (half_pos hr)
  apply tendsto_integral_filter_of_dominated_convergence (fun y => ‖F (r / 2) y‖)
  · filter_upwards [hnear] with t ht
    exact (hInt t ((half_pos hr).trans ht)).aestronglyMeasurable
  · filter_upwards [hnear] with t ht
    refine ae_of_all _ fun y => ?_
    by_cases hy : y ∈ exterior x t
    · have hy' : y ∈ exterior x (r / 2) := ht.trans hy
      simp [F, hy, hy']
    · simp [F, hy]
  · exact hdom.norm
  · have hnull : (volume : Measure (Point d)) (sphere x r) = 0 :=
      Measure.addHaar_sphere_of_ne_zero _ _ hr.ne'
    have hae : ∀ᵐ y ∂volume, y ∉ sphere x r := by
      apply ae_iff.mpr
      rw [show {y : Point d | ¬ y ∉ sphere x r} = sphere x r by ext y; simp]
      exact hnull
    filter_upwards [hae] with y hy
    have hne : ‖x - y‖ ≠ r := by
      simpa only [mem_sphere, dist_eq_norm, norm_sub_rev y x] using hy
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · apply tendsto_const_nhds.congr'
      filter_upwards [Ioi_mem_nhds hlt] with t ht
      have ht' : y ∉ exterior x t := by
        change ¬ t < ‖x - y‖
        exact not_lt_of_ge (le_of_lt ht)
      have hr' : y ∉ exterior x r := by
        change ¬ r < ‖x - y‖
        exact not_lt_of_ge hlt.le
      simp [F, ht', hr']
    · apply tendsto_const_nhds.congr'
      filter_upwards [Iio_mem_nhds hgt] with t ht
      have ht' : y ∈ exterior x t := ht
      have hr' : y ∈ exterior x r := hgt
      simp [F, ht', hr']

/-- Absolute convergence and continuity in the radius hold on the full weighted space. -/
theorem singularWeightedRadialTruncation_conditional :
    Specs.AN06.Weighted.SingularWeightedRadialTruncation := by
  intro d hd T K α A hK p w hp hw f hf x
  have hint : ∀ r, 0 < r → IntegrableOn (fun y => K x y * f y) (exterior x r) volume :=
    fun _ hr => radial_integrableOn hd hp hw hK.measurable hK.size hf x hr
  exact ⟨hint, continuousOn_radialTruncation hint⟩

private theorem measurable_radialTruncation (hm : KernelMeasurable K)
    {f : Point d → ℂ} (hf : AEStronglyMeasurable f volume) (r : ℝ) (hr : 0 < r) :
    Measurable (radialTruncation K f r) := by
  let E : Set (Point d × Point d) := {z | r < ‖z.1 - z.2‖}
  let F : Point d × Point d → ℂ :=
    E.indicator (fun z => zeroDiagonal K z.1 z.2 * hf.mk f z.2)
  have hE : MeasurableSet E :=
    measurableSet_lt measurable_const
      (by fun_prop : Measurable fun z : Point d × Point d => ‖z.1 - z.2‖)
  have hF : Measurable F :=
    (((kernelMeasurable_iff K).mp hm).mul
      (hf.stronglyMeasurable_mk.measurable.comp measurable_snd)).indicator hE
  have heq (x : Point d) : radialTruncation K f r x = ∫ y, F (x, y) ∂volume := by
    change (∫ y in exterior x r, K x y * f y ∂volume) = _
    rw [← integral_indicator (measurableSet_exterior x r)]
    apply integral_congr_ae
    filter_upwards [hf.ae_eq_mk] with y hy
    by_cases h : y ∈ exterior x r
    · have hxy : x ≠ y := sub_ne_zero.mp (norm_pos_iff.mp (hr.trans h))
      have hxy' : (x, y) ∈ E := h
      simp [F, h, hxy', zeroDiagonal, Specs.AN06.SingularIntegrals.zeroDiagonal, hxy, hy]
    · have hxy' : (x, y) ∉ E := h
      simp [F, h, hxy']
  rw [show radialTruncation K f r = (fun x => ∫ y, F (x, y) ∂volume) from funext heq]
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

private theorem maximalTruncation_eq_rat {f : Point d → ℂ} {x : Point d}
    (hc : ContinuousOn (fun r => radialTruncation K f r x) (Ioi 0)) :
    maximalTruncation K f x =
      ⨆ (q : {q : ℚ // 0 < q}), ‖radialTruncation K f (q : ℚ) x‖ₑ := by
  change (⨆ (r : ℝ) (_ : 0 < r), ‖radialTruncation K f r x‖ₑ) = _
  apply le_antisymm
  · refine iSup₂_le fun r hr => ?_
    obtain ⟨u, _, hgt, hu⟩ := Real.exists_seq_rat_strictAnti_tendsto r
    have hu₀ (n : ℕ) : 0 < u n := by exact_mod_cast hr.trans (hgt n)
    have hwithin : Tendsto (fun n => (u n : ℝ)) atTop (𝓝[Ioi 0] r) :=
      tendsto_nhdsWithin_iff.mpr ⟨hu, Eventually.of_forall fun n => hr.trans (hgt n)⟩
    have hlim := (continuous_enorm.tendsto (radialTruncation K f r x)).comp
      ((hc r hr).tendsto.comp hwithin)
    apply le_of_tendsto hlim
    exact Eventually.of_forall fun n => le_iSup
      (fun q : {q : ℚ // 0 < q} => ‖radialTruncation K f (q : ℚ) x‖ₑ) ⟨u n, hu₀ n⟩
  · refine iSup_le fun q => le_iSup_of_le (q : ℚ) ?_
    exact le_iSup_of_le (show 0 < ((q : ℚ) : ℝ) by exact_mod_cast q.property) le_rfl

private theorem measurable_maximalTruncation (hd : 0 < d) (hp : 1 < p) (hw : IsAp p w)
    (hm : KernelMeasurable K) (hsize : KernelSize K A) {f : Point d → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) (weightMeasure w)) :
    Measurable (maximalTruncation K f) := by
  have heq (x : Point d) := maximalTruncation_eq_rat (K := K) (f := f) (x := x)
    (continuousOn_radialTruncation fun _ hr => radial_integrableOn hd hp hw hm hsize hf x hr)
  rw [show maximalTruncation K f = (fun x =>
    ⨆ (q : {q : ℚ // 0 < q}), ‖radialTruncation K f (q : ℚ) x‖ₑ) from funext heq]
  apply Measurable.iSup
  intro q
  exact (measurable_radialTruncation hm
    (aestronglyMeasurable_volume hw.2.1 hf.aestronglyMeasurable) _
    (by exact_mod_cast q.property)).enorm

private theorem weightMeasure_finiteOnCompacts (hw : IsWeight w) :
    IsFiniteMeasureOnCompacts (weightMeasure w) := by
  constructor
  intro s hs
  rw [weightMeasure_apply]
  exact (lintegral_ofReal_le_lintegral_enorm w).trans_lt
    (hw.2.1.integrableOn_isCompact hs).2

open private norm_real_rpow_enorm from MathGenome.Internal.HarmonicAnalysis01.AN06.SingularIntegrals.Cotlar

private theorem maximalTruncation_testBound
    (hT : Specs.AN06.Weighted.SingularOperatorTestBound)
    (hd : 0 < d) (T : Operator d) {α : ℝ} (hK : StandardKernel T K α A)
    (hp : 1 < p) (hw : IsAp p w) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (f : Point d → ℂ), ContDiff ℝ ∞ f → HasCompactSupport f →
        weightedLpNorm p w (maximalTruncation K f) ≤ C * weightedLpNorm p w f := by
  let δ : ℝ := 1 / 2
  let u : ℝ := p / δ
  have hδ : 0 < δ := by norm_num [δ]
  have hδ₁ : δ < 1 := by norm_num [δ]
  have hδi : 0 < 1 / δ := one_div_pos.mpr hδ
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hpu : p ≤ u := by dsimp [u, δ]; linarith
  have hu : 1 < u := hp.trans_le hpu
  have hwu := hw.mono hpu
  have hpow : ENNReal.ofReal u * ENNReal.ofReal δ = ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_mul (zero_lt_one.trans hu).le]
    congr 1
    exact div_mul_cancel₀ p hδ.ne'
  have hpow' : ENNReal.ofReal p * ENNReal.ofReal (1 / δ) = ENNReal.ofReal u := by
    rw [← ENNReal.ofReal_mul hp₀.le]
    simp [u, div_eq_mul_inv]
  obtain ⟨C, _, hCotlar⟩ := cotlar_inequality d hd T K α A hK δ hδ hδ₁
  obtain ⟨B, hbound⟩ := hT hd T K α A hK p w hp hw
  obtain ⟨Mp, hMp, hMaxp⟩ := hw.strongCubeMaximalBound hp
  obtain ⟨Mu, hMu, hMaxu⟩ := hwu.strongCubeMaximalBound hu
  refine ⟨(C : ℝ≥0∞) * (Mu ^ (1 / δ) * (B : ℝ≥0∞) + Mp),
    ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hδi.le hMu.ne)
        ENNReal.coe_lt_top, hMp⟩), ?_⟩
  intro f hf hc
  let : IsFiniteMeasureOnCompacts (weightMeasure w) := weightMeasure_finiteOnCompacts hw.2.1
  let μ := weightMeasure w
  let f₂ : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hc
  let v : Point d → ℂ := T (f₂.toLp f)
  let g : Point d → ℂ := fun y => ((‖v y‖ ^ δ : ℝ) : ℂ)
  have hfLp : MemLp f (ENNReal.ofReal p) μ := hf.continuous.memLp_of_hasCompactSupport hc
  have hvb : weightedLpNorm p w v ≤ (B : ℝ≥0∞) * weightedLpNorm p w f := hbound f hf hc
  have hvLp : MemLp v (ENNReal.ofReal p) μ :=
    hvb.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hfLp.eLpNorm_lt_top)
  have hvg : AEStronglyMeasurable g μ := by dsimp [g]; fun_prop
  have hg : weightedLpNorm u w g = weightedLpNorm p w v ^ δ := by
    calc
      _ = eLpNorm (fun y => ‖v y‖ₑ ^ δ) (ENNReal.ofReal u) μ :=
        eLpNorm_congr_enorm_ae hvg (by fun_prop) (Eventually.of_forall fun y =>
          norm_real_rpow_enorm (v y) hδ.le)
      _ = _ := by
        rw [eLpNorm_enorm_rpow v hvLp.aestronglyMeasurable hδ, hpow]
        rfl
  have hgLp : MemLp g (ENNReal.ofReal u) μ :=
    hg.trans_lt (ENNReal.rpow_lt_top_of_nonneg hδ.le hvLp.eLpNorm_ne_top)
  let a : Point d → ℝ≥0∞ := fun x => cubeMaximal g x ^ (1 / δ)
  let b := cubeMaximal f
  have hmgu := (hwu.memLp_cubeMaximal hu hgLp).aestronglyMeasurable
  have ha_eq : weightedLpNorm p w a = weightedLpNorm u w (cubeMaximal g) ^ (1 / δ) := by
    simpa only [weightedLpNorm, enorm_eq_self, hpow'] using
      (eLpNorm_enorm_rpow (p := ENNReal.ofReal p) (cubeMaximal g) hmgu hδi)
  have ha_le : weightedLpNorm p w a ≤ Mu ^ (1 / δ) *
      ((B : ℝ≥0∞) * weightedLpNorm p w f) := by
    rw [ha_eq]
    refine (ENNReal.rpow_le_rpow (hMaxu g hgLp) hδi.le).trans ?_
    rw [hg, ENNReal.mul_rpow_of_nonneg _ _ hδi.le, ← ENNReal.rpow_mul,
      mul_one_div_cancel hδ.ne', ENNReal.rpow_one]
    exact mul_le_mul_right hvb _
  have hM : AEStronglyMeasurable (maximalTruncation K f) μ :=
    (measurable_maximalTruncation hd hp hw hK.measurable hK.size hfLp).aestronglyMeasurable
  calc
    weightedLpNorm p w (maximalTruncation K f) ≤ (C : ℝ≥0∞) * weightedLpNorm p w (a + b) := by
      apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' _ hM
      exact Eventually.of_forall fun x => hCotlar f hf hc x
    _ ≤ (C : ℝ≥0∞) * (weightedLpNorm p w a + weightedLpNorm p w b) :=
      mul_le_mul_right (eLpNorm_add_le (by simpa using hp.le)) _
    _ ≤ (C : ℝ≥0∞) * ((Mu ^ (1 / δ) * (B : ℝ≥0∞) + Mp) * weightedLpNorm p w f) := by
      rw [add_mul, mul_assoc]
      exact mul_le_mul_right (add_le_add ha_le (hMaxp f hfLp)) _
    _ = _ := by rw [mul_assoc]

private theorem radialTruncation_sub {f g : Point d → ℂ} {x : Point d} {r : ℝ}
    (hf : IntegrableOn (fun y => K x y * f y) (exterior x r) volume)
    (hg : IntegrableOn (fun y => K x y * g y) (exterior x r) volume) :
    radialTruncation K (f - g) r x = radialTruncation K f r x - radialTruncation K g r x := by
  change (∫ y in exterior x r, K x y * (f y - g y) ∂volume) =
    (∫ y in exterior x r, K x y * f y ∂volume) - ∫ y in exterior x r, K x y * g y ∂volume
  rw [← integral_sub hf hg]
  simp only [mul_sub]

private theorem tendsto_radialTruncation_of_eLpNorm_sub (hd : 0 < d) (hp : 1 < p)
    (hw : IsAp p w) (hm : KernelMeasurable K) (hsize : KernelSize K A)
    {f : Point d → ℂ} {g : ℕ → Point d → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) (weightMeasure w))
    (hg : ∀ n, MemLp (g n) (ENNReal.ofReal p) (weightMeasure w))
    (hlim : Tendsto (fun n => weightedLpNorm p w (f - g n)) atTop (𝓝 0))
    (x : Point d) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n => radialTruncation K (g n) r x) atTop (𝓝 (radialTruncation K f r x)) := by
  rw [tendsto_iff_enorm_sub_tendsto_zero]
  let B := weightedLpNorm (holderConjugate p) (dualWeight p w) (cutKernel K x r)
  have hB : B ≠ ⊤ := (cutKernel_memLp_dual hd hp hw hm hsize x hr).eLpNorm_ne_top
  have hupper : Tendsto (fun n => weightedLpNorm p w (f - g n) * B) atTop (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const hlim (Or.inr hB)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ => zero_le) fun n => ?_
  rw [enorm_sub_rev, ← radialTruncation_sub
    (radial_integrableOn hd hp hw hm hsize hf x hr)
    (radial_integrableOn hd hp hw hm hsize (hg n) x hr)]
  exact (integrable_cutKernel_mul hd hp hw hm hsize (hf.sub (hg n)) x hr).2

/-- Fixed-radius convergence and Fatou transfer the test bound to every weighted input. -/
private theorem maximalTruncation_bound_of_tests
    (hd : 0 < d) (hp : 1 < p) (hw : IsAp p w) (hm : KernelMeasurable K)
    (hsize : KernelSize K A) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hTest : ∀ (f : Point d → ℂ), ContDiff ℝ ∞ f → HasCompactSupport f →
      weightedLpNorm p w (maximalTruncation K f) ≤ C * weightedLpNorm p w f)
    {f : Point d → ℂ} (hf : MemLp f (ENNReal.ofReal p) (weightMeasure w)) :
    weightedLpNorm p w (maximalTruncation K f) ≤ C * weightedLpNorm p w f := by
  let μ := weightMeasure w
  let : IsFiniteMeasureOnCompacts μ := weightMeasure_finiteOnCompacts hw.2.1
  have hp₁ : 1 ≤ ENNReal.ofReal p := by simpa using hp.le
  have hp₀ : 0 < p := zero_lt_one.trans hp
  let e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  choose g hgc hgs hge using fun n : ℕ =>
    hf.exist_eLpNorm_sub_le ENNReal.ofReal_ne_top hp₁ (he n)
  have hgLp (n : ℕ) : MemLp (g n) (ENNReal.ofReal p) μ :=
    (hgs n).continuous.memLp_of_hasCompactSupport (hgc n)
  have he_lim : Tendsto (fun n => ENNReal.ofReal (e n)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    change Tendsto (ENNReal.ofReal ∘ e) atTop (𝓝 (ENNReal.ofReal 0))
    exact (ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hf_lim : Tendsto (fun n => weightedLpNorm p w (f - g n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he_lim
      (fun _ => zero_le) hge
  have hgle (n : ℕ) : weightedLpNorm p w (g n) ≤ weightedLpNorm p w f + ENNReal.ofReal (e n) := by
    have heq : g n = f + (g n - f) := by abel
    conv_lhs => rw [heq]
    refine (eLpNorm_add_le hp₁).trans (add_le_add_right ?_ _)
    rw [eLpNorm_sub_comm]
    exact hge n
  let M := maximalTruncation K f
  let N : ℕ → Point d → ℝ≥0∞ := fun n => maximalTruncation K (g n)
  have hM : Measurable M := measurable_maximalTruncation hd hp hw hm hsize hf
  have hN (n : ℕ) : Measurable (N n) :=
    measurable_maximalTruncation hd hp hw hm hsize (hgLp n)
  have hmom_pointwise (x : Point d) : M x ^ p ≤ liminf (fun n => N n x ^ p) atTop := by
    let m := liminf (fun n => N n x ^ p) atTop
    have heq : (m ^ (1 / p)) ^ p = m := by
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp₀.ne', ENNReal.rpow_one]
    change M x ^ p ≤ m
    rw [← heq]
    apply (ENNReal.rpow_le_rpow_iff hp₀).mpr
    have hmx : M x = ⨆ (q : {q : ℚ // 0 < q}), ‖radialTruncation K f (q : ℚ) x‖ₑ :=
      maximalTruncation_eq_rat (continuousOn_radialTruncation
        fun _ hr => radial_integrableOn hd hp hw hm hsize hf x hr)
    rw [hmx]
    apply iSup_le
    intro q
    have hq : 0 < ((q : ℚ) : ℝ) := by exact_mod_cast q.property
    apply (ENNReal.rpow_le_rpow_iff hp₀).mp
    rw [heq]
    have htr := tendsto_radialTruncation_of_eLpNorm_sub hd hp hw hm hsize hf hgLp hf_lim x hq
    have htr' : Tendsto (fun n => ‖radialTruncation K (g n) (q : ℚ) x‖ₑ ^ p) atTop
        (𝓝 (‖radialTruncation K f (q : ℚ) x‖ₑ ^ p)) :=
      (ENNReal.continuous_rpow_const.tendsto _).comp ((continuous_enorm.tendsto _).comp htr)
    rw [← htr'.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun n =>
      ENNReal.rpow_le_rpow (le_iSup_of_le ((q : ℚ) : ℝ) (le_iSup_of_le hq le_rfl)) hp₀.le)
  have hmoment {v : Point d → ℝ≥0∞} (hv : Measurable v) :
      (∫⁻ x, v x ^ p ∂μ) = weightedLpNorm p w v ^ p := by
    rw [weightedLpNorm, eLpNorm_real_exponent hp₀ hv.aestronglyMeasurable,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp₀.ne', ENNReal.rpow_one]
    rfl
  have hlimC : Tendsto
      (fun n => (C * (weightedLpNorm p w f + ENNReal.ofReal (e n))) ^ p) atTop
      (𝓝 ((C * weightedLpNorm p w f) ^ p)) := by
    have hsum : Tendsto (fun n => weightedLpNorm p w f + ENNReal.ofReal (e n)) atTop
        (𝓝 (weightedLpNorm p w f)) := by
      simpa only [add_zero] using tendsto_const_nhds.add he_lim
    exact (ENNReal.continuous_rpow_const.tendsto _).comp (ENNReal.Tendsto.const_mul hsum (Or.inr hC))
  apply (ENNReal.rpow_le_rpow_iff hp₀).mp
  calc
    weightedLpNorm p w M ^ p = (∫⁻ x, M x ^ p ∂μ) := (hmoment hM).symm
    _ ≤ (∫⁻ x, liminf (fun n => N n x ^ p) atTop ∂μ) := lintegral_mono hmom_pointwise
    _ ≤ liminf (fun n => ∫⁻ x, N n x ^ p ∂μ) atTop :=
      lintegral_liminf_le fun n => (hN n).pow_const p
    _ ≤ (C * weightedLpNorm p w f) ^ p := by
      rw [← hlimC.liminf_eq]
      refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
      rw [hmoment (hN n)]
      exact ENNReal.rpow_le_rpow ((hTest _ (hgs n) (hgc n)).trans
        (mul_le_mul_right (hgle n) _)) hp₀.le

/-- Cotlar's inequality and the weighted bound on tests give the full maximal estimate. -/
theorem singularMaximalTruncationBound_conditional
    (hT : Specs.AN06.Weighted.SingularOperatorTestBound) :
    Specs.AN06.Weighted.SingularMaximalTruncationBound := by
  intro d hd T K α A hK p w hp hw
  obtain ⟨C, hC, htests⟩ := maximalTruncation_testBound hT hd T hK hp hw
  refine ⟨C.toNNReal, fun f hf => ⟨
    measurable_maximalTruncation hd hp hw hK.measurable hK.size hf, ?_⟩⟩
  rw [ENNReal.coe_toNNReal hC.ne]
  exact maximalTruncation_bound_of_tests hd hp hw hK.measurable hK.size hC.ne htests hf

end
end AN06.Weighted

theorem _root_.«AN06».«Weighted».«singularMaximalTruncationBound» : _root_.«Specs».«AN06».«Weighted».«SingularMaximalTruncationBound» :=
  @_root_.«AN06».«Weighted».«singularMaximalTruncationBound_conditional» (@_root_.«AN06».«Weighted».«singularOperatorTestBound»)
theorem _root_.«AN06».«Weighted».«singularWeightedRadialTruncation» : _root_.«Specs».«AN06».«Weighted».«SingularWeightedRadialTruncation» :=
  @_root_.«AN06».«Weighted».«singularWeightedRadialTruncation_conditional»
