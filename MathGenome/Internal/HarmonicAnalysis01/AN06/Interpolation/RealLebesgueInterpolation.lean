import MathGenome.Internal.HarmonicAnalysis01.AN06.Interpolation.LebesgueKComparison
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Interpolation.RealLebesgueInterpolation
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Batteries.Tactic.OpenPrivate

open MeasureTheory Set
open scoped ENNReal NNReal

namespace AN06.Interpolation

open LebesgueKComparisonSpec

noncomputable abbrev realLebesgueInterpolationSize :=
  @RealLebesgueInterpolationSpec.realLebesgueInterpolationSizeValue

private theorem measurable_lebesgueK {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] (μ : Measure X) (p₀ p₁ : ℝ≥0∞) (f : X → E) :
    Measurable (lebesgueK μ p₀ p₁ f) := by
  apply Monotone.measurable
  intro x y hxy
  unfold lebesgueK RearrangementSpec.lebesgueKValue
  apply le_sInf
  rintro _ ⟨g, h, hgh, rfl⟩
  refine le_trans (sInf_le (a := eLpNorm g p₀ μ + ENNReal.ofReal x * eLpNorm h p₁ μ)
    ⟨g, h, hgh, rfl⟩) ?_
  gcongr

private theorem halfLineNorm_eq_eLpNorm {r : ℝ≥0∞} (hr : r ≠ 0)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    halfLineNorm r F = eLpNorm F r dtOverT := by
  by_cases hrt : r = ∞
  · simp [RearrangementSpec.halfLineNormValue, hrt,
      eLpNorm_exponent_top hF.aestronglyMeasurable, eLpNormEssSup]
  · rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr hrt hF.aestronglyMeasurable]
    simp [RearrangementSpec.halfLineNormValue, hrt]

private theorem eLpNorm_ennreal_mono {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F G : α → ℝ≥0∞} {r : ℝ≥0∞} (hF : Measurable F) (hle : ∀ᵐ x ∂μ, F x ≤ G x) :
    eLpNorm F r μ ≤ eLpNorm G r μ := by
  apply eLpNorm_mono_enorm_ae hF.aestronglyMeasurable
  simpa using hle

private theorem rpow_add_scale {v : ℝ} (hv : 0 < v) (a b : ℝ) :
    (ENNReal.ofReal v) ^ (a + b) = ENNReal.ofReal v ^ a * ENNReal.ofReal v ^ b :=
  ENNReal.rpow_add a b (ENNReal.ofReal_pos.mpr hv).ne' ENNReal.ofReal_ne_top

private theorem lintegral_dtOverT (F : ℝ → ℝ≥0∞) :
    (∫⁻ x, F x ∂dtOverT) =
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal x⁻¹ * F x ∂volume := by
  exact lintegral_withDensity_eq_lintegral_mul_non_measurable _ (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _

/-- Change of variables in the measure of the positive half-line, including dilations. -/
private theorem dtOverT_eq_smul_map (d β : ℝ) (hd : 0 < d) (hβ : 0 < β) :
    dtOverT = ENNReal.ofReal β • dtOverT.map (fun v => d * v ^ β) := by
  have hm : Measurable (fun v : ℝ => d * v ^ β) := by fun_prop
  have hImage : (fun v : ℝ => d * v ^ β) '' Ioi 0 = Ioi 0 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact mul_pos hd (Real.rpow_pos_of_pos hx _)
    · intro hy
      have hq : 0 < y / d := div_pos hy hd
      refine ⟨(y / d) ^ β⁻¹, Real.rpow_pos_of_pos hq _, ?_⟩
      change d * ((y / d) ^ β⁻¹) ^ β = y
      rw [← Real.rpow_mul hq.le, inv_mul_cancel₀ hβ.ne', Real.rpow_one]
      field_simp
  have hDeriv (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt (fun v : ℝ => d * v ^ β) (d * (β * x ^ (β - 1))) (Ioi 0) x :=
    ((Real.hasDerivAt_rpow_const (p := β) (Or.inl hx.ne')).const_mul d).hasDerivWithinAt
  have hMono : MonotoneOn (fun v : ℝ => d * v ^ β) (Ioi 0) := by
    intro x hx y _ hxy
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.le hxy hβ.le) hd.le
  ext s hs
  have hsi : Measurable (s.indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_const.indicator hs
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs,
    lintegral_smul_measure, lintegral_map hsi hm, lintegral_dtOverT, lintegral_dtOverT,
    smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  conv_lhs => rw [← hImage]
  rw [lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioi hDeriv hMono]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hxpos : 0 < x := hx
  dsimp only
  have hdv : 0 ≤ d * (β * x ^ (β - 1)) := by positivity
  simp only [← mul_assoc] at hdv ⊢
  rw [← ENNReal.ofReal_mul hdv, ← ENNReal.ofReal_mul hβ.le]
  congr 2
  rw [Real.rpow_sub hxpos, Real.rpow_one]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hxpos β)]

private theorem eLpNorm_change_scale {r : ℝ≥0∞} {F : ℝ → ℝ≥0∞} (hF : Measurable F)
    {d β : ℝ} (hd : 0 < d) (hβ : 0 < β) :
    eLpNorm F r dtOverT = ENNReal.ofReal β ^ (1 / r).toReal *
      eLpNorm (fun v => F (d * v ^ β)) r dtOverT := by
  conv_lhs => rw [dtOverT_eq_smul_map d β hd hβ]
  rw [eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr hβ).ne',
    eLpNorm_map_measure hF.aestronglyMeasurable (by fun_prop)]
  rfl

private theorem ae_pos_real_interpolation : ∀ᵐ t ∂dtOverT, 0 < t :=
  (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem (μ := volume) measurableSet_Ioi)

/-- Monotone convergence for extended norms of nonnegative profiles, including the
essential-supremum case. -/
private theorem eLpNorm_iSup_le_of_monotone {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {r : ℝ≥0∞} (hr : r ≠ 0) {F : ℕ → α → ℝ≥0∞}
    (hF : ∀ n, Measurable (F n)) (hmono : Monotone F) {C : ℝ≥0∞}
    (hC : ∀ n, eLpNorm (F n) r μ ≤ C) :
    eLpNorm (fun x => ⨆ n, F n x) r μ ≤ C := by
  have hInf : Measurable (fun x => ⨆ n, F n x) := Measurable.iSup hF
  by_cases ht : r = ∞
  · subst r
    simp only [eLpNorm_exponent_top hInf.aestronglyMeasurable, eLpNormEssSup, enorm_eq_self]
    refine essSup_le_of_ae_le C ?_ (by isBoundedDefault)
    have h (n : ℕ) : ∀ᵐ x ∂μ, F n x ≤ C := by
      have hn := hC n
      rw [eLpNorm_exponent_top (hF n).aestronglyMeasurable, eLpNormEssSup] at hn
      exact (ENNReal.ae_le_essSup (F n)).mono (fun x hx => hx.trans (by simpa using hn))
    filter_upwards [ae_all_iff.2 h] with x hx using iSup_le hx
  · have hrpos := ENNReal.toReal_pos hr ht
    let e := ENNReal.orderIsoRpow r.toReal hrpos
    let e' := ENNReal.orderIsoRpow (1 / r.toReal) (one_div_pos.mpr hrpos)
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr ht hInf.aestronglyMeasurable]
    simp only [enorm_eq_self]
    change e' (∫⁻ x, e (⨆ n, F n x) ∂μ) ≤ C
    simp_rw [e.map_iSup]
    have hF' (n : ℕ) : Measurable (fun x => e (F n x)) := by
      simpa [e] using (hF n).pow_const r.toReal
    rw [lintegral_iSup hF' (fun n m hnm x => e.monotone (hmono hnm x)), e'.map_iSup]
    refine iSup_le fun n => ?_
    exact (eLpNorm_eq_lintegral_rpow_enorm_toReal hr ht (hF n).aestronglyMeasurable).symm.le.trans (hC n)

private theorem eLpNorm_tsum_le_ennreal {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {r : ℝ≥0∞} (hr : 1 ≤ r) {F : ℕ → α → ℝ≥0∞}
    (hF : ∀ n, Measurable (F n)) :
    eLpNorm (fun x => ∑' n, F n x) r μ ≤ ∑' n, eLpNorm (F n) r μ := by
  have heq (x : α) : (∑' n, F n x) = ⨆ n, (∑ j ∈ Finset.range n, F j) x := by
    simp only [Finset.sum_apply, ENNReal.tsum_eq_iSup_nat]
  simp_rw [heq]
  apply eLpNorm_iSup_le_of_monotone (zero_lt_one.trans_le hr).ne'
  · intro n
    have heq : (∑ j ∈ Finset.range n, F j) = fun x => ∑ j ∈ Finset.range n, F j x :=
      funext fun x => Finset.sum_apply x _ _
    rw [heq]
    exact Finset.measurable_sum _ (fun j _ => hF j)
  · intro n m hnm x
    simp only [Finset.sum_apply]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hnm)
  · exact fun n => (eLpNorm_sum_le hr).trans (ENNReal.sum_le_tsum _)

private theorem rpow_tsum_le {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (Z : ℕ → ℝ≥0∞) :
    (∑' n, Z n) ^ a ≤ ∑' n, Z n ^ a := by
  let e := ENNReal.orderIsoRpow a ha
  have he (x : ℝ≥0∞) : e x = x ^ a := rfl
  rw [← he, ENNReal.tsum_eq_iSup_nat, e.map_iSup]
  refine iSup_le fun n => ?_
  rw [he]
  refine le_trans ?_ (ENNReal.sum_le_tsum (Finset.range n))
  induction n with
  | zero => simp [ENNReal.zero_rpow_of_pos ha]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact (ENNReal.rpow_add_le_add_rpow _ _ ha.le ha₁).trans (add_le_add_left ih _)

private theorem norm_dilated_tsum_le {r : ℝ≥0∞} (hr : 1 ≤ r)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) (w : ℕ → ℝ≥0∞)
    {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) :
    eLpNorm (fun v => ∑' n, w n * F (d n * v)) r dtOverT ≤
      (∑' n, w n) * eLpNorm F r dtOverT := by
  have hFd (n : ℕ) : Measurable (fun v => F (d n * v)) :=
    hF.comp (by fun_prop)
  refine (eLpNorm_tsum_le_ennreal hr (fun n => (hFd n).const_mul (w n))).trans_eq ?_
  rw [← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro n
  rw [eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans_le hr)]
  congr 1
  simpa using (eLpNorm_change_scale (r := r) hF (hd n) zero_lt_one).symm

/-- Sum the weighted moment estimates over intervals with a positive lower endpoint
and length at most that endpoint. -/
private theorem weighted_shell_bound {R : ℝ → ℝ≥0∞} (hR : Antitone R)
    {q c v : ℝ} (hq : 1 ≤ q) (hv : 0 < v) {S : Set ℝ}
    (D : ℕ → Set ℝ) (d : ℕ → ℝ) (hd : ∀ n, 0 < d n)
    (hcover : S ⊆ ⋃ n, D n) (hD : ∀ n, MeasurableSet (D n))
    (hlower : ∀ n, ∀ s ∈ D n, d n * v ≤ s)
    (hlength : ∀ n, volume (D n) ≤ ENNReal.ofReal (d n * v)) :
    ENNReal.ofReal v ^ (c - q⁻¹) * (∫⁻ s in S, R s ^ q ∂volume) ^ q⁻¹ ≤
      ∑' n, ENNReal.ofReal (d n) ^ (q⁻¹ - c) *
        (ENNReal.ofReal (d n * v) ^ c * R (d n * v)) := by
  have hqpos : 0 < q := zero_lt_one.trans_le hq
  let Z (n : ℕ) := R (d n * v) ^ q * ENNReal.ofReal (d n * v)
  have hmoment : (∫⁻ s in S, R s ^ q ∂volume) ≤ ∑' n, Z n := by
    refine (lintegral_mono_set hcover).trans ((lintegral_iUnion_le D _).trans ?_)
    apply ENNReal.tsum_le_tsum
    intro n
    calc
      _ ≤ ∫⁻ _ in D n, R (d n * v) ^ q ∂volume :=
        setLIntegral_mono' (hD n) fun s hs => ENNReal.rpow_le_rpow (hR (hlower n s hs)) hqpos.le
      _ ≤ Z n := by
        rw [lintegral_const, Measure.restrict_apply_univ]
        exact mul_le_mul_right (hlength n) _
  calc
    _ ≤ ENNReal.ofReal v ^ (c - q⁻¹) * (∑' n, Z n) ^ q⁻¹ := by gcongr
    _ ≤ ENNReal.ofReal v ^ (c - q⁻¹) * ∑' n, Z n ^ q⁻¹ := by
      gcongr
      exact rpow_tsum_le (inv_pos.mpr hqpos) (inv_le_one_of_one_le₀ hq) Z
    _ = _ := by
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro n
      have hdv := mul_pos (hd n) hv
      simp only [Z, ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hqpos.le),
        ENNReal.rpow_rpow_inv hqpos.ne', ENNReal.ofReal_mul (hd n).le,
        ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
      calc
        _ = (ENNReal.ofReal (d n) ^ q⁻¹ *
            (ENNReal.ofReal v ^ (c - q⁻¹) * ENNReal.ofReal v ^ q⁻¹)) * R (d n * v) := by ac_rfl
        _ = (ENNReal.ofReal (d n) ^ ((q⁻¹ - c) + c) * ENNReal.ofReal v ^ c) * R (d n * v) := by
          rw [← rpow_add_scale hv, sub_add_cancel, sub_add_cancel]
        _ = _ := by rw [rpow_add_scale (hd n)]; ac_rfl

private theorem dyadic_head_bound {R : ℝ → ℝ≥0∞} (hR : Antitone R)
    {q c v : ℝ} (hq : 1 ≤ q) (hv : 0 < v) :
    ENNReal.ofReal v ^ (c - q⁻¹) * (∫⁻ s in Ioo 0 v, R s ^ q ∂volume) ^ q⁻¹ ≤
      ∑' n : ℕ, (ENNReal.ofReal (1 / 2) ^ (q⁻¹ - c)) ^ (n + 1) *
        (ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1) * v) ^ c * R ((1 / 2 : ℝ) ^ (n + 1) * v)) := by
  let d (n : ℕ) := (1 / 2 : ℝ) ^ (n + 1)
  let D (n : ℕ) := Ioc (d n * v) ((1 / 2 : ℝ) ^ n * v)
  have hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  have hcover : Ioo 0 v ⊆ ⋃ n, D n := by
    intro s hs
    obtain ⟨n, hn, hns⟩ := exists_nat_pow_near_of_lt_one (div_pos hs.1 hv)
      ((div_le_iff₀ hv).2 (by simpa using hs.2.le)) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    exact mem_iUnion.mpr ⟨n, (lt_div_iff₀ hv).mp hn, (div_le_iff₀ hv).mp hns⟩
  have hlength (n : ℕ) : volume (D n) ≤ ENNReal.ofReal (d n * v) := by
    dsimp [D, d]
    rw [Real.volume_Ioc]
    apply ENNReal.ofReal_le_ofReal
    rw [pow_succ]
    ring_nf
    exact le_rfl
  refine (weighted_shell_bound hR hq hv D d hd hcover
    (fun _ => measurableSet_Ioc) (fun _ _ hs => hs.1.le) hlength).trans_eq ?_
  apply tsum_congr
  intro n
  dsimp only [d]
  rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2), ← ENNReal.rpow_natCast_mul,
    mul_comm (↑(n + 1) : ℝ), ENNReal.rpow_mul_natCast]

private theorem dyadic_tail_bound {R : ℝ → ℝ≥0∞} (hR : Antitone R)
    {q c v : ℝ} (hq : 1 ≤ q) (hv : 0 < v) :
    ENNReal.ofReal v ^ (c - q⁻¹) * (∫⁻ s in Ioi v, R s ^ q ∂volume) ^ q⁻¹ ≤
      ∑' n : ℕ, (ENNReal.ofReal 2 ^ (q⁻¹ - c)) ^ n *
        (ENNReal.ofReal ((2 : ℝ) ^ n * v) ^ c * R ((2 : ℝ) ^ n * v)) := by
  let d (n : ℕ) := (2 : ℝ) ^ n
  let D (n : ℕ) := Ico (d n * v) (d (n + 1) * v)
  have hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  have hcover : Ioi v ⊆ ⋃ n, D n := by
    intro s hs
    obtain ⟨n, hn, hns⟩ := exists_nat_pow_near
      ((le_div_iff₀ hv).2 (by simpa using hs.le)) (by norm_num : (1 : ℝ) < 2)
    exact mem_iUnion.mpr ⟨n, (le_div_iff₀ hv).mp hn, (div_lt_iff₀ hv).mp hns⟩
  have hlength (n : ℕ) : volume (D n) ≤ ENNReal.ofReal (d n * v) := by
    dsimp [D, d]
    rw [Real.volume_Ico]
    apply ENNReal.ofReal_le_ofReal
    rw [pow_succ]
    ring_nf
    exact le_rfl
  refine (weighted_shell_bound hR hq hv D d hd hcover
    (fun _ => measurableSet_Ico) (fun _ _ hs => hs.1) hlength).trans_eq ?_
  apply tsum_congr
  intro n
  dsimp only [d]
  rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.rpow_natCast_mul,
    mul_comm (n : ℝ), ENNReal.rpow_mul_natCast]

section RearrangementEstimates

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
  {μ : Measure X} {f : X → E}

private theorem measurable_head (p₀ : ℝ≥0∞) :
    Measurable (rearrangementHead μ p₀ f) := by
  apply Monotone.measurable
  intro x y hxy
  exact ENNReal.rpow_le_rpow (lintegral_mono_set (Ioo_subset_Ioo_right hxy))
    (inv_nonneg.mpr ENNReal.toReal_nonneg)

private theorem measurable_tail (p₁ : ℝ≥0∞) :
    Measurable (rearrangementTail μ p₁ f) := by
  unfold rearrangementTail rearrangementTailValue
  split_ifs
  · exact measurable_rearrangement μ f
  · apply Antitone.measurable
    intro x y hxy
    exact ENNReal.rpow_le_rpow (lintegral_mono_set (Ioi_subset_Ioi hxy))
      (inv_nonneg.mpr ENNReal.toReal_nonneg)

private theorem geometric_head_finite {a c : ℝ} (hac : c < a) :
    (∑' n : ℕ, (ENNReal.ofReal (1 / 2) ^ (a - c)) ^ (n + 1)) < ∞ := by
  have hbase : ENNReal.ofReal (1 / 2) ^ (a - c) < 1 := by
    rw [ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    simpa using ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1) |>.mpr
      (Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hac))
  rw [ENNReal.tsum_geometric_add_one]
  exact ENNReal.mul_lt_top (hbase.trans ENNReal.one_lt_top) (ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hbase))

private theorem geometric_tail_finite {b c : ℝ} (hbc : b < c) :
    (∑' n : ℕ, (ENNReal.ofReal 2 ^ (b - c)) ^ n) < ∞ := by
  apply tsum_geometric_lt_top.mpr
  rw [ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
  simpa using ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1) |>.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hbc))

private theorem weighted_rearrangementK_norm_le {p₀ p₁ : ℝ≥0∞} {c : ℝ}
    (h₀ : 1 ≤ p₀) (h₁ : p₀ < p₁) (hbc : p₁.toReal⁻¹ < c) (hca : c < p₀.toReal⁻¹) :
    ∃ C : ℝ≥0∞, C < ∞ ∧
      ∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] (μ : Measure X) (f : X → E)
        {r : ℝ≥0∞}, 1 ≤ r →
        eLpNorm (fun v => ENNReal.ofReal v ^ (c - p₀.toReal⁻¹) *
          rearrangementK μ p₀ p₁ f v) r dtOverT ≤
        C * eLpNorm (fun v => ENNReal.ofReal v ^ c * rearrangement μ f v) r dtOverT := by
  let a := p₀.toReal⁻¹
  let b := p₁.toReal⁻¹
  let wH (n : ℕ) := (ENNReal.ofReal (1 / 2) ^ (a - c)) ^ (n + 1)
  let wT (n : ℕ) := (ENNReal.ofReal 2 ^ (b - c)) ^ n
  let CH := ∑' n, wH n
  let CT := ∑' n, wT n
  refine ⟨CH + CT + 1, ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
    ⟨geometric_head_finite hca, geometric_tail_finite hbc⟩, ENNReal.one_lt_top⟩, ?_⟩
  intro X E _ _ μ f r hr
  let R := rearrangement μ f
  let F (v : ℝ) := ENNReal.ofReal v ^ c * R v
  let H (v : ℝ) := ENNReal.ofReal v ^ (c - a) * rearrangementHead μ p₀ f v
  let T (v : ℝ) := ENNReal.ofReal v ^ (c - b) * rearrangementTail μ p₁ f v
  have hR : Measurable R := measurable_rearrangement μ f
  have hF : Measurable F := (by fun_prop : Measurable (fun v : ℝ => ENNReal.ofReal v ^ c)).mul hR
  have hH : Measurable H := (by fun_prop : Measurable (fun v : ℝ => ENNReal.ofReal v ^ (c - a))).mul
    (measurable_head p₀)
  have hT : Measurable T := (by fun_prop : Measurable (fun v : ℝ => ENNReal.ofReal v ^ (c - b))).mul
    (measurable_tail p₁)
  have h₀r : 1 ≤ p₀.toReal := by
    exact_mod_cast (ENNReal.toReal_mono (h₁.trans_le le_top).ne h₀)
  have hHnorm : eLpNorm H r dtOverT ≤ CH * eLpNorm F r dtOverT := by
    refine (eLpNorm_ennreal_mono hH ?_).trans
      (norm_dilated_tsum_le hr hF wH (d := fun n => (1 / 2 : ℝ) ^ (n + 1)) (by intro n; positivity))
    filter_upwards [ae_pos_real_interpolation] with v hv
    exact dyadic_head_bound (antitone_rearrangement μ f) h₀r hv
  have hTnorm : eLpNorm T r dtOverT ≤ (CT + 1) * eLpNorm F r dtOverT := by
    by_cases ht : p₁ = ∞
    · have hTF : T = F := by
        funext v
        simp [T, F, R, b, ht, rearrangementTail, rearrangementTailValue]
      rw [hTF]
      exact le_trans (one_mul _).symm.le (mul_le_mul_left le_add_self _)
    · have h₁r : 1 ≤ p₁.toReal := by
        exact_mod_cast (ENNReal.toReal_mono ht (h₀.trans h₁.le))
      refine le_trans ((eLpNorm_ennreal_mono hT ?_).trans
        (norm_dilated_tsum_le hr hF wT (d := fun n => (2 : ℝ) ^ n) (by intro n; positivity))) ?_
      · filter_upwards [ae_pos_real_interpolation] with v hv
        simpa only [T, rearrangementTail, rearrangementTailValue, ite_eq_right ht] using
          dyadic_tail_bound (antitone_rearrangement μ f) (c := c) h₁r hv
      · exact mul_le_mul_left le_self_add _
  have heq : (fun v => ENNReal.ofReal v ^ (c - a) *
        rearrangementK μ p₀ p₁ f v) =ᵐ[dtOverT] H + T := by
    filter_upwards [ae_pos_real_interpolation] with v hv
    simp only [H, T, Pi.add_apply, rearrangementK, rearrangementKValue, mul_add, ← mul_assoc,
      ← rpow_add_scale hv]
    congr 3
    change c - a + (a - b) = c - b
    ring
  rw [eLpNorm_congr_ae heq, add_assoc, add_mul]
  exact (eLpNorm_add_le hr).trans (add_le_add hHnorm hTnorm)

end RearrangementEstimates

open private inv_two_le_dtOverT_Ioo_half from MathGenome.Internal.HarmonicAnalysis01.AN06.Interpolation.LorentzEmbeddings

private theorem dtOverT_ne_zero : dtOverT ≠ 0 := by
  intro h
  have hl := inv_two_le_dtOverT_Ioo_half (t := 2) (by norm_num)
  simp [h] at hl

/-- Off the algebraic sum every positive-scale cost is infinite. -/
private theorem interpolationSize_finite_imp_sum
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {p₀ p₁ r : ℝ≥0∞} {θ : ℝ} {f : X → E} (hr : r ≠ 0)
    (h : realLebesgueInterpolationSize μ p₀ p₁ θ r f < ∞) :
    MemLebesgueSum μ p₀ p₁ f := by
  by_contra hsum
  let K (t : ℝ) := ENNReal.ofReal t ^ (-θ) * lebesgueK μ p₀ p₁ f t
  have hK : Measurable K := (by fun_prop : Measurable (fun t : ℝ => ENNReal.ofReal t ^ (-θ))).mul
    (measurable_lebesgueK μ p₀ p₁ f)
  have htop : K =ᵐ[dtOverT] fun _ => ∞ := by
    filter_upwards [ae_pos_real_interpolation] with t ht
    have hk : lebesgueK μ p₀ p₁ f t = ∞ :=
      not_lt_top_iff.mp (fun hfin => hsum ((lebesgueK_lt_top_iff μ p₀ p₁ f t).mp hfin))
    exact show K t = ∞ from by
      simp [K, hk, ENNReal.mul_top, (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr ht)
        ENNReal.ofReal_ne_top (p := -θ)).ne']
  change halfLineNorm r K < ∞ at h
  rw [halfLineNorm_eq_eLpNorm hr hK, eLpNorm_congr_ae htop,
    eLpNorm_const ∞ hr dtOverT_ne_zero, enorm_eq_self] at h
  have hv : dtOverT univ ≠ 0 := by
    simpa [Measure.measure_univ_eq_zero] using dtOverT_ne_zero
  have hp : dtOverT univ ^ (1 / r.toReal) ≠ 0 := by
    simp [ENNReal.rpow_eq_zero_iff, hv]
  rw [ENNReal.top_mul hp] at h
  exact lt_irrefl _ h

/-- Real interpolation of the Lebesgue couple, including the infinite endpoint
for either the upper Lebesgue exponent or the secondary exponent. -/
theorem realLebesgueInterpolation : RealLebesgueInterpolationSpec.RealLebesgueInterpolation := by
  intro p₀ p₁ θ p r hp₀ hp₁ hθ hθ₁ hp hr
  let a := p₀.toReal⁻¹
  let b := p₁.toReal⁻¹
  let β := kExponent p₀ p₁
  let c := 1 / p
  have hβ : 0 < β := (lebesgueK_scale hp₀ hp₁ (t := 1) one_pos).1
  have hab : β = a - b := rfl
  have hca_eq : c - a = β * (-θ) := by
    change c = (1 - θ) * a + θ * b at hp
    rw [hp, hab]
    ring
  have hbc : b < c := by
    have he : c - b = β * (1 - θ) := by linarith [hca_eq, hab]
    exact sub_pos.mp (he ▸ mul_pos hβ (sub_pos.mpr hθ₁))
  have hca : c < a := sub_neg.mp (hca_eq ▸ mul_neg_of_pos_of_neg hβ (neg_neg_of_pos hθ))
  have hr₀ : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  have hp₀pos : 0 < p₀ := zero_lt_one.trans_le hp₀
  have hp₀top : p₀ ≠ ∞ := (hp₁.trans_le le_top).ne
  obtain ⟨C, hCpos, hC⟩ := rearrangementK_le_lebesgueK hp₀ hp₁
  obtain ⟨D, hDfin, hD⟩ := weighted_rearrangementK_norm_le hp₀ hp₁ hbc hca
  let M := ENNReal.ofReal β ^ (1 / r).toReal
  have hMpos : 0 < M := ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hβ) ENNReal.ofReal_ne_top
  have hMfin : M < ∞ := by
    exact ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
  let A : ℝ≥0∞ := (C : ℝ≥0∞) * M⁻¹
  let B : ℝ≥0∞ := M * (2 * D) + 1
  have hAfin : A < ∞ := ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.inv_lt_top.mpr hMpos)
  have hBfin : B < ∞ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top hMfin (ENNReal.mul_lt_top (by simp) hDfin), ENNReal.one_lt_top⟩
  have hApos : 0 < A :=
    ENNReal.mul_pos (ENNReal.coe_pos.mpr hCpos).ne' (ENNReal.inv_ne_zero.mpr hMfin.ne)
  have hBpos : 0 < B := lt_of_lt_of_le one_pos le_add_self
  refine ⟨A.toNNReal, B.toNNReal, ENNReal.toNNReal_pos hApos.ne' hAfin.ne,
    ENNReal.toNNReal_pos hBpos.ne' hBfin.ne, ?_⟩
  intro X E _ _ μ _ f hf
  let K (t : ℝ) := ENNReal.ofReal t ^ (-θ) * lebesgueK μ p₀ p₁ f t
  let W (v : ℝ) := K (v ^ β)
  let G (v : ℝ) := ENNReal.ofReal v ^ (c - a) * rearrangementK μ p₀ p₁ f v
  let F (v : ℝ) := ENNReal.ofReal v ^ c * rearrangement μ f v
  have hK : Measurable K := (by fun_prop : Measurable (fun t : ℝ => ENNReal.ofReal t ^ (-θ))).mul
    (measurable_lebesgueK μ p₀ p₁ f)
  have hW : Measurable W := hK.comp (by fun_prop)
  have hF : Measurable F := (by fun_prop : Measurable (fun v : ℝ => ENNReal.ofReal v ^ c)).mul
    (measurable_rearrangement μ f)
  have hscale : eLpNorm K r dtOverT = M * eLpNorm W r dtOverT := by
    simpa [M, W] using eLpNorm_change_scale (r := r) hK (d := 1) one_pos hβ
  have hweight {v : ℝ} (hv : 0 < v) :
      W v = ENNReal.ofReal v ^ (c - a) * lebesgueK μ p₀ p₁ f (v ^ β) := by
    dsimp only [W, K]
    rw [← ENNReal.ofReal_rpow_of_pos hv, ← ENNReal.rpow_mul, hca_eq]
  have hGmeas : Measurable G := by
    have hh : Measurable (rearrangementHead μ p₀ f) := measurable_head p₀
    have ht : Measurable (rearrangementTail μ p₁ f) := measurable_tail p₁
    unfold G rearrangementK rearrangementKValue
    fun_prop
  have hlo : eLpNorm F r dtOverT ≤ (C : ℝ≥0∞) * eLpNorm W r dtOverT := by
    rw [← eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans_le hr)]
    apply eLpNorm_ennreal_mono hF
    filter_upwards [ae_pos_real_interpolation] with v hv
    rw [hweight hv]
    have hB : rearrangementK μ p₀ p₁ f v ≤
        (C : ℝ≥0∞) * lebesgueK μ p₀ p₁ f (v ^ β) := by
      by_cases hsum : MemLebesgueSum μ p₀ p₁ f
      · exact hC hv hsum
      · have htop : lebesgueK μ p₀ p₁ f (v ^ β) = ∞ :=
          not_lt_top_iff.mp (fun hfin => hsum ((lebesgueK_lt_top_iff μ p₀ p₁ f _).mp hfin))
        simp [htop, ENNReal.mul_top, (ENNReal.coe_pos.mpr hCpos).ne']
    calc
      F v = ENNReal.ofReal v ^ (c - a) * (ENNReal.ofReal v ^ a * rearrangement μ f v) := by
        rw [← mul_assoc, ← rpow_add_scale hv, sub_add_cancel]
      _ ≤ ENNReal.ofReal v ^ (c - a) * rearrangementHead μ p₀ f v :=
        mul_le_mul_right (rearrangement_mul_scale_le_head hp₀pos hp₀top hv) _
      _ ≤ ENNReal.ofReal v ^ (c - a) * rearrangementK μ p₀ p₁ f v :=
        mul_le_mul_right le_self_add _
      _ ≤ ENNReal.ofReal v ^ (c - a) * ((C : ℝ≥0∞) * lebesgueK μ p₀ p₁ f (v ^ β)) :=
        mul_le_mul_right hB _
      _ = _ := by ac_rfl
  have hup : eLpNorm W r dtOverT ≤ 2 * (D * eLpNorm F r dtOverT) := by
    refine (eLpNorm_ennreal_mono hW (G := fun v => 2 * G v) ?_).trans ?_
    · filter_upwards [ae_pos_real_interpolation] with v hv
      rw [hweight hv]
      have hk := lebesgueK_le_rearrangementK hp₀ hp₁ hv hf
      change _ ≤ 2 * (ENNReal.ofReal v ^ (c - a) * rearrangementK μ p₀ p₁ f v)
      rw [mul_left_comm]
      exact mul_le_mul_right hk _
    · rw [eLpNorm_const_mul_ennreal hGmeas.aestronglyMeasurable]
      exact mul_le_mul_right (hD μ f hr) _
  have hreal : realLebesgueInterpolationSize μ p₀ p₁ θ r f = eLpNorm K r dtOverT :=
    halfLineNorm_eq_eLpNorm hr₀ hK
  have hlorentz : lorentzSize μ p r f = eLpNorm F r dtOverT := halfLineNorm_eq_eLpNorm hr₀ hF
  have hl : lorentzSize μ p r f ≤ A * realLebesgueInterpolationSize μ p₀ p₁ θ r f := by
    rw [hlorentz, hreal, hscale]
    refine hlo.trans_eq ?_
    simp [A, mul_assoc, ← mul_assoc M⁻¹, ENNReal.inv_mul_cancel hMpos.ne' hMfin.ne]
  have hu : realLebesgueInterpolationSize μ p₀ p₁ θ r f ≤ B * lorentzSize μ p r f := by
    rw [hreal, hlorentz, hscale]
    refine (mul_le_mul_right hup M).trans ?_
    simp only [B, add_mul, one_mul, mul_assoc]
    exact le_self_add
  rw [ENNReal.coe_toNNReal hAfin.ne, ENNReal.coe_toNNReal hBfin.ne]
  refine ⟨hl, hu, ?_⟩
  constructor
  · intro hfL
    have hfK := hu.trans_lt (ENNReal.mul_lt_top hBfin hfL)
    exact ⟨interpolationSize_finite_imp_sum hr₀ hfK, hfK⟩
  · rintro ⟨_, hfK⟩
    exact hl.trans_lt (ENNReal.mul_lt_top hAfin hfK)

end AN06.Interpolation
