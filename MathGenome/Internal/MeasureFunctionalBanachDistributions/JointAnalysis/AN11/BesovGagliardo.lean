import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.BesovGagliardo
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.Differences
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.Gagliardo
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.FractionalSobolev
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
open MeasureTheory P102.Fractional Set
open scoped ENNReal
open Specs.JointAnalysis.AN11.BesovGagliardo
open Specs.FourierAN06.Scales.HigherDifference
namespace JointAnalysis.AN11.BesovGagliardo

open ExpandedFA.PartIV.FractionalSobolev in
theorem coordinateEnergy : coordinateEnergyType := by
  intro d 𝕜 _ s p _ _ _ _ u
  rw [difference_energy_double_integral]
  unfold energy domainMeasure doubleEnergy
  rw [Measure.restrict_univ]
  have tr := (PiLp.volume_preserving_ofLp (Fin d)).lintegral_comp_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
  rw [← tr]
  apply lintegral_congr
  intro x
  rw [← tr]
  apply lintegral_congr
  intro y
  by_cases h : x = y
  · subst y
    simp [differenceKernel]
  have hn : y.ofLp - x.ofLp ≠ 0 := fun he =>
    h (congrArg (WithLp.toLp 2) (sub_eq_zero.mp he).symm)
  rw [differenceKernel, ite_eq_right hn, ite_eq_right h, euclideanLength, ← WithLp.ofLp_sub,
    WithLp.toLp_ofLp, ENNReal.rpow_neg, enorm_sub_rev, norm_sub_rev, div_eq_mul_inv, mul_comm]

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ}
open FourierAN06.Scales.HigherDifference (translate_ae enorm_translate)

private def inc (f : EuclideanLp d p) (h : Domain d) := ‖difference 1 h f‖ₑ ^ p.toReal

private lemma inc_eq (hp : p < ∞) (f : EuclideanLp d p) (h : Domain d) :
    inc f h = ∫⁻ x, ‖f (x+h) - f x‖ₑ ^ p.toReal := by
  have hp0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  unfold inc difference
  rw [pow_one, LinearMap.sub_apply, Module.End.one_apply, Lp.enorm_def,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp.ne (Lp.aestronglyMeasurable _),
    one_div, ENNReal.rpow_inv_rpow (ENNReal.toReal_pos hp0 hp.ne).ne']
  apply lintegral_congr_ae
  filter_upwards [Lp.coeFn_sub (translate h f) f, translate_ae h f] with x hx hx'
  simp only [hx, Pi.sub_apply, hx']

private lemma inc_meas (hp : p < ∞) (f : EuclideanLp d p) : Measurable (inc f) := by
  simp_rw [funext (inc_eq hp f)]
  have hf := (Lp.stronglyMeasurable f).measurable
  exact Measurable.lintegral_prod_right
    (((hf.comp (measurable_snd.add measurable_fst)).sub
      (hf.comp measurable_snd)).enorm.pow_const _)

private def w (a t : ℝ) := ENNReal.ofReal (t ^ (-a - 1))

private lemma tail {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫⁻ t in Ioi r, w a t) = ENNReal.ofReal (r ^ (-a)) * ENNReal.ofReal a⁻¹ := by
  have h : -a - 1 < -1 := by linarith
  unfold w
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt h hr),
    integral_Ioi_rpow_of_lt h hr, sub_add_cancel, neg_div_neg_eq, div_eq_mul_inv,
    ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := r))] with t ht
  exact Real.rpow_nonneg (hr.trans ht).le _

private lemma energy_eq [NeZero d] (hp : p < ∞) (hs : 0 < s) (hs1 : s < 1)
    (f : EuclideanLp d p) :
    energy univ s p f = ∫⁻ h, ENNReal.ofReal (‖h‖ ^ (-(d + s*p.toReal))) * inc f h := by
  let u := Lp.compMeasurePreserving (WithLp.toLp 2) (PiLp.volume_preserving_toLp (Fin d)) f
  have hu : u =ᵐ[volume] fun x => f (WithLp.toLp 2 x) :=
    Lp.coeFn_compMeasurePreserving f (PiLp.volume_preserving_toLp (Fin d))
  have hfu : (f : Domain d → ℂ) =ᵐ[domainMeasure univ] fun x => u x.ofLp := by
    rw [domainMeasure, Measure.restrict_univ]
    exact ((PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.ae_eq_comp hu).symm
  rw [energy_congr hfu, ← coordinateEnergy s p hs hs1 hp,
    ExpandedFA.PartIV.FractionalSobolev.difference_energy_representative ℂ d s p u _ hu]
  have tr := (PiLp.volume_preserving_ofLp (Fin d)).lintegral_comp_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
  rw [← tr]
  apply lintegral_congr_ae
  filter_upwards [Measure.ae_ne (volume : Measure (Domain d)) 0] with h hh
  have hn : h.ofLp ≠ 0 := fun he => hh (congrArg (WithLp.toLp 2) he)
  rw [ExpandedFA.PartIV.FractionalSobolev.differenceKernel, ite_eq_right hn,
    ExpandedFA.PartIV.FractionalSobolev.euclideanLength, WithLp.toLp_ofLp,
    ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr hh), inc_eq hp, ← tr]
  rfl

private def layer (a c : ℝ) (f : EuclideanLp d p) :=
  ∫⁻ t in Ioi (0 : ℝ), w a t * ∫⁻ h in Metric.ball (0 : Domain d) (t*c), inc f h

-- Integrating over all radii with ‖h‖ < ct gives the exact singular kernel,
-- multiplied by c^a/a where a = d + sp. The origin is a null set.
private lemma layer_eq [NeZero d] (hp : p < ∞) (hs : 0 < s) (hs1 : s < 1)
    {c : ℝ} (hc : 0 < c) (f : EuclideanLp d p) :
    layer (d + s*p.toReal) c f =
      ENNReal.ofReal (c ^ (d + s*p.toReal) / (d + s*p.toReal)) * energy univ s p f := by
  let a := (d : ℝ) + s*p.toReal
  have hd := NeZero.pos d
  have ha : 0 < a := by unfold a; positivity
  let g := fun t (h : Domain d) => (Ioi (‖h‖ / c)).indicator (w a) t * inc f h
  have mg : Measurable (Function.uncurry g) := by
    have mw : Measurable (w a) := by unfold w; fun_prop
    exact ((mw.comp measurable_fst).indicator
      (measurableSet_lt (measurable_snd.norm.div_const c) measurable_fst)).mul
      ((inc_meas hp f).comp measurable_snd)
  rw [energy_eq hp hs hs1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ h, g t h := by
      apply lintegral_congr
      intro t
      rw [← lintegral_const_mul _ (inc_meas hp f), ← lintegral_indicator measurableSet_ball]
      apply lintegral_congr
      intro h
      simp only [g, indicator, Metric.mem_ball, dist_zero_right, mem_Ioi, div_lt_iff₀ hc]
      split <;> simp [a]
    _ = _ := by
      rw [lintegral_lintegral_swap mg.aemeasurable]
      apply lintegral_congr_ae
      filter_upwards [Measure.ae_ne (volume : Measure (Domain d)) 0] with h hh
      have hr := div_pos (norm_pos_iff.mpr hh) hc
      unfold g
      rw [lintegral_mul_const _ (by apply Measurable.indicator _ measurableSet_Ioi; unfold w; fun_prop), lintegral_indicator measurableSet_Ioi,
        Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi hr.le),
        tail ha hr, Real.div_rpow (norm_nonneg _) hc.le, Real.rpow_neg hc.le, div_inv_eq_mul,
        ENNReal.ofReal_mul (by positivity), div_eq_mul_inv, ENNReal.ofReal_mul (by positivity)]
      dsimp [a]
      ac_rfl

private lemma inc_triangle (f : EuclideanLp d p) (h z : Domain d) :
    inc f h ≤ 2 ^ p.toReal * (inc f (h-z) + inc f z) := by
  have e : translate z (translate (h-z) f) = translate h f := by
    apply Lp.ext
    filter_upwards [translate_ae z (translate (h-z) f), translate_ae h f,
      (measurePreserving_add_right volume z).quasiMeasurePreserving.ae_eq_comp
        (translate_ae (h-z) f)] with x hx hy hz
    rw [hx, hy]
    simpa [Function.comp_def, add_assoc] using hz
  simp only [inc, difference, pow_one, LinearMap.sub_apply, Module.End.one_apply]
  refine le_trans (ENNReal.rpow_le_rpow ?_ ENNReal.toReal_nonneg)
    (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ ENNReal.toReal_nonneg)
  rw [← enorm_translate z (translate (h-z) f - f), map_sub, e]
  simpa only [sub_add_sub_cancel] using enorm_add_le (translate h f - translate z f)
    (translate z f - f)

private lemma cancel_vol {v x y : ℝ≥0∞} (hv : v ≠ 0) (hf : v ≠ ∞) :
    x ≤ v⁻¹ * y ↔ v * x ≤ y := by
  rw [← ENNReal.mul_le_mul_iff_right hv hf, ← mul_assoc, ENNReal.mul_inv_cancel hv hf, one_mul]

open Metric
-- Average over z in the t-ball. Both z and h-z lie in the 2t-ball.
private lemma average (hp : p < ∞) (f : EuclideanLp d p) {t : ℝ} (ht : 0 < t) :
    volume (ball (0 : Domain d) t) * modulus 1 f t ^ p.toReal ≤
    (2 ^ p.toReal * 2) * ∫⁻ h in ball (0 : Domain d) (t*2), inc f h := by
  have hp' := ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp.ne
  have hvol := measure_ball_pos (volume : Measure (Domain d)) 0 ht
  generalize he : ((2 : ℝ≥0∞) ^ p.toReal * 2) * _ = R
  suffices ∀ h : Domain d, ‖h‖ ≤ t → volume (ball (0 : Domain d) t) * inc f h ≤ R by
    have hfin : volume (ball (0 : Domain d) t) ≠ ∞ := measure_ball_ne_top
    rw [← cancel_vol hvol.ne' hfin, ← ENNReal.le_rpow_inv_iff hp']
    exact iSup₂_le fun h hh => (ENNReal.le_rpow_inv_iff hp').mpr ((cancel_vol hvol.ne' hfin).mpr (this h hh))
  intro h hh
  rw [← he, mul_assoc, two_mul, mul_comm, ← setLIntegral_const]
  refine le_trans (setLIntegral_mono' measurableSet_ball (fun z _ => inc_triangle f h z)) ?_
  rw [lintegral_const_mul' _ _ (by finiteness),
    lintegral_add_left (by exact (inc_meas hp f).comp (measurable_const.sub measurable_id))]
  refine mul_le_mul_right (add_le_add ?_ (lintegral_mono_set (ball_subset_ball (by linarith)))) _
  rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball,
    ← lintegral_sub_left_eq_self ((ball (0 : Domain d) (t*2)).indicator (inc f)) h]
  apply lintegral_mono
  intro z
  by_cases hz : z ∈ ball (0 : Domain d) t
  · have hz' : h-z ∈ ball (0 : Domain d) (t*2) := by
      simp only [mem_ball, dist_zero_right] at hz ⊢
      linarith [norm_sub_le h z]
    simp only [indicator_of_mem hz, indicator_of_mem hz', le_refl]
  · simp [hz]

private def allScales (s : ℝ) (f : EuclideanLp d p) :=
  ∫⁻ t in Ioi (0 : ℝ), w (s*p.toReal) t * modulus 1 f t ^ p.toReal

private def V (d : ℕ) := volume (ball (0 : Domain d) 1)

private lemma scale_ball [NeZero d] {t b : ℝ} (ht : 0 < t) (x : ℝ≥0∞) :
    V d * (w b t * x) = w (d+b) t * (volume (ball (0 : Domain d) t) * x) := by
  rw [Measure.addHaar_ball volume _ ht.le, finrank_euclideanSpace_fin]
  have hw : w b t = w (d+b) t * ENNReal.ofReal (t^d) := by
    unfold w
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast, ← Real.rpow_add ht, show -(↑d + b) - 1 + (d : ℝ) = -b - 1 by ring]
  rw [hw]
  unfold V
  ac_rfl

private lemma all_bounds [NeZero d] (hp : p < ∞) (hs : 0 < s) (hs1 : s < 1) :
    ∃ A B : ℝ≥0∞, A < ∞ ∧ B < ∞ ∧ ∀ f : EuclideanLp d p,
      allScales s f ≤ A * energy univ s p f ∧ energy univ s p f ≤ B * allScales s f := by
  let a := (d : ℝ) + s*p.toReal
  let K := (2 : ℝ≥0∞) ^ p.toReal * 2
  let C := fun c : ℝ => ENNReal.ofReal (c ^ a / a)
  have hd := NeZero.pos d
  have ha : 0 < a := by unfold a; positivity
  have hv : 0 < V d := measure_ball_pos volume _ one_pos
  have hv' : V d ≠ ∞ := measure_ball_ne_top
  have hc : 0 < C 1 := by unfold C; positivity
  have hk : K ≠ ∞ := by unfold K; finiteness
  refine ⟨(V d)⁻¹ * (K * C 2), (C 1)⁻¹ * V d, ?_, ?_, fun f => ⟨?_, ?_⟩⟩
  · unfold C
    finiteness
  · finiteness
  · rw [mul_assoc, mul_assoc, cancel_vol hv.ne' hv', ← layer_eq hp hs hs1 (by norm_num : (0 : ℝ) < 2)]
    unfold allScales layer
    rw [← lintegral_const_mul' _ _ hv', ← lintegral_const_mul' _ _ hk]
    refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
    rw [scale_ball (d := d) ht, mul_left_comm K]
    exact mul_le_mul_right (average hp f ht) _
  · rw [mul_assoc, cancel_vol hc.ne' ENNReal.ofReal_ne_top,
      ← layer_eq hp hs hs1 (by norm_num : (0 : ℝ) < 1)]
    unfold allScales layer
    rw [← lintegral_const_mul' _ _ hv']
    refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
    rw [scale_ball (d := d) ht, mul_one]
    apply mul_le_mul_right
    rw [mul_comm, ← setLIntegral_const]
    refine setLIntegral_mono' measurableSet_ball fun z hz => ?_
    simp only [mem_ball, dist_zero_right] at hz
    exact ENNReal.rpow_le_rpow (le_iSup₂ (f := fun h (_ : ‖h‖ ≤ t) =>
      ‖difference 1 h f‖ₑ) z hz.le) ENNReal.toReal_nonneg

private def small (s : ℝ) (f : EuclideanLp d p) :=
  ∫⁻ t in Ioo (0 : ℝ) 1, w (s*p.toReal) t * modulus 1 f t ^ p.toReal

private lemma cont_eq (hp : p < ∞) (f : EuclideanLp d p) :
    continuousNorm 1 s p f = ‖f‖ₑ + small s f ^ (p.toReal)⁻¹ := by
  have hm := FourierAN06.Scales.HigherDifference.weightedModulus_measurable 1 s f
  have hp0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  unfold continuousNorm scaleMeasure small
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp.ne hm.aestronglyMeasurable,
    one_div, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (hm.enorm.pow_const _)]
  congr 2
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have ht' := ht.1
  simp only [Pi.mul_apply, enorm_eq_self, weightedModulus,
    ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg, ← mul_assoc]
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_mul ht'.le,
    ← Real.rpow_neg_one, ← Real.rpow_add ht', show -1 + -s * p.toReal = -(s*p.toReal)-1 by ring]
  rfl

-- The overlap with (1/2, 1) allows us to include the endpoint 1 in the tail.
private lemma tail_bound (hp : p < ∞) (hs : 0 < s) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ f : EuclideanLp d p,
      allScales s f ≤ small s f + C * ‖f‖ₑ ^ p.toReal := by
  have hp' := ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp.ne
  let T := ∫⁻ t in Ioi (1/2 : ℝ), w (s*p.toReal) t
  have ht : T < ∞ := by
    unfold T
    rw [tail (mul_pos hs hp') (by norm_num)]
    finiteness
  refine ⟨T * 2 ^ p.toReal, by finiteness, fun f => ?_⟩
  unfold allScales
  rw [← Ioo_union_Ici_eq_Ioi (zero_lt_one : (0 : ℝ) < 1),
    lintegral_union measurableSet_Ici (disjoint_left.mpr fun _ hx hy => hx.2.not_ge hy)]
  apply add_le_add le_rfl
  rw [mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hp'.le]
  unfold T
  rw [← lintegral_mul_const _ (by unfold w; fun_prop)]
  refine le_trans (lintegral_mono_set (show Ici (1 : ℝ) ⊆ Ioi (1/2) from
    fun x hx => lt_of_lt_of_le (by norm_num : (1:ℝ)/2 < 1) hx)) ?_
  apply lintegral_mono
  intro t
  apply mul_le_mul_right
  exact ENNReal.rpow_le_rpow (by simpa using
    FourierAN06.Scales.HigherDifference.modulus_le 1 f t) hp'.le

private lemma diff_bounds [NeZero d] (hp : p < ∞) (hs : 0 < s) (hs1 : s < 1) :
    ∃ A B : ℝ≥0∞, 0 < A ∧ A < ∞ ∧ 0 < B ∧ B < ∞ ∧ ∀ f : EuclideanLp d p,
      continuousNorm 1 s p f ≤ A * (‖f‖ₑ + seminorm univ s p f) ∧
      ‖f‖ₑ + seminorm univ s p f ≤ B * continuousNorm 1 s p f := by
  obtain ⟨A,B,hA,hB,h⟩ := all_bounds (d := d) hp hs hs1
  obtain ⟨C,hC,ht⟩ := tail_bound (d := d) hp hs
  let q := p.toReal⁻¹
  have h1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp.ne (Fact.out : 1 ≤ p)
  have hp' : 0 < p.toReal := zero_lt_one.trans_le h1
  have hq : 0 ≤ q := inv_nonneg.mpr hp'.le
  have hq1 : q ≤ 1 := inv_le_one_of_one_le₀ h1
  refine ⟨1 + A^q, 1 + B^q + B^q * C^q, by positivity, by finiteness,
    by positivity, by finiteness, fun f => ?_⟩
  rw [cont_eq hp, seminorm, one_div]
  constructor
  · have hsm : small s f ≤ allScales s f := lintegral_mono_set Ioo_subset_Ioi_self
    have he := ENNReal.rpow_le_rpow (hsm.trans (h f).1) hq
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq] at he
    rw [add_mul, one_mul]
    exact add_le_add le_self_add (he.trans (mul_le_mul_right le_add_self _))
  · have he := ENNReal.rpow_le_rpow ((h f).2.trans (mul_le_mul_right (ht f) B)) hq
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq] at he
    have hu := he.trans (mul_le_mul_right (ENNReal.rpow_add_le_add_rpow _ _ hq hq1) (B^q))
    rw [ENNReal.mul_rpow_of_nonneg C _ hq, show q = p.toReal⁻¹ from rfl,
      ENNReal.rpow_rpow_inv hp'.ne', mul_add, ← mul_assoc] at hu
    rw [add_mul, add_mul, one_mul, add_assoc]
    exact add_le_add le_self_add (hu.trans (add_le_add
      (mul_le_mul_right le_add_self _) (mul_le_mul_right le_self_add _)))

theorem equivalence : equivalenceType := by
  intro d hd r s p _ hp hs hs1
  let : NeZero d := ⟨hd.ne'⟩
  obtain ⟨⟨A,B,hA,hAf,hB,hBf,h⟩, mem⟩ :=
    Differences.firstDifferences hd r s p p hs hs1
  obtain ⟨C,D,hC,hCf,hD,hDf,k⟩ := diff_bounds (d := d) hp hs hs1
  constructor
  · refine ⟨A*C, D*B, by positivity, by finiteness, by positivity, by finiteness, fun f => ?_⟩
    rw [mul_assoc, mul_assoc]
    exact ⟨(h f).1.trans (mul_le_mul_right (k f).1 A),
      (k f).2.trans (mul_le_mul_right (h f).2 D)⟩
  · intro T
    rw [mem T]
    constructor
    · rintro ⟨f,hf,ht,hu⟩
      refine ⟨f,hf,lt_of_le_of_lt (le_add_self.trans (k f).2) ?_,hu⟩
      finiteness
    · rintro ⟨f,hf,ht,hu⟩
      refine ⟨f,hf,lt_of_le_of_lt (k f).1 ?_,hu⟩
      finiteness

end JointAnalysis.AN11.BesovGagliardo
