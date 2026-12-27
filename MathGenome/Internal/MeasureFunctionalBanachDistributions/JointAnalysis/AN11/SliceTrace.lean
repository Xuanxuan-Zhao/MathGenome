import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.BesovGagliardo
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.FourierSobolev.P102.Trace.FlatTrace
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Covering.DensityTheorem
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.SliceTrace
import MathGenome.Internal.FourierSobolev.P102.Fractional.Localization

/-!
## AN11-C05-05, continuous slices and the bounded flat trace

Use the first-difference characterization at both orders. For the Lp-valued
profile f, average over [t,t+2⁻ᵏ]. The difference of two consecutive averages
is half the average of a normal increment over the shorter interval. Hölder
bounds this uniformly in t by the bulk modulus times the inverse p-th root
of the interval length. The same bound holds for tangential increments of
an average at its own scale.

Thus the error in replacing the limit by its kth average is bounded by
the tail of these costs. Weighting that tail at order r = s - 1/p gives
a one-sided sum of bulk samples at order s with weights 2^(-jr).
The summable weights give uniform convergence and the boundary sequence
estimate. Differentiation of averages identifies the limit almost everywhere.
-/

noncomputable section
open MeasureTheory P102.Fractional Set
open scoped ENNReal
open Specs.AN06.Fourier Specs.FourierAN06.Scales
open Specs.FourierAN06.Scales.HigherDifference (EuclideanLp)
open Specs.JointAnalysis.AN11.SliceTrace
namespace JointAnalysis.AN11.SliceTrace

variable {n : ℕ} {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem point_preserving (n : ℕ) :
    MeasurePreserving (fun z : ℝ × Domain n => point z.1 z.2)
      (volume.prod volume) volume := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm _
  have e := (PiLp.volume_preserving_toLp (Fin (n+1))).comp
    (h.comp ((MeasurePreserving.id (volume : Measure ℝ)).prod
      (PiLp.volume_preserving_ofLp (Fin n))))
  convert e using 1
  funext z
  change _ = WithLp.toLp 2 (Fin.insertNth (α := fun _ : Fin (n+1) => ℝ) 0 z.1 z.2.ofLp)
  rw [Fin.insertNth_zero']
  rfl

theorem positive_slices {u : Half n s p} {v : Bulk n s p} {f : ℝ → EuclideanLp n p}
    (hv : Extends v u) (hf : Slices v f) :
    ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      (⇑(f t)) =ᵐ[volume] fun x => firstProjection u (point t x) := by
  have he : ∀ᵐ y ∂(volume : Measure (Domain (n+1))),
      y ∈ upperHalfSpace n → firstProjection v y = firstProjection u y :=
    (ae_restrict_iff' (measurableSet_lt measurable_const (by
      change Measurable (fun y : Domain (n+1) => y 0)
      fun_prop))).mp hv
  have ha := Measure.ae_ae_of_ae_prod ((point_preserving n).quasiMeasurePreserving.ae he)
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  filter_upwards [hf.2, ha] with t ht ht' hpos
  apply ht.trans
  filter_upwards [ht'] with x hx
  exact hx (by simpa [upperHalfSpace, point] using hpos)

/-- Agreement on the open half-space determines every nonnegative slice. -/
theorem independent {u : Half n s p} {v w : Bulk n s p} {f g : ℝ → EuclideanLp n p}
    (hv : Extends v u) (hw : Extends w u) (hf : Slices v f) (hg : Slices w g) :
    EqOn f g (Ici 0) := by
  have he : f =ᵐ[volume.restrict (Ioi (0 : ℝ))] g := by
    filter_upwards [positive_slices hv hf, positive_slices hw hg] with t ht ht'
    exact Lp.ext (ht.trans ht'.symm)
  have hp := Measure.eqOn_open_of_ae_eq he isOpen_Ioi hf.1.continuousOn hg.1.continuousOn
  exact hp.of_subset_closure hf.1.continuousOn hg.1.continuousOn Ioi_subset_Ici_self
    (by rw [closure_Ioi])

theorem half_of_whole (h : wholeType) : halfType := by
  intro n hn s p _ hp hfin hs hs' r
  obtain ⟨T, ht, C, hc, hb⟩ := h hn s p hp hfin hs hs' r
  have hs0 : 0 < s := lt_of_le_of_lt (by positivity) hs
  obtain ⟨R, hr⟩ := (even_reflection n s hs0 hs' p hfin.ne (𝕜 := ℂ)).2.2
  refine ⟨(T 0).comp R, C * 4, ENNReal.mul_lt_top hc (by norm_num), fun u => ?_⟩
  have he : Extends (R u) u := by
    have ha := (hr u).1
    simp only [domainMeasure, Measure.restrict_univ] at ha
    apply (ae_restrict_iff' (show MeasurableSet (upperHalfSpace n) from
      measurableSet_lt measurable_const (show Measurable (fun y : Domain (n+1) => y 0) by
        fun_prop))).mpr
    filter_upwards [ha] with x hx hx'
    change 0 < x 0 at hx'
    exact hx.trans (by simp [evenExtend, hx', hx'.ne']; rfl)
  refine ⟨?_, ⟨R u, he, _, ht _, rfl⟩, fun v hv f hf =>
    independent hv he hf (ht _) (mem_Ici.mpr le_rfl)⟩
  unfold Bound
  apply (hb (R u)).trans
  rw [mul_assoc]
  apply mul_le_mul_right
  rw [← ofReal_norm, ← ofReal_norm]
  convert ENNReal.ofReal_le_ofReal (hr u).2 using 1
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
  norm_num

open Metric Filter TopologicalSpace
open scoped Topology
private theorem strong_of_dist {E : Type} [MetricSpace E] [SecondCountableTopology E]
    (f : ℝ → E) (hf : ∀ y, Measurable (fun t => dist (f t) y)) : StronglyMeasurable f := by
  let := borel E
  have : BorelSpace E := ⟨rfl⟩
  apply Measurable.stronglyMeasurable
  apply measurable_of_isOpen
  intro U hU
  choose! r hr hsub using Metric.isOpen_iff.mp hU
  obtain ⟨s, hs, hc, he⟩ := countable_cover_nhdsWithin
    (s := U) (f := fun y => ball y (r y)) (fun y hy =>
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (hr y hy)))
  rw [he.antisymm (iUnion₂_subset fun y hy => hsub y (hs hy)), preimage_iUnion₂]
  exact MeasurableSet.biUnion hc fun y _ => measurableSet_lt (hf y) measurable_const

def Profile (u : Domain (n+1) → ℂ) (f : ℝ → EuclideanLp n p) : Prop :=
  ∀ᵐ t : ℝ, (⇑(f t)) =ᵐ[volume] fun x => u (point t x)

private theorem swapped (n : ℕ) :
    MeasurePreserving (fun z : Domain n × ℝ => point z.2 z.1)
      (volume.prod volume) volume :=
  (point_preserving n).comp Measure.measurePreserving_swap

theorem profile_norm (hp : p ≠ ∞) {u : Domain (n+1) → ℂ} (hu : MemLp u p volume)
    {f : ℝ → EuclideanLp n p} (hf : Profile u f) (hm : AEStronglyMeasurable f volume) :
    eLpNorm f p volume = eLpNorm u p volume := by
  have hp0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  rw [← eLpNorm_comp_measurePreserving hu.aestronglyMeasurable (swapped n),
    ← P102.Trace.eLpNorm_section_profile hp0 hp (hu.comp_measurePreserving (swapped n)),
    ← eLpNorm_norm f hm]
  apply eLpNorm_congr_ae
  filter_upwards [hf] with t ht
  exact (Lp.norm_def (f t)).trans (congrArg ENNReal.toReal (eLpNorm_congr_ae ht))

theorem exists_profile (hp : p ≠ ∞) {u : Domain (n+1) → ℂ} (hu : MemLp u p volume) :
    ∃ f : ℝ → EuclideanLp n p, Profile u f ∧ MemLp f p volume := by
  classical
  have hp0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have : Fact (p ≠ ∞) := ⟨hp⟩
  let F := hu.aestronglyMeasurable.mk u
  have hF : Measurable F := hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  let g (t : ℝ) (x : Domain n) := F (point t x)
  have hg : Measurable (fun z : Domain n × ℝ => g z.2 z.1) := hF.comp (swapped n).measurable
  let f (t : ℝ) := if h : MemLp (g t) p volume then h.toLp _ else (0 : EuclideanLp n p)
  have hf : Profile u f := by
    have ha := P102.Trace.MemLp_sections hp0 hp
      ((hu.ae_eq hu.aestronglyMeasurable.ae_eq_mk).comp_measurePreserving (swapped n))
    filter_upwards [ha, Measure.ae_ae_of_ae_prod
      ((point_preserving n).quasiMeasurePreserving.ae hu.aestronglyMeasurable.ae_eq_mk)] with t ht ht'
    rw [show f t = ht.toLp _ from dite_eq_left ht]
    exact ht.coeFn_toLp.trans (Filter.EventuallyEq.symm ht')
  suffices hm : StronglyMeasurable f from
    ⟨f, hf, (profile_norm hp hu hf hm.aestronglyMeasurable).trans_lt hu⟩
  apply strong_of_dist
  intro y
  have meas {a : ℝ → Domain n → ℂ} (ha : Measurable (fun z : Domain n × ℝ => a z.2 z.1)) :
      Measurable (fun t => eLpNorm (a t) p volume) := by
    simp_rw [fun t => eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp
      (show AEStronglyMeasurable (a t) volume from
        (ha.comp measurable_prodMk_right).aestronglyMeasurable)]
    exact (ha.enorm.pow_const _).lintegral_prod_left'.pow_const _
  have hs : MeasurableSet {t | MemLp (g t) p volume} := by
    simp only [memLp_iff]
    exact measurableSet_lt (meas hg) measurable_const
  have hy := meas (a := fun t x => g t x - y x)
    (hg.sub ((Lp.stronglyMeasurable y).measurable.comp measurable_fst))
  convert hy.ennreal_toReal.piecewise hs (measurable_const (a := dist 0 y)) using 1
  funext t
  symm
  by_cases h : MemLp (g t) p volume
  · rw [piecewise_eq_of_mem _ _ _ (show t ∈ {t | MemLp (g t) p volume} from h),
      dist_eq_norm, Lp.norm_def, show f t = h.toLp _ from dite_eq_left h]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae
      ((Lp.coeFn_sub (h.toLp _) y).trans (h.coeFn_toLp.sub (Filter.EventuallyEq.rfl))).symm)
  · simp [piecewise, f, h]

section Averages
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def avg (f : ℝ → E) (a t : ℝ) := a⁻¹ • ∫ x in t..t+a, f x

open intervalIntegral
theorem avg_cont {f : ℝ → E} (hf : LocallyIntegrable f volume) (a : ℝ) :
    Continuous (avg f a) := by
  have hi : ∀ x y, IntervalIntegrable f volume x y := fun _ _ =>
    (intervalIntegrable_iff').mpr (hf.integrableOn_isCompact isCompact_uIcc)
  have h := continuous_primitive hi 0
  have eq (t : ℝ) : avg f a t =
      a⁻¹ • ((∫ x in (0:ℝ)..t+a, f x) - ∫ x in (0:ℝ)..t, f x) := by
    rw [← integral_add_adjacent_intervals (hi 0 t) (hi t (t+a)), add_sub_cancel_left]
    rfl
  simp_rw [funext eq]
  exact continuous_const.smul ((h.comp (continuous_id.add continuous_const)).sub h)

theorem avg_half {f : ℝ → E} (hf : LocallyIntegrable f volume) {a : ℝ} (_ha : 0 < a)
    (t : ℝ) :
    avg f (a+a) t - avg f a t =
      (2 : ℝ)⁻¹ • avg (fun x => f (x+a) - f x) a t := by
  have hi : ∀ x y, IntervalIntegrable f volume x y := fun _ _ =>
    (intervalIntegrable_iff').mpr (hf.integrableOn_isCompact isCompact_uIcc)
  have hadd : IntervalIntegrable (fun x => f (x+a)) volume t (t+a) := by
    simpa using (hi (t+a) (t+a+a)).comp_add_right a
  unfold avg
  rw [← add_assoc, ← integral_add_adjacent_intervals (hi t (t+a)) (hi _ _),
    integral_sub hadd (hi _ _),
    integral_comp_add_right, smul_sub, smul_add, smul_sub, smul_smul, smul_smul, ← two_mul, mul_inv_rev]
  module

theorem avg_bound {f : ℝ → E} (hf : MemLp f p volume) {a : ℝ} (ha : 0 < a)
    (t : ℝ) :
    ‖avg f a t‖ₑ ≤ ENNReal.ofReal (a ^ (-(1 / p.toReal))) * eLpNorm f p volume := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (Fact.out : 1 ≤ p)
    (hf.aestronglyMeasurable.restrict (s := Ioc t (t+a)))
  simp only [ENNReal.toReal_one, div_one, Measure.restrict_apply_univ, Real.volume_Ioc,
    add_sub_cancel_left] at h
  have h' := h.trans (mul_le_mul' (eLpNorm_mono_measure _ Measure.restrict_le_self) le_rfl)
  unfold avg
  rw [integral_of_le (by linarith : t ≤ t+a), enorm_smul, Real.enorm_eq_ofReal (by positivity)]
  apply (mul_le_mul_right (enorm_integral_le_lintegral_enorm _) _).trans
  rw [← eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable.restrict]
  apply (mul_le_mul_right h' _).trans
  rw [mul_left_comm, ENNReal.ofReal_rpow_of_pos ha, ← ENNReal.ofReal_mul (by positivity),
    show 1 - 1 / p.toReal = 1 + -(1 / p.toReal) by ring, Real.rpow_add ha,
    Real.rpow_one, inv_mul_cancel_left₀ ha.ne', mul_comm]

open Specs.FourierAN06.Scales.HigherDifference

theorem avg_ae [CompleteSpace E] {f : ℝ → E} (hf : LocallyIntegrable f volume) :
    ∀ᵐ t : ℝ, Tendsto (fun k => avg f (dyadicRadius k) t) atTop (𝓝 (f t)) := by
  have hr (k : ℕ) : 0 < dyadicRadius k := by unfold dyadicRadius; positivity
  have hd : Tendsto (fun k => dyadicRadius k / 2) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k => half_pos (hr k)⟩
    simpa [dyadicRadius] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)).div_const 2
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume hf 1] with t ht
  have he := ht (fun k => t + dyadicRadius k / 2) _ hd (Eventually.of_forall fun k => by
    rw [Real.closedBall_eq_Icc, mem_Icc, one_mul]
    constructor <;> linarith [hr k])
  apply he.congr
  intro k
  rw [Real.closedBall_eq_Icc, add_sub_cancel_right, add_assoc, add_halves, setAverage_eq,
    Measure.real, Real.volume_Icc, add_sub_cancel_left, ENNReal.toReal_ofReal (hr k).le,
    integral_Icc_eq_integral_Ioc, avg, integral_of_le (by linarith [hr k] : t ≤ t+dyadicRadius k)]

end Averages

open Specs.FourierAN06.Scales.HigherDifference
open FourierAN06.Scales.HigherDifference (translate_ae enorm_translate enorm_difference_le)

theorem point_add (t a : ℝ) (x h : Domain n) :
    point (t+a) (x+h) = point t x + point a h := by
  ext i
  cases i using Fin.cases <;> simp [point]

theorem point_norm (t : ℝ) (x : Domain n) :
    ‖point t x‖ ^ 2 = ‖t‖ ^ 2 + ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp [point]

def shift (h : Domain n) : EuclideanLp n p →L[ℂ] EuclideanLp n p :=
  (translate h).mkContinuous 1 fun x => by
    rw [one_mul, ← toReal_enorm (translate h x), enorm_translate, toReal_enorm]

theorem shift_norm (h : Domain n) (f : EuclideanLp n p) :
    ‖shift h f‖ₑ = ‖f‖ₑ := enorm_translate h f

theorem profile_shift (hp : p ≠ ∞) {u : EuclideanLp (n+1) p}
    {f : ℝ → EuclideanLp n p} (hf : Profile u f) (hm : MemLp f p volume)
    (a : ℝ) (h : Domain n) :
    eLpNorm (fun t => shift h (f (t+a)) - f t) p volume =
      ‖difference 1 (point a h) u‖ₑ := by
  let v := translate (point a h) u - u
  rw [difference, pow_one, LinearMap.sub_apply, Module.End.one_apply, Lp.enorm_def]
  have hs := (hm.comp_measurePreserving (measurePreserving_add_right volume a))
  apply profile_norm hp (Lp.memLp v) _ ((shift h).continuous.comp_aestronglyMeasurable
    hs.aestronglyMeasurable |>.sub hm.aestronglyMeasurable)
  have hv : ⇑v =ᵐ[volume] fun y => u (y + point a h) - u y :=
    (Lp.coeFn_sub _ _).trans ((translate_ae _ _).sub Filter.EventuallyEq.rfl)
  filter_upwards [hf, (measurePreserving_add_right volume a).quasiMeasurePreserving.ae hf,
    Measure.ae_ae_of_ae_prod ((point_preserving n).quasiMeasurePreserving.ae hv)]
    with t ht ht' hv'
  have hx : ⇑(f (t+a)) =ᵐ[volume] fun x => u (point (t+a) x) := ht'
  apply (Lp.coeFn_sub (shift h (f (t+a))) (f t)).trans
  apply Filter.EventuallyEq.trans ((translate_ae h _).sub Filter.EventuallyEq.rfl)
  filter_upwards [ht, (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hx, hv']
    with x h1 h2 h3
  change f (t+a) (x+h) - f t x = v (point t x)
  rw [h1, h2, point_add, h3]

open private AN06.FunctionSpaces.dyadicWeight dyadicWeight_pos dyadicWeight_neg
  dyadicWeight_eq_pow summable_dyadicWeight dyadicWeight_add_index
  dyadicWeight_add_exponent shiftRight sequenceNorm_weighted_shifts_le
  from MathGenome.Internal.HarmonicAnalysis01.AN06.FunctionSpaces.BesovToDifference
private def W (r : ℝ) (k : ℕ) := ENNReal.ofReal (AN06.FunctionSpaces.dyadicWeight r k)
private def cost (u : EuclideanLp (n+1) p) (k : ℕ) :=
  W (1/p.toReal) k * modulus 1 u (dyadicRadius k)

private lemma radius_pos (k : ℕ) : 0 < dyadicRadius k := by unfold dyadicRadius; positivity

private lemma radius_pow (k : ℕ) (q : ℝ) :
    ENNReal.ofReal (dyadicRadius k ^ (-q)) = W q k := by
  rw [dyadicRadius, inv_pow, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity),
    inv_inv, W, AN06.FunctionSpaces.dyadicWeight, Real.rpow_mul (by norm_num), Real.rpow_natCast]

private lemma shift_mem {f : ℝ → EuclideanLp n p} (hf : MemLp f p volume) (h : Domain n) :
    MemLp (fun t => shift h (f t)) p volume :=
  hf.congr_enorm ((shift h).continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun t => (shift_norm h (f t)).symm)

private lemma shift_avg (hp : p ≠ ∞) {u : EuclideanLp (n+1) p}
    {f : ℝ → EuclideanLp n p} (hf : Profile u f) (hm : MemLp f p volume)
    (a : ℝ) (h : Domain n) (k : ℕ) (hle : ‖point a h‖ ≤ dyadicRadius k) (t : ℝ) :
    ‖avg (fun x => shift h (f (x+a)) - f x) (dyadicRadius k) t‖ₑ ≤ cost u k := by
  have hs := hm.comp_measurePreserving (measurePreserving_add_right volume a)
  have hg : MemLp (fun x => shift h (f (x+a)) - f x) p volume :=
    (shift_mem hs h).sub hm
  apply (avg_bound hg (radius_pos k) t).trans
  rw [radius_pow, profile_shift hp hf hm]
  unfold cost modulus
  apply mul_le_mul_right
  exact le_iSup₂_of_le (point a h) hle le_rfl

private lemma step (hp : p ≠ ∞) {u : EuclideanLp (n+1) p}
    {f : ℝ → EuclideanLp n p} (hf : Profile u f) (hm : MemLp f p volume)
    (t : ℝ) (k : ℕ) :
    edist (avg f (dyadicRadius k) t) (avg f (dyadicRadius (k+1)) t) ≤ cost u (k+1) := by
  have he : dyadicRadius k = dyadicRadius (k+1) + dyadicRadius (k+1) := by
    unfold dyadicRadius
    rw [pow_succ]
    ring
  have hz (g : EuclideanLp n p) : shift 0 g = g := by
    apply Lp.ext
    change ⇑(translate 0 g) =ᵐ[volume] ⇑g
    simpa using (translate_ae 0 g)
  have hle : ‖point (dyadicRadius (k+1)) (0 : Domain n)‖ ≤ dyadicRadius (k+1) := by
    have eq := point_norm (dyadicRadius (k+1)) (0 : Domain n)
    rw [norm_zero, Real.norm_of_nonneg (radius_pos _).le] at eq
    nlinarith [radius_pos (k+1)]
  have h := shift_avg hp hf hm _ _ _ hle t
  simp only [hz] at h
  rw [edist_eq_enorm_sub, he, avg_half (hm.locallyIntegrable Fact.out) (radius_pos _),
    enorm_smul]
  exact (mul_le_of_le_one_left' (by norm_num [← ofReal_norm])).trans h

private lemma tangential (hp : p ≠ ∞) {u : EuclideanLp (n+1) p}
    {f : ℝ → EuclideanLp n p} (hf : Profile u f) (hm : MemLp f p volume)
    (t : ℝ) (k : ℕ) (h : Domain n) (hle : ‖h‖ ≤ dyadicRadius k) :
    ‖shift h (avg f (dyadicRadius k) t) - avg f (dyadicRadius k) t‖ₑ ≤ cost u k := by
  have hl : ‖point 0 h‖ ≤ dyadicRadius k := by
    have eq := point_norm 0 h
    rw [norm_zero] at eq
    nlinarith [norm_nonneg h]
  have H := shift_avg hp hf hm _ _ _ hl t
  simp only [add_zero] at H
  have hi : IntervalIntegrable f volume t (t+dyadicRadius k) :=
    (intervalIntegrable_iff').mpr ((hm.locallyIntegrable Fact.out).integrableOn_isCompact isCompact_uIcc)
  unfold avg at *
  rw [intervalIntegral.integral_sub (show IntervalIntegrable (fun t => shift h (f t)) volume t (t+dyadicRadius k) from
      (intervalIntegrable_iff').mpr (((shift_mem hm h).locallyIntegrable Fact.out).integrableOn_isCompact isCompact_uIcc)) hi,
    (shift h).intervalIntegral_comp_comm hi, smul_sub] at H
  have he (x : EuclideanLp n p) : shift h ((dyadicRadius k)⁻¹ • x) =
      (dyadicRadius k)⁻¹ • shift h x := ((shift h).restrictScalars ℝ).map_smul _ x
  rw [he]
  exact H

private lemma Wsum {r : ℝ} (hr : 0 < r) : (∑' i, W (-r) i) < ∞ := by
  unfold W
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => (dyadicWeight_pos _ i).le)
    (summable_dyadicWeight (neg_lt_zero.mpr hr))]
  exact ENNReal.ofReal_lt_top

omit [Fact (1 ≤ p)] in
private lemma cost_eq (u : EuclideanLp (n+1) p) (s : ℝ) (k : ℕ) :
    cost u k = W (-(s - 1/p.toReal)) k * dyadicSample 1 s u k := by
  change _ = W _ k * (W s k * _)
  rw [cost, ← mul_assoc, W, W, W, ← ENNReal.ofReal_mul (dyadicWeight_pos _ _).le,
    ← dyadicWeight_add_exponent, show -(s - 1/p.toReal) + s = 1/p.toReal by ring]

private def tailCost (u : EuclideanLp (n+1) p) (k : ℕ) := ∑' j, cost u (k+j)

private lemma total_bound (u : EuclideanLp (n+1) p) (s : ℝ) :
    (∑' k, cost u k) ≤ (∑' k, W (-(s - 1/p.toReal)) k) * dyadicNorm 1 s p u := by
  rw [← ENNReal.tsum_mul_right]
  apply ENNReal.tsum_le_tsum
  intro k
  rw [cost_eq u s]
  have he := enorm_le_eLpNorm_count (dyadicSample 1 s u) k
    (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  rw [enorm_eq_self] at he
  exact mul_le_mul_right (he.trans le_add_self) _

omit [Fact (1 ≤ p)] in
private lemma weighted_tail (u : EuclideanLp (n+1) p) (s : ℝ) (k : ℕ) :
    W (s - 1/p.toReal) k * tailCost u k =
      ∑' j, W (-(s - 1/p.toReal)) j * dyadicSample 1 s u (k+j) := by
  unfold tailCost
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro j
  rw [cost_eq u s, ← mul_assoc]
  congr 1
  rw [W, W, W, ← ENNReal.ofReal_mul (dyadicWeight_pos _ _).le,
    dyadicWeight_add_index, ← mul_assoc, dyadicWeight_neg, mul_inv_cancel₀
      (dyadicWeight_pos _ _).ne', one_mul]

private lemma sequence_bound (u : EuclideanLp (n+1) p) (s : ℝ) :
    eLpNorm (fun k => W (s - 1/p.toReal) k * tailCost u k) p Measure.count ≤
      (∑' j, W (-(s - 1/p.toReal)) j) * (2 * dyadicNorm 1 s p u) := by
  let a := dyadicSample 1 s u
  let w := W (-(s - 1/p.toReal))
  apply le_trans _ ((sequenceNorm_weighted_shifts_le (Fact.out : 1 ≤ p) a w).trans
    (mul_le_mul_right (mul_le_mul_right le_add_self _) _))
  apply eLpNorm_mono_enorm StronglyMeasurable.of_discrete.aestronglyMeasurable
  intro k
  simp only [enorm_eq_self, weighted_tail]
  exact ENNReal.tsum_le_tsum fun i => mul_le_mul_right le_add_self _

private theorem limit_profile (hp : p ≠ ∞) {u : EuclideanLp (n+1) p}
    {f : ℝ → EuclideanLp n p} (hf : Profile u f) (hm : MemLp f p volume)
    (hc : ∑' k, cost u k ≠ ∞) :
    ∃ g : ℝ → EuclideanLp n p, Continuous g ∧ Profile u g ∧
      ∀ t k, edist (avg f (dyadicRadius k) t) (g t) ≤ tailCost u k := by
  let A (k : ℕ) := avg f (dyadicRadius k)
  let d (k : ℕ) := cost u (k+1)
  have hd : ∑' k, d k ≠ ∞ := ne_top_of_le_ne_top hc
    (ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective (cost u))
  have he (t : ℝ) : ∃ y, Tendsto (fun k => A k t) atTop (𝓝 y) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_edist_le_of_tsum_ne_top d
      (step hp hf hm t) hd)
  choose g hg using he
  have hb (t : ℝ) (k : ℕ) : edist (A k t) (g t) ≤ tailCost u k := by
    apply (edist_le_tsum_of_edist_le_of_tendsto d (step hp hf hm t) (hg t) k).trans
    simpa only [tailCost, d, Nat.add_assoc, Nat.succ_eq_add_one] using
      (ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective (fun j => cost u (k+j)))
  have hu : TendstoUniformly A g atTop := by
    apply EMetric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [(ENNReal.tendsto_sum_nat_add (cost u) hc).eventually (gt_mem_nhds hε)]
      with k hk t
    rw [edist_comm]
    apply (hb t k).trans_lt
    simpa only [tailCost, add_comm] using hk
  have hi := hm.locallyIntegrable Fact.out
  refine ⟨g, hu.continuous (Eventually.of_forall fun k => avg_cont hi (dyadicRadius k)).frequently, ?_, hb⟩
  filter_upwards [hf, avg_ae hi] with t ht hlim
  rw [tendsto_nhds_unique (hg t) hlim]
  exact ht

private theorem trace_modulus (hp : p ≠ ∞) {u : EuclideanLp (n+1) p}
    {f : ℝ → EuclideanLp n p} (hf : Profile u f) (hm : MemLp f p volume)
    {t : ℝ} {g : EuclideanLp n p} {k : ℕ}
    (hb : edist (avg f (dyadicRadius k) t) g ≤ tailCost u k) :
    modulus 1 g (dyadicRadius k) ≤ 3 * tailCost u k := by
  let x := avg f (dyadicRadius k) t
  apply iSup₂_le
  intro h hh
  have he : edist (shift h g) (shift h x) ≤ tailCost u k := by
    rw [edist_comm, edist_eq_enorm_sub, ← map_sub, shift_norm, ← edist_eq_enorm_sub]
    exact hb
  have ht : edist (shift h x) x ≤ tailCost u k := by
    rw [edist_eq_enorm_sub]
    apply (tangential hp hf hm t k h hh).trans
    simpa [tailCost] using (ENNReal.le_tsum (f := fun j => cost u (k+j)) 0)
  rw [difference, pow_one, LinearMap.sub_apply, Module.End.one_apply, ← edist_eq_enorm_sub]
  apply (edist_triangle (shift h g) (shift h x) g).trans
  apply (add_le_add he ((edist_triangle _ x _).trans (add_le_add ht hb))).trans
  exact le_of_eq (by ring)

private lemma dyadic_trace_bound (hp : p ≠ ∞) {u : EuclideanLp (n+1) p}
    {f : ℝ → EuclideanLp n p} (hf : Profile u f) (hm : MemLp f p volume)
    {t : ℝ} {g : EuclideanLp n p}
    (hb : ∀ k, edist (avg f (dyadicRadius k) t) g ≤ tailCost u k) (s : ℝ) :
    dyadicNorm 1 (s - 1/p.toReal) p g ≤
      (1 + (∑' j, W (-(s - 1/p.toReal)) j) + 3 * (∑' j, W (-(s - 1/p.toReal)) j) * 2) *
        dyadicNorm 1 s p u := by
  let r := s - 1/p.toReal
  let w := ∑' j, W (-r) j
  have h0 : ‖avg f (dyadicRadius 0) t‖ₑ ≤ ‖u‖ₑ := by
    have h := avg_bound hm (radius_pos 0) t
    rw [profile_norm hp (Lp.memLp u) hf hm.aestronglyMeasurable] at h
    simpa [dyadicRadius, Lp.enorm_def] using h
  have hg : ‖g‖ₑ ≤ (1 + w) * dyadicNorm 1 s p u := by
    have he := enorm_add_le (avg f (dyadicRadius 0) t) (g - avg f (dyadicRadius 0) t)
    rw [add_sub_cancel, ← edist_eq_enorm_sub, edist_comm] at he
    rw [add_mul, one_mul]
    exact he.trans (add_le_add (h0.trans le_self_add) ((hb 0).trans
      (by simpa [tailCost, w, r] using total_bound u s)))
  rw [add_mul, dyadicNorm]
  apply add_le_add hg
  let b (k : ℕ) := W r k * tailCost u k
  calc
    _ ≤ eLpNorm (fun k => 3 * b k) p Measure.count := by
      apply eLpNorm_mono_enorm StronglyMeasurable.of_discrete.aestronglyMeasurable
      intro k
      simp only [enorm_eq_self]
      change W r k * _ ≤ 3 * (W r k * _)
      rw [mul_left_comm (3 : ℝ≥0∞)]
      exact mul_le_mul_right (trace_modulus hp hf hm (hb k)) _
    _ = 3 * eLpNorm b p Measure.count :=
      eLpNorm_const_mul_ennreal StronglyMeasurable.of_discrete.aestronglyMeasurable
    _ ≤ _ := by
      simp only [mul_assoc]
      exact mul_le_mul_right (sequence_bound u s) _

open private diff_bounds from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.BesovGagliardo
open FourierAN06.Scales.HigherDifference (norm_comparison)

private theorem bulk_bound (hp : p < ∞) (hs : 0 < s) (hs' : s < 1) (n : ℕ) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ v : Bulk n s p, ∃ u : EuclideanLp (n+1) p,
      (⇑u) = (⇑(firstProjection v)) ∧ dyadicNorm 1 s p u ≤ C * ‖v‖ₑ := by
  obtain ⟨A, B, _, ha, _, _, h⟩ := diff_bounds (d := n+1) hp hs hs'
  obtain ⟨D, _, hd, hD⟩ := norm_comparison 1 s p (by decide) hs (by simpa using hs') Fact.out
  refine ⟨D*A, ENNReal.mul_lt_top hd ha, fun v => ?_⟩
  have hx : ∀ g : Lp ℂ p (domainMeasure (univ : Set (Domain (n+1)))),
      ∃ u : EuclideanLp (n+1) p, (⇑u) = (⇑g) ∧ ‖u‖ₑ = ‖g‖ₑ := by
    rw [show domainMeasure (univ : Set (Domain (n+1))) = volume from Measure.restrict_univ]
    exact fun g => ⟨g,rfl,rfl⟩
  obtain ⟨u, hu, he⟩ := hx (firstProjection v)
  have hfin : seminorm univ s p (firstProjection v) < ∞ :=
    (firstProjection_range_seminorm hp.ne _).mp ⟨v,rfl⟩
  have hn : ‖v‖ₑ = ‖u‖ₑ + seminorm univ s p u := by
    rw [← ofReal_norm, space_norm hp.ne, ENNReal.ofReal_add (norm_nonneg _)
      ENNReal.toReal_nonneg, ofReal_norm, ENNReal.ofReal_toReal hfin.ne, he, hu]
  refine ⟨u, hu, ?_⟩
  rw [hn, mul_assoc]
  exact (hD u).2.trans (mul_le_mul_right (h u).1 D)

/-- The same dyadic boundary estimate holds at every height. -/
theorem continuous_slices (hp : p < ∞) (hs : 1/p.toReal < s) (hs' : s < 1) (n : ℕ) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ v : Bulk n s p, ∃ g : ℝ → EuclideanLp n p, Slices v g ∧
      ∀ t, dyadicNorm 1 (s - 1/p.toReal) p (g t) ≤ C * ‖v‖ₑ := by
  obtain ⟨A, ha, hA⟩ := bulk_bound hp (lt_of_le_of_lt (by positivity) hs) hs' n
  let w := ∑' j, W (-(s - 1/p.toReal)) j
  have hw : w < ∞ := Wsum (sub_pos.mpr hs)
  refine ⟨(1 + w + 3 * w * 2)*A, by finiteness, fun v => ?_⟩
  obtain ⟨u, hu, hb⟩ := hA v
  obtain ⟨f, hf, hm⟩ := exists_profile hp.ne (Lp.memLp u)
  have hc : (∑' k, cost u k) < ∞ :=
    (total_bound u s).trans_lt (ENNReal.mul_lt_top hw (hb.trans_lt
      (ENNReal.mul_lt_top ha (enorm_lt_top))))
  obtain ⟨g, hg, he, ht⟩ := limit_profile hp.ne hf hm hc.ne
  rw [hu] at he
  refine ⟨g, ⟨hg, he⟩, fun t => ?_⟩
  rw [mul_assoc]
  exact (dyadic_trace_bound hp.ne hf hm (ht t) s).trans (mul_le_mul_right hb _)

private theorem slice_ae {a b : Domain (n+1) → ℂ}
    (h : a =ᵐ[domainMeasure univ] b) :
    ∀ᵐ t : ℝ, (fun x => a (point t x)) =ᵐ[volume] fun x => b (point t x) := by
  simp only [domainMeasure, Measure.restrict_univ] at h
  exact Measure.ae_ae_of_ae_prod ((point_preserving n).quasiMeasurePreserving.ae h)

private def evalLinear (F : Bulk n s p → ℝ → EuclideanLp n p) (hf : ∀ v, Slices v (F v))
    (t : ℝ) : Bulk n s p →ₗ[ℂ] EuclideanLp n p where
  toFun v := F v t
  map_add' v w := by
    suffices he : F (v+w) = F v + F w from congrFun he t
    apply Measure.eq_of_ae_eq (μ := volume) _ (hf _).1 ((hf v).1.add (hf w).1)
    filter_upwards [(hf (v+w)).2, (hf v).2, (hf w).2,
      slice_ae (Lp.coeFn_add (firstProjection v) (firstProjection w))] with r hr hv hw he
    apply Lp.ext
    exact hr.trans (he.trans ((hv.add hw).symm.trans (Lp.coeFn_add _ _).symm))
  map_smul' c v := by
    suffices he : F (c • v) = c • F v from congrFun he t
    apply Measure.eq_of_ae_eq (μ := volume) _ (hf _).1 (continuous_const.smul (hf v).1)
    filter_upwards [(hf (c • v)).2, (hf v).2,
      slice_ae (Lp.coeFn_smul c (firstProjection v))] with r hr hv he
    apply Lp.ext
    apply hr.trans
    apply he.trans
    apply Filter.EventuallyEq.trans _ (Lp.coeFn_smul c (F v r)).symm
    filter_upwards [hv] with x hx
    exact congrArg (c • ·) hx.symm

theorem whole : wholeType := by
  intro n hn s p _ _hp hp hs hs' r
  let a := s - 1 / p.toReal
  have ha : 0 < a := sub_pos.mpr hs
  have ha' : a < 1 := (sub_le_self s (by positivity : 0 ≤ 1/p.toReal)).trans_lt hs'
  obtain ⟨C, hc, hC⟩ := continuous_slices hp hs hs' n
  choose F hf hb using hC
  have hl (t : ℝ) (v : Bulk n s p) : ‖evalLinear F hf t v‖ ≤ C.toReal * ‖v‖ := by
    have he : ‖F v t‖ₑ ≤ C * ‖v‖ₑ := le_self_add.trans (hb v t)
    have hu := ENNReal.toReal_mono (ENNReal.mul_ne_top hc.ne enorm_ne_top) he
    rw [ENNReal.toReal_mul, toReal_enorm, toReal_enorm] at hu
    exact hu
  let T (t : ℝ) := (evalLinear F hf t).mkContinuous C.toReal (hl t)
  obtain ⟨⟨A, _, _, hA, _, _, h⟩, _⟩ :=
    Differences.firstDifferences hn r a p p ha ha'
  obtain ⟨D, _, hD, hd⟩ := norm_comparison 1 a p (by decide) ha (by simpa using ha') Fact.out
  refine ⟨T, hf, A * (D*C), by finiteness, fun v => ?_⟩
  unfold Bound
  rw [mul_assoc A, mul_assoc D]
  exact (h (F v 0)).1.trans (mul_le_mul_right
    ((hd _).1.trans (mul_le_mul_right (hb v 0) D)) A)

theorem half : halfType := half_of_whole whole

end JointAnalysis.AN11.SliceTrace
