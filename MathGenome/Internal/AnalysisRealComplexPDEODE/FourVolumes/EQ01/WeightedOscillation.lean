import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.WeightedNorm
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.WeightedOscillation
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace FourVolumes.EQ01.Weighted
universe u
variable {q : Params} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {v : ℝ → E} {r L U : ℝ}

private lemma pp (q : Params) : 0 < q.p := zero_lt_one.trans q.hp
private lemma an (q : Params) : 0 ≤ a q := mul_nonneg (pp q).le (sub_nonneg.mpr q.hμ₁)
private lemma pne (q : Params) : 1 ≤ ENNReal.ofReal q.p :=
  ENNReal.one_le_ofReal.mpr q.hp.le

omit [NormedSpace ℝ E] [CompleteSpace E] in
lemma Mem.localIntegrable (hv : Mem q v) (hl : 0 < L) (hu : U ≤ q.b) :
    IntegrableOn v (Ioo L U) := by
  have hs := Ioo_subset_Ioo hl.le hu
  have hm := hv.1.mono_measure (Measure.restrict_mono_set volume hs)
  refine MemLp.integrable (pne q) ?_
  refine (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
    (zero_lt_one.trans_le (pne q)).ne' ENNReal.ofReal_ne_top hm).mpr ?_
  rw [ENNReal.toReal_ofReal (pp q).le]
  let A := ENNReal.ofReal L ^ a q
  have hA : A ≠ 0 := (ENNReal.rpow_pos_of_nonneg (ENNReal.ofReal_pos.mpr hl) (an q)).ne'
  have ht : A ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (an q) ENNReal.ofReal_ne_top
  rw [← ENNReal.inv_mul_cancel_left hA ht (b := ∫⁻ t in Ioo L U, ‖v t‖ₑ ^ q.p),
    ← lintegral_const_mul' _ _ ht]
  refine lt_of_le_of_lt (mul_le_mul_right (a := A⁻¹) ?_) (ENNReal.mul_lt_top
    (ENNReal.inv_ne_top.mpr hA).lt_top hv.2.1)
  refine le_trans ?_ (lintegral_mono_set hs)
  apply setLIntegral_mono' measurableSet_Ioo
  intro t ht'
  exact mul_le_mul_left (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ht'.1.le) (an q)) _

private lemma diffGlobal (hv : Integrable v) : ∀ᵐ x, LebesgueValue v x := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume
    hv.locallyIntegrable 1, IsUnifLocDoublingMeasure.ae_tendsto_average volume
    hv.locallyIntegrable 1] with x h g
  intro L U hl hx ht
  let w := fun n => (L n + U n)/2
  let d := fun n => (U n - L n)/2
  have hd : Tendsto d atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa [d] using ht.div_const 2,
      Eventually.of_forall fun n => div_pos (sub_pos.mpr (hl n)) (by norm_num)⟩
  have he (n) : Metric.closedBall (w n) (d n) = Icc (L n) (U n) := by
    rw [Real.closedBall_eq_Icc]; unfold w d; congr 1 <;> ring
  have hm : ∀ᶠ n in atTop, x ∈ Metric.closedBall (w n) (1*d n) :=
    Eventually.of_forall fun n => by rw [one_mul, he]; exact hx n
  simpa only [he, restrict_Ioo_eq_restrict_Icc] using And.intro (h w d hd hm) (g w d hd hm)

lemma aeLebesgueValue (q : Params) {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (v : ℝ → E) (hv : Mem q v) (_hk : theta q < q.k) :
    ∀ᵐ x ∂volume.restrict (Ioo 0 q.b), LebesgueValue v x := by
  let S := fun n : ℕ => Ioo (1/((n : ℝ)+1)) q.b
  have H (n : ℕ) := diffGlobal ((hv.localIntegrable (L := 1/((n : ℝ)+1))
    (by positivity) le_rfl).integrable_indicator measurableSet_Ioo)
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [ae_all_iff.mpr H] with x hx hx'
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx'.1
  have xs : x ∈ S n := ⟨hn, hx'.2⟩
  intro L U hl hmem ht
  have hh := hx n L U hl hmem ht
  change Tendsto (fun i => ⨍ y in Ioo (L i) (U i),
    ‖(S n).indicator v y - (S n).indicator v x‖) _ _ ∧
    Tendsto (fun i => ⨍ y in Ioo (L i) (U i), (S n).indicator v y) _ (𝓝 ((S n).indicator v x)) at hh
  rw [indicator_of_mem xs] at hh
  have he : ∀ᶠ i in atTop, ∀ᵐ y ∂volume.restrict (Ioo (L i) (U i)), (S n).indicator v y = v y := by
    filter_upwards [ht.eventually (gt_mem_nhds (sub_pos.mpr hn)),
      ht.eventually (gt_mem_nhds (sub_pos.mpr hx'.2))] with i h₁ h₂
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    apply indicator_of_mem
    obtain ⟨h₃,h₄⟩ := hmem i
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  refine ⟨hh.1.congr' ?_, hh.2.congr' ?_⟩
  · filter_upwards [he] with i hi
    apply average_congr
    filter_upwards [hi] with y hy using by rw [hy]
  · filter_upwards [he] with i hi using average_congr hi

omit [CompleteSpace E] in
private lemma jensen {μ : Measure ℝ} [IsFiniteMeasure μ] [NeZero μ]
    (hv : Integrable v μ) (q : Params) :
    ‖⨍ x, v x ∂μ‖ₑ ^ q.p ≤ (μ univ)⁻¹ * ∫⁻ x, ‖v x‖ₑ ^ q.p ∂μ := by
  let ν := (μ univ)⁻¹ • μ
  have hi : Integrable v ν := hv.to_average
  have h : ‖∫ x, v x ∂ν‖ₑ ≤ eLpNorm v (ENNReal.ofReal q.p) ν :=
    (enorm_integral_le_lintegral_enorm _).trans
      ((eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable).symm.le.trans
        (eLpNorm_le_eLpNorm_of_exponent_le (pne q)))
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (zero_lt_one.trans_le (pne q)).ne'
    ENNReal.ofReal_ne_top hi.aestronglyMeasurable, ENNReal.toReal_ofReal (pp q).le] at h
  have hh := ENNReal.rpow_le_rpow h (pp q).le
  rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ (pp q).ne', ENNReal.rpow_one] at hh
  unfold ν at hh
  rw [lintegral_smul_measure] at hh
  exact hh

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma triangleSplit {μ : Measure ℝ} [IsFiniteMeasure μ] (hv : AEStronglyMeasurable v μ)
    (q : Params) :
    (∫⁻ t, ∫⁻ s, ‖v t - v s‖ₑ ^ q.p ∂μ ∂μ) ≤
    2 * ∫⁻ t, ∫⁻ s, (Iio t).indicator (fun y => ‖v t - v y‖ₑ ^ q.p) s ∂μ ∂μ := by
  let F := fun t s : ℝ => (Iio t).indicator (fun y => ‖v t - v y‖ₑ ^ q.p) s
  have hm : AEMeasurable (Function.uncurry F) (μ.prod μ) :=
    ((hv.comp_fst.sub hv.comp_snd).enorm.pow_const q.p).indicator
      (measurableSet_lt measurable_snd measurable_fst)
  have hpoint (t s : ℝ) : ‖v t - v s‖ₑ ^ q.p ≤ F t s + F s t := by
    rcases lt_trichotomy s t with h|h|h
    · simp [F, h, h.not_gt]
    · subst s; simp [F, ENNReal.zero_rpow_of_pos (pp q)]
    · simp [F, h, h.not_gt, enorm_sub_rev (v t)]
  refine le_trans (lintegral_mono fun t => lintegral_mono (hpoint t)) ?_
  have hsec (t : ℝ) : AEMeasurable (F t) μ :=
    ((aestronglyMeasurable_const.sub hv).enorm.pow_const _).indicator measurableSet_Iio
  simp_rw [lintegral_add_left' (hsec _)]
  rw [lintegral_add_left' hm.lintegral_prod_right, ← lintegral_lintegral_swap hm, two_mul]

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma pairBound (hv : Mem q v) (hr : 0 < r) (hl : r ≤ L) (hu : U ≤ q.b) :
    (∫⁻ t in Ioo L U, ∫⁻ s in Ioo L U, ‖v t - v s‖ₑ ^ q.p) ≤
    2 * (ENNReal.ofReal (U-L) ^ (1+q.k*q.p) * ENNReal.ofReal r ^ (-a q) * semiPower q v) := by
  have hs := Ioo_subset_Ioo (hr.le.trans hl) hu
  have hq : 0 ≤ 1+q.k*q.p := add_nonneg zero_le_one (mul_nonneg q.hk.le (pp q).le)
  let A := ENNReal.ofReal (U-L) ^ (1+q.k*q.p)
  let B := ENNReal.ofReal r ^ a q
  have hb : B ≠ 0 := (ENNReal.rpow_pos_of_nonneg (ENNReal.ofReal_pos.mpr hr) (an q)).ne'
  have hbt : B ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (an q) ENNReal.ofReal_ne_top
  have hab : A * B⁻¹ ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hq ENNReal.ofReal_ne_top) (ENNReal.inv_ne_top.mpr hb)
  refine (triangleSplit (hv.1.mono_measure (Measure.restrict_mono_set volume hs)) q).trans ?_
  apply mul_le_mul_right
  unfold semiPower
  rw [ENNReal.rpow_neg, ← lintegral_const_mul' _ _ hab]
  refine le_trans ?_ (lintegral_mono_set hs)
  apply setLIntegral_mono' measurableSet_Ioo
  intro t ht
  rw [setLIntegral_indicator measurableSet_Iio, ← lintegral_const_mul' _ _ hab]
  have hsub : Iio t ∩ Ioo L U ⊆ Ioo 0 t := fun s h => ⟨(hs h.2).1,h.1⟩
  refine le_trans ?_ (lintegral_mono_set hsub)
  apply setLIntegral_mono' (measurableSet_Iio.inter measurableSet_Ioo)
  intro s h
  have hst : s < t := h.1
  let D := ENNReal.ofReal (t-s) ^ (1+q.k*q.p)
  have hd : D ≠ 0 := (ENNReal.rpow_pos_of_nonneg
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr hst)) hq).ne'
  have hdt : D ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hq ENNReal.ofReal_ne_top
  have hda : D ≤ A := ENNReal.rpow_le_rpow
    (ENNReal.ofReal_le_ofReal (sub_le_sub ht.2.le h.2.1.le)) hq
  have hbs : B ≤ ENNReal.ofReal s ^ a q :=
    ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hl.trans h.2.1.le)) (an q)
  calc
    _ = D * B⁻¹ * (B * (‖v t - v s‖ₑ ^ q.p / D)) := by
      rw [mul_assoc, ENNReal.inv_mul_cancel_left hb hbt, ENNReal.mul_div_cancel hd hdt]
    _ ≤ _ := mul_le_mul' (mul_le_mul_left hda _) (mul_le_mul_left hbs _)

private lemma nonzeroInterval (hl : L < U) : NeZero (volume.restrict (Ioo L U)) :=
  ⟨mt Measure.restrict_eq_zero.mp (by rw [Real.volume_Ioo]; exact
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr hl)).ne')⟩

lemma meanOscillation (q : Params) {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (v : ℝ → E) (hv : Mem q v) (_hk : theta q < q.k)
    (r L U : ℝ) (hr : 0 < r) (hl : r ≤ L) (hlu : L < U) (_h4 : U ≤ 4*r) (hu : U ≤ q.b) :
    (⨍⁻ t in Ioo L U, ‖v t - (⨍ s in Ioo L U, v s)‖ₑ ^ q.p ∂volume) ≤
      2 * ENNReal.ofReal (U-L) ^ (q.k*q.p-1) * ENNReal.ofReal r ^ (-a q) * semiPower q v := by
  let μ := volume.restrict (Ioo L U)
  let : NeZero μ := nonzeroInterval hlu
  have hi : Integrable v μ := hv.localIntegrable (hr.trans_le hl) hu
  have hj (t : ℝ) := jensen ((integrable_const (v t)).sub hi) q
  simp only [average_sub (integrable_const _) hi, average_const] at hj
  have hm : μ univ = ENNReal.ofReal (U-L) := by simp [μ, Real.volume_Ioo]
  have hn := (ENNReal.ofReal_pos.mpr (sub_pos.mpr hlu)).ne'
  rw [laverage_eq]
  refine le_trans (ENNReal.div_le_div_right (lintegral_mono (μ := μ) hj) _) ?_
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (NeZero.ne (μ univ))), hm]
  refine le_trans (ENNReal.div_le_div_right (mul_le_mul_right (pairBound hv hr hl hu) _) _) ?_
  rw [ENNReal.rpow_add _ _ hn ENNReal.ofReal_ne_top, ENNReal.rpow_one,
    ENNReal.rpow_sub _ _ hn ENNReal.ofReal_ne_top, ENNReal.rpow_one]
  simp only [div_eq_mul_inv]
  have hnt : ENNReal.ofReal (U-L) ≠ ∞ := ENNReal.ofReal_ne_top
  generalize ENNReal.ofReal (U-L) = a at *
  rw [show a⁻¹ * (2 * (a * a ^ (q.k*q.p) * ENNReal.ofReal r ^ (-FourVolumes.EQ01.Weighted.a q) * semiPower q v)) =
    a⁻¹ * (a * (2 * a ^ (q.k*q.p) * ENNReal.ofReal r ^ (-FourVolumes.EQ01.Weighted.a q) * semiPower q v)) by ring]
  rw [ENNReal.inv_mul_cancel_left hn hnt]
  exact le_of_eq (by ring)

private lemma exponentPos (hk : theta q < q.k) : 0 < q.k - 1/q.p :=
  sub_pos.mpr (lt_of_le_of_lt (div_le_div_of_nonneg_right
    (le_add_of_nonneg_right (an q)) (pp q).le) hk)

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma rootBound (hv : Mem q v) (hk : theta q < q.k) {z : E} {d : ℝ}
    (hd : 0 < d) (hr : 0 < r)
    (h : ‖z‖ₑ ^ q.p ≤ 4 * ENNReal.ofReal d ^ (q.k*q.p-1) *
      ENNReal.ofReal r ^ (-a q) * semiPower q v) :
    ‖z‖ ≤ (4 : ℝ) ^ (1/q.p) * d ^ (q.k - 1/q.p) * r ^ (-a q/q.p) * seminorm q v := by
  have hp := pp q
  have he : 0 ≤ q.k*q.p-1 :=
    sub_nonneg.mpr ((div_lt_iff₀ hp).mp (sub_pos.mp (exponentPos hk))).le
  have hi : 0 ≤ 1/q.p := by positivity
  have hn : ENNReal.ofReal r ^ (-a q) ≠ ∞ := by
    rw [ENNReal.rpow_neg]
    exact ENNReal.inv_ne_top.mpr (ENNReal.rpow_pos_of_nonneg
      (ENNReal.ofReal_pos.mpr hr) (an q)).ne'
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (by norm_num : (4 : ℝ≥0∞) ≠ ∞)
      (ENNReal.rpow_ne_top_of_nonneg he ENNReal.ofReal_ne_top)) hn) hv.2.2.ne) h
  simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hd.le,
    ENNReal.toReal_ofReal hr.le, toReal_enorm, ENNReal.toReal_ofNat] at hh
  have H := Real.rpow_le_rpow (by positivity) hh hi
  rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one,
    Real.mul_rpow (by positivity) ENNReal.toReal_nonneg,
    Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hd.le, ← Real.rpow_mul hr.le,
    show (q.k*q.p-1)*(1/q.p) = q.k-1/q.p by field_simp,
    ← mul_div_assoc, mul_one] at H
  unfold seminorm
  rw [← ENNReal.toReal_rpow]
  exact H

private lemma halfBound (hv : Mem q v) (hk : theta q < q.k)
    (hr : 0 < r) (hl : r ≤ L) (hlu : L < U) (h4 : U ≤ 4*r) (hu : U ≤ q.b)
    {l u : ℝ} (hl' : L ≤ l) (hu' : u ≤ U) (hd : u-l = (U-L)/2) :
    ‖(⨍ s in Ioo l u, v s) - (⨍ s in Ioo L U, v s)‖ ≤
      (4 : ℝ) ^ (1/q.p) * (U-L) ^ (q.k - 1/q.p) * r ^ (-a q/q.p) * seminorm q v := by
  have hpos := sub_pos.mpr hlu
  let μ := volume.restrict (Ioo l u)
  let : NeZero μ := nonzeroInterval (by linarith : l < u)
  have hi : Integrable v μ := hv.localIntegrable ((hr.trans_le hl).trans_le hl') (hu'.trans hu)
  let c := ⨍ s in Ioo L U, v s
  have hj := jensen (hi.sub (integrable_const c)) q
  rw [average_sub hi (integrable_const c), average_const] at hj
  apply rootBound hv hk hpos hr
  refine hj.trans ?_
  have hm : μ univ = ENNReal.ofReal (U-L)/2 := by
    simp [μ, Real.volume_Ioo, hd, ENNReal.ofReal_div_of_pos]
  rw [hm, ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  refine (mul_le_mul_right (lintegral_mono_set (μ := volume)
    (f := fun t => ‖v t - c‖ₑ ^ q.p) (Ioo_subset_Ioo hl' hu')) _).trans ?_
  have ho := meanOscillation q v hv hk r L U hr hl hlu h4 hu
  rw [laverage_eq, Measure.restrict_apply_univ, Real.volume_Ioo] at ho
  refine le_trans (le_of_eq ?_) ((mul_le_mul_right ho 2).trans (le_of_eq ?_))
  · unfold c; simp only [div_eq_mul_inv]; ring
  · ring

lemma deviation (q : Params) {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (v : ℝ → E) (hv : Mem q v) (hk : theta q < q.k)
    (r L U x : ℝ) (hr : 0 < r) (hl : r ≤ L) (hlu : L < U) (h4 : U ≤ 4*r) (hu : U ≤ q.b)
    (hx : x ∈ Icc L U) (hvx : LebesgueValue v x) :
    ‖v x - (⨍ s in Ioo L U, v s)‖ ≤
      (4 : ℝ) ^ (1/q.p) / (1 - (1/2 : ℝ) ^ (q.k - 1/q.p)) *
        (U-L) ^ (q.k - 1/q.p) * r ^ (-a q/q.p) * seminorm q v := by
  let d := fun n : ℕ => (1/2 : ℝ)^n
  let l := fun n => x - (x-L)*d n
  let u := fun n => x + (U-x)*d n
  have hlen (n) : u n - l n = (U-L)*d n := by unfold u l; ring
  have hpos (n) : 0 < d n := by unfold d; positivity
  have hle (n) : d n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hdec (n) : d (n+1) ≤ d n := by
    simp only [d, pow_succ]
    linarith [hpos n, show d n = (1/2 : ℝ)^n from rfl]
  have hL (n) : L ≤ l n := by
    unfold l; nlinarith [hx.1, hle n]
  have hU (n) : u n ≤ U := by
    unfold u; nlinarith [hx.2, hle n]
  have hlt (n) : l n < u n := sub_pos.mp ((hlen n).symm ▸
    mul_pos (sub_pos.mpr hlu) (hpos n) : 0 < u n - l n)
  have hmem (n) : x ∈ Icc (l n) (u n) :=
    ⟨sub_le_self _ (mul_nonneg (sub_nonneg.mpr hx.1) (hpos n).le),
      le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hx.2) (hpos n).le)⟩
  have ht : Tendsto (fun n => u n - l n) atTop (𝓝 0) := by
    simp_rw [hlen]
    simpa [d] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).const_mul (U-L)
  let e := q.k - 1/q.p
  let C := (4 : ℝ) ^ (1/q.p) * (U-L)^e * r ^ (-a q/q.p) * seminorm q v
  have hratio : (1/2 : ℝ)^e < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (exponentPos hk)
  have hstep (n : ℕ) : dist (⨍ s in Ioo (l n) (u n), v s)
      (⨍ s in Ioo (l (n+1)) (u (n+1)), v s) ≤ C * ((1/2 : ℝ)^e)^n := by
    rw [dist_comm, dist_eq_norm]
    have hl' : l n ≤ l (n+1) :=
      sub_le_sub_left (mul_le_mul_of_nonneg_left (hdec n) (sub_nonneg.mpr hx.1)) _
    have hu' : u (n+1) ≤ u n :=
      add_le_add_right (mul_le_mul_of_nonneg_left (hdec n) (sub_nonneg.mpr hx.2)) _
    have he : u (n+1) - l (n+1) = (u n - l n)/2 := by
      rw [hlen, hlen]; unfold d; rw [pow_succ]; ring
    refine (halfBound hv hk hr (hl.trans (hL n)) (hlt n) ((hU n).trans h4)
      ((hU n).trans hu) hl' hu' he).trans (le_of_eq ?_)
    rw [hlen, Real.mul_rpow (sub_pos.mpr hlu).le (hpos n).le,
      ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 1/2), mul_comm e,
      Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 1/2)]
    unfold C d e
    ring
  have h := dist_le_of_le_geometric_of_tendsto₀ _ C hratio hstep (hvx l u hlt hmem ht).2
  rw [dist_comm, dist_eq_norm, show l 0 = L by simp [l,d], show u 0 = U by simp [u,d]] at h
  refine h.trans (le_of_eq ?_)
  unfold C e
  ring

end FourVolumes.EQ01.Weighted
