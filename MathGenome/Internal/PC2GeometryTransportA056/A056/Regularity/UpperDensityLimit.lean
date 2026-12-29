import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.UpperDensityLimit
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D01_LP
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.WeightPortmanteau
import Mathlib.Topology.Algebra.Module.Cardinality

noncomputable section
open MeasureTheory Filter Topology Metric Set
open scoped ENNReal
namespace A056.Varifold
open DensityLimitSpec

variable {N m : ℕ} {U : Set (E N)} {V : Varifold U m}
  {x y : E N} {R A : ℝ} {q : Option ℝ}

private lemma moveBound (h : bound V x R q A) (hy : dist y x < R/2) :
    bound V y (R/2) q A := by
  obtain ⟨ha, l, H, hl, hH, hb⟩ := h
  have hs : closedBall y (R/2) ⊆ closedBall x R := by
    intro z hz
    exact mem_closedBall.mpr (by linarith [dist_triangle z y x, mem_closedBall.mp hz])
  have hr := ha.2.2.1
  have hi := hs.trans ha.2.2.2
  have hsub : {z : U | ‖z.val-y‖ < R/2} ⊆ {z : U | ‖z.val-x‖ < R} := by
    intro z hz
    simp only [mem_ofPred_eq, ← dist_eq_norm] at hz ⊢
    linarith [dist_triangle z.val y x]
  refine ⟨⟨ha.1, hi (mem_closedBall_self (by linarith)), by linarith, hi⟩, l, H, hl,
    fun W s hm hsy hw => hH W s hm (hsy.trans hsub) hw, ?_⟩
  have he := Measure.restrict_mono hsub (le_refl V.weight)
  cases q with
  | none => exact ⟨hb.1.mono_measure he, ae_mono he hb.2⟩
  | some p =>
    obtain ⟨hp,hm,hL⟩ := hb
    exact ⟨hp, hm.mono_measure he,
      (ENNReal.toReal_mono hm.eLpNorm_ne_top (eLpNorm_mono_measure H he)).trans hL⟩

private def corr (m : ℕ) (A : ℝ) (q : Option ℝ) (t z : ℝ) : ℝ :=
  match q with
  | none => Real.exp (A*t) * z
  | some p => (z ^ (1/p) + A / (p*(1-(m:ℝ)/p)) * t^(1-(m:ℝ)/p)) ^ p

private lemma properties (h : bound V x R q A) :
    (V.HasTheta x (V.theta x) ∧ V.theta x < ∞) ∧
    Continuous (fun b : ℝ × ℝ => corr m A q b.1 b.2) ∧
    (∀ z, 0 ≤ z → corr m A q 0 z = z) ∧
    MonotoneOn (fun t => corr m A q t (V.massRatio x t).toReal) (Ioo 0 R) := by
  obtain ⟨ha,l,H,hl,hH,hb⟩ := h
  cases q with
  | none =>
    obtain ⟨hg,ht⟩ := curvature_bounded V x R ha l hl H hH A hb.1 hb.2
    exact ⟨ht, by simp only [corr]; fun_prop, by simp [corr], hg⟩
  | some p =>
    obtain ⟨hp,hm,hL⟩ := hb
    obtain ⟨hg,ht⟩ := curvature_finiteP V x R ha l hl H hH p hp hm
    have hp0 : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg _) hp
    have hα : 0 < 1-(m:ℝ)/p := sub_pos.mpr ((div_lt_one hp0).mpr hp)
    refine ⟨ht, ?_, ?_, ?_⟩
    · simp only [corr]
      exact Continuous.rpow_const
        ((continuous_snd.rpow_const (fun _ => Or.inr (by positivity))).add
          (continuous_const.mul (continuous_fst.rpow_const (fun _ => Or.inr hα.le))))
        (fun _ => Or.inr hp0.le)
    · intro z hz
      simp [corr, Real.zero_rpow hα.ne', Real.rpow_inv_rpow hz hp0.ne']
    intro s hs t ht' hst
    have hA : 0 ≤ A := ENNReal.toReal_nonneg.trans hL
    apply Real.rpow_le_rpow _ _ hp0.le
    · have := hs.1
      positivity
    have hdiff := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.1.le hst hα.le)
      (div_nonneg (sub_nonneg.mpr hL) (mul_pos hp0 hα).le)
    rw [sub_div, sub_mul, sub_mul] at hdiff
    linarith only [hg hs ht' hst, hdiff]

private def estimate (m : ℕ) (A : ℝ) (q : Option ℝ) (r : ℝ) (b : ℝ≥0∞) :=
  ENNReal.ofReal (corr m A q r (b / ENNReal.ofReal r ^ m).toReal) / ω m

private lemma correctedLimit (h : bound V x R q A) :
    Tendsto (fun t => estimate m A q t (V.ballMass x t)) (𝓝[>] 0) (𝓝 (V.theta x)) ∧
    ∀ t ∈ Ioo 0 R, V.theta x ≤ estimate m A q t (V.ballMass x t) := by
  obtain ⟨⟨ht,hf⟩,hc,hz,hg⟩ := properties h
  have ho : ω m ≠ 0 := (measure_ball_pos volume (0 : E m) one_pos).ne'
  have hw : ω m ≠ ∞ := measure_ball_lt_top.ne
  have hn := ENNReal.mul_ne_top hf.ne hw
  have hm : Tendsto (V.massRatio x) (𝓝[>] 0) (𝓝 (V.theta x * ω m)) := by
    apply (ENNReal.Tendsto.mul_const (show Tendsto (densityRatio m V.ambientWeight x)
      (𝓝[>] 0) (𝓝 (V.theta x)) from ht) (.inr hw)).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht'
    rw [V.densityRatio_massRatio x t ht', ENNReal.div_mul_cancel ho hw]
  have he : Tendsto (fun t => estimate m A q t (V.ballMass x t)) (𝓝[>] 0) (𝓝 (V.theta x)) := by
    have hu := hc.continuousAt.tendsto.comp
      ((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds) |>.prodMk_nhds
        ((ENNReal.tendsto_toReal hn).comp hm))
    have hd := ENNReal.Tendsto.div (ENNReal.tendsto_ofReal hu) (.inr ho)
      tendsto_const_nhds (.inr ENNReal.ofReal_ne_top)
    simp only [Function.comp_def, id_eq, hz _ ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hn, ENNReal.mul_div_cancel_right ho hw] at hd
    exact hd
  refine ⟨he, fun t ht' => le_of_tendsto he ?_⟩
  filter_upwards [Ioo_mem_nhdsGT ht'.1] with s hs
  exact ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal
    (hg ⟨hs.1, hs.2.trans ht'.2⟩ ht' hs.2.le)) _

private lemma transfer {D : Set (E N)} (T : Varifold D m) (hU : IsOpen U)
    (a : U) (r : ℝ) (hs : ball a.val r ⊆ U) :
    let w : Measure (GrassmannBundle U m) :=
      (T.val.map (Prod.map Subtype.val id)).comap (Prod.map Subtype.val id)
    w.map Prod.fst (ball a r) = T.ballMass a.val r := by
  intro w
  let j (S : Set (E N)) : GrassmannBundle S m → E N × G N m := Prod.map Subtype.val id
  have hj (S : Set (E N)) (ho : IsOpen S) : IsOpenEmbedding (j S) :=
    ho.isOpenEmbedding_subtypeVal.prodMap .id
  have he : j U '' (Prod.fst ⁻¹' ball a r) = Prod.fst ⁻¹' ball a.val r := by
    ext z
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact hb
    · intro hz
      exact ⟨(⟨z.1,hs hz⟩,z.2), hz, rfl⟩
  change (((T.val.map (j D)).comap (j U)).map Prod.fst) _ = _
  rw [Measure.map_apply measurable_fst measurableSet_ball,
    (hj U hU).measurableEmbedding.comap_apply, he,
    Measure.map_apply (hj D T.property.1).continuous.measurable (measurable_fst measurableSet_ball),
    ballMass, ambientWeight, weight, Measure.map_apply measurable_subtype_coe measurableSet_ball,
    Measure.map_apply measurable_fst (measurable_subtype_coe measurableSet_ball)]
  rfl

private lemma goodRadius (V : Varifold U m) (a : U) {s : ℝ} (hs : 0 < s) :
    ∃ r ∈ Ioo 0 s, V.weight (sphere a r) = 0 := by
  have : IsLocallyFiniteMeasure V.val := V.property.2.2.2.1
  have hc := Measure.countable_meas_level_set_pos (μ := V.val)
    (g := fun z => dist z.1 a) (by fun_prop)
  obtain ⟨r,hr,hi⟩ := (hc.dense_compl ℝ).exists_between hs
  refine ⟨r,hi,?_⟩
  rw [weight, Measure.map_apply measurable_fst isClosed_sphere.measurableSet]
  exact nonpos_iff_eq_zero.mp (not_lt.mp hr)

private lemma estimateLimit (h : bound V x R q A) {r : ℝ} (hr : r ∈ Ioo 0 R)
    {b : ℕ → ℝ≥0∞} (hb : Tendsto b atTop (𝓝 (V.ballMass x r))) :
    Tendsto (fun i => estimate m A q r (b i)) atTop
      (𝓝 (estimate m A q r (V.ballMass x r))) := by
  have ho : ω m ≠ 0 := (measure_ball_pos volume (0 : E m) one_pos).ne'
  have hn := pow_ne_zero m (ENNReal.ofReal_pos.mpr hr.1).ne'
  have hf : V.ballMass x r ≠ ∞ := ne_top_of_le_ne_top (V.ballMass_finite x h.1)
    (measure_mono (ball_subset_ball hr.2.le))
  have hd := ENNReal.Tendsto.div hb (.inr hn) tendsto_const_nhds (.inr hf)
  have ht := (ENNReal.tendsto_toReal (ENNReal.div_lt_top hf hn).ne).comp hd
  have hc := (properties h).2.1
  have hu := hc.continuousAt.tendsto.comp ((tendsto_const_nhds (x := r)).prodMk_nhds ht)
  exact ENNReal.Tendsto.div (ENNReal.tendsto_ofReal hu) (.inr ho)
    tendsto_const_nhds (.inr ENNReal.ofReal_ne_top)

theorem theta_limsup_le : DensityLimitSpec.varying := by
  classical
  intro N m U W v V hd hv x y hy R q A h hi
  let a : U := ⟨x,h.1.2.1⟩
  let z : ℕ → U := fun i => if hx : y i ∈ U then ⟨y i,hx⟩ else a
  have ez : ∀ᶠ i in atTop, (z i).val = y i := by
    filter_upwards [hy.eventually (V.property.1.mem_nhds h.1.2.1)] with i hz
    change y i ∈ U at hz
    simp only [z, dite_eq_left hz]
  have hz : Tendsto z atTop (𝓝 a) := tendsto_subtype_rng.mpr (hy.congr' (ez.mono fun _ e => e.symm))
  have hp := (WeightPortmanteau.varying W v V hd hv).2.2.2 a z
  by_contra! hlt
  have hr := h.1.2.2.1
  obtain ⟨s,hs,hsmall⟩ := (nhdsGT_basis (0:ℝ)).mem_iff.mp
    ((correctedLimit h).1.eventually (gt_mem_nhds hlt))
  obtain ⟨r,⟨hr0,hrs⟩,hn⟩ := goodRadius V a (lt_min hs (half_pos hr))
  obtain ⟨hrs',hr2⟩ := lt_min_iff.mp hrs
  have hrR : r < R := by linarith
  have hu := (closedBall_subset_closedBall hrR.le).trans h.1.2.2.2
  have hb := (hp r hz hr0 hu hn).1
  have he : V.weight (ball a r) = V.ballMass x r := by
    rw [ballMass, ambientWeight, Measure.map_apply measurable_subtype_coe measurableSet_ball]
    rfl
  rw [he] at hb
  have hy' := hy.eventually (ball_mem_nhds x (half_pos hr))
  have hm : Tendsto (fun i => (v i).ballMass (y i) r) atTop (𝓝 (V.ballMass x r)) := by
    apply hb.congr'
    filter_upwards [ez,hy'] with i ei yi
    have hs' : ball (z i).val r ⊆ U := by
      rw [ei]
      intro b hb'
      exact h.1.2.2.2 (mem_closedBall.mpr (by
        linarith [dist_triangle b (y i) x, mem_ball.mp hb', mem_ball.mp yi]))
    exact (transfer (v i) V.property.1 (z i) r hs').trans (by rw [ei])
  have hl := estimateLimit h ⟨hr0,hrR⟩ hm
  apply (not_le_of_gt (show estimate m A q r (V.ballMass x r) <
    limsup (fun i => (v i).theta (y i)) atTop from hsmall ⟨hr0,hrs'⟩))
  rw [← hl.limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [hi,hy'] with i hi' yi
  exact (correctedLimit (moveBound hi' (mem_ball.mp yi))).2 r ⟨hr0,hr2⟩

theorem upperSemicontinuousAt_theta : DensityLimitSpec.single := by
  intro N m U V x R q A h
  rw [upperSemicontinuousAt_iff]
  intro b hb
  by_contra hn
  obtain ⟨y,hy,hb'⟩ := exists_seq_forall_of_frequently
    (show ∃ᶠ y in 𝓝 x, ¬ V.theta y < b from
      fun he => hn (he.mono fun _ e => not_not.mp e))
  have hj : IsOpenEmbedding (Prod.map (Subtype.val : U → E N) (id : G N m → G N m)) :=
    V.property.1.isOpenEmbedding_subtypeVal.prodMap .id
  have hl := theta_limsup_le (fun _ => U) (fun _ => V) V
    (fun _ _ hs => Eventually.of_forall fun _ => hs)
    (by simp only [hj.measurableEmbedding.comap_map]; exact fun _ => tendsto_const_nhds)
    x y hy R q A h (Eventually.of_forall fun _ => h)
  have he : ∀ᶠ i in atTop, b ≤ V.theta (y i) :=
    Eventually.of_forall fun i => le_of_not_gt (hb' i)
  exact (not_le_of_gt hb) (by simpa using (limsup_le_limsup he).trans hl)

end A056.Varifold
