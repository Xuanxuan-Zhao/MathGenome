import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D01_LP
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D01_RADIAL
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.MassRatioData
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal
namespace A056.Varifold
open private ballOpen momentBound momentInt from MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D01_RADIAL

variable {N m : ℕ} {U : Set (E N)} (V : Varifold U m) (a : E N) {R : ℝ}

private def B (a : E N) (t : ℝ) : Set U := {x | ‖x.val-a‖ < t}
private lemma mb (t : ℝ) : MeasurableSet (B (U := U) a t) :=
  measurableSet_lt (by fun_prop) measurable_const
private lemma bm (t : ℝ) : V.weight (B a t) = V.ballMass a t := by
  rw [ballMass, ambientWeight, Measure.map_apply measurable_subtype_coe Metric.isOpen_ball.measurableSet]
  simp only [Metric.ball, dist_eq_norm]
  rfl
private lemma subB {t : ℝ} (ht : t < R) : B (U := U) a t ⊆ B a R :=
  fun _ hx => lt_trans hx ht
private lemma finB (h : V.admissibleRadius a R) {t : ℝ} (ht : t < R) :
    V.ballMass a t ≠ ∞ :=
  ne_top_of_le_ne_top (V.ballMass_finite a h) (measure_mono (Metric.ball_subset_ball ht.le))

private lemma varEq {lam : LocalVectorMeasure U (E N)} {H : U → E N}
    (hl : CurvatureSpec.localRepresentation V a R lam H)
    (W : RCOpen U) (hw : B a R ⊆ W.val) {t : ℝ} (ht : t < R)
    (hi : Integrable H (V.weight.restrict (B a t))) :
    (lam.val W).variation (B a t) = eLpNorm H 1 (V.weight.restrict (B a t)) := by
  have he : (lam.val W).restrict (B a t) = (V.weight.restrict (B a t)).withDensityᵥ H := by
    ext1 s hs
    rw [VectorMeasure.restrict_apply _ (mb a t) hs, withDensityᵥ_apply hi hs,
      Measure.restrict_restrict hs]
    exact hl W _ (hs.inter (mb a t)) (inter_subset_right.trans (subB a ht))
      (inter_subset_right.trans ((subB a ht).trans hw))
  have he' := congrArg (fun v : VectorMeasure U (E N) => v.variation univ) he
  simpa only [VectorMeasure.variation_restrict (mb a t), Measure.restrict_apply_univ,
    Measure.variation_withDensityᵥ hi, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, eLpNorm_one_eq_lintegral_enorm hi.1] using he'

private lemma thetaLimit (h : V.admissibleRadius a R) {c : ℝ}
    (hc : Tendsto (fun t => (V.massRatio a t).toReal) (𝓝[>] (0:ℝ)) (𝓝 c)) :
    V.HasTheta a (V.theta a) ∧ V.theta a < ∞ := by
  have ho : ω m ≠ 0 := (Metric.measure_ball_pos volume (0 : E m) one_pos).ne'
  have ht : V.HasTheta a (ENNReal.ofReal c / ω m) := by
    apply (ENNReal.Tendsto.div (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hc)
      (.inr ho) tendsto_const_nhds (.inr ENNReal.ofReal_ne_top)).congr'
    filter_upwards [Ioo_mem_nhdsGT h.2.2.1] with t ht
    rw [V.densityRatio_massRatio a t ht.1, Function.comp_apply, ENNReal.ofReal_toReal]
    exact (ENNReal.div_lt_top (finB V a h ht.2)
      (pow_ne_zero _ (ENNReal.ofReal_pos.mpr ht.1).ne')).ne
  have he : V.theta a = ENNReal.ofReal c / ω m := Tendsto.limUnder_eq ht
  rw [he]
  exact ⟨ht, ENNReal.div_lt_top ENNReal.ofReal_ne_top ho⟩

private lemma monoLimit {g : ℝ → ℝ} (hr : 0 < R) (hg : MonotoneOn g (Ioo 0 R))
    (hn : ∀ t ∈ Ioo 0 R, 0 ≤ g t) :
    ∃ c, Tendsto g (𝓝[>] (0:ℝ)) (𝓝 c) :=
  ⟨_, hg.tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.mpr hr)
    ⟨0, by rintro _ ⟨t,ht,rfl⟩; exact hn t ht⟩⟩

theorem curvature_bounded : CurvatureSpec.bounded := by
  intro N m U V a R h lam hl H hH A hm hA
  obtain ⟨W,hw⟩ := ballOpen V a h
  have hg : MonotoneOn (fun t => exp (A*t) * (V.massRatio a t).toReal) (Ioo 0 R) := by
    apply radial_exponential V a R h lam hl A
    intro t ht
    have hle := Measure.restrict_mono (subB (U := U) a ht.2) (le_refl V.weight)
    have : IsFiniteMeasure (V.weight.restrict (B a t)) :=
      ⟨by rw [Measure.restrict_apply_univ, bm]; exact (finB V a h ht.2).lt_top⟩
    have hb : ∀ᵐ x ∂V.weight.restrict (B a t), ‖H x‖ ≤ A := ae_mono hle hA
    have hi := Integrable.of_bound (hm.mono_measure hle) A hb
    change (lam.variation (B a t)).toReal ≤ _
    have hs := (subB a ht.2).trans hw
    rw [← inter_eq_left.mpr hs, ← Measure.restrict_apply (mb a t),
      LocalVectorMeasure.variation_restrict, varEq V a hH W hw ht.2 hi,
      eLpNorm_one_eq_lintegral_enorm hi.1]
    have hh := integral_mono_ae hi.norm (integrable_const A) hb
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => norm_nonneg _) hi.norm.1,
      integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ, bm, mul_comm] at hh
    simpa only [ofReal_norm] using hh
  refine ⟨hg, ?_⟩
  obtain ⟨c,hc⟩ := monoLimit h.2.2.1 hg (fun t _ => by positivity)
  have he : Tendsto (fun t => exp (A*t)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa using ((continuous_const.mul continuous_id' : Continuous (fun t : ℝ => A*t)).rexp.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  apply thetaLimit V a h (c := c / 1)
  exact (hc.div he one_ne_zero).congr' (Eventually.of_forall fun t => mul_div_cancel_left₀ _ (exp_pos _).ne')

private lemma holderBall (h : V.admissibleRadius a R) {lam : LocalVectorMeasure U (E N)}
    {H : U → E N} (hl : CurvatureSpec.localRepresentation V a R lam H)
    (W : RCOpen U) (hw : B a R ⊆ W.val) {p : ℝ} (hp : 1 < p)
    (hm : MemLp H (ENNReal.ofReal p) (V.weight.restrict (B a R)))
    {t : ℝ} (ht : t < R) :
    ((lam.val W).variation (B a t)).toReal ≤
      (eLpNorm H (ENNReal.ofReal p) (V.weight.restrict (B a R))).toReal *
      (V.ballMass a t).toReal ^ (1-1/p) := by
  have hp0 : 0 < p := by linarith
  have hq : 0 ≤ 1-1/p := sub_nonneg.mpr ((div_le_iff₀ hp0).mpr (by linarith))
  have hle := Measure.restrict_mono (subB (U := U) a ht) (le_refl V.weight)
  have : IsFiniteMeasure (V.weight.restrict (B a t)) :=
    ⟨by rw [Measure.restrict_apply_univ, bm]; exact (finB V a h ht).lt_top⟩
  have hp' : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp.le
  have hi := (hm.mono_measure hle).integrable hp'
  have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp' hi.1
  rw [Measure.restrict_apply_univ, bm, ENNReal.toReal_one, div_one, ENNReal.toReal_ofReal hp0.le] at hh
  rw [varEq V a hl W hw ht hi, ENNReal.toReal_rpow, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hm.eLpNorm_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hq (finB V a h ht)))
    (hh.trans (mul_le_mul_of_nonneg_right (eLpNorm_mono_measure H hle) zero_le))

private lemma lastCrossing {s r : ℝ} (hsr : s ≤ r) {f y : ℝ → ℝ}
    (hf : ∀ x ∈ Icc s r, ContinuousWithinAt f (Iio x) x)
    (hy : ContinuousOn y (Icc s r)) (hs : y s ≤ f s) (hr : f r < y r) :
    ∃ x ∈ Ico s r, y x ≤ f x ∧ ∀ t ∈ Ioc x r, f t < y t := by
  let S := {t ∈ Icc s r | y t ≤ f t}
  have hn : S.Nonempty := ⟨s,⟨le_rfl,hsr⟩,hs⟩
  have hu := isLUB_csSup hn (show BddAbove S from ⟨r,fun _ ht => ht.1.2⟩)
  have hx : sSup S ∈ Icc s r := ⟨hu.1 hn.choose_spec |>.trans' hn.choose_spec.1.1,
    hu.2 (fun _ ht => ht.1.2)⟩
  have he : y (sSup S) ≤ f (sSup S) := by
    by_contra! h
    have ht := (continuousWithinAt_Iio_iff_Iic.mp (hf _ hx)).mono
      (show S ⊆ Iic (sSup S) from fun _ ht => hu.1 ht)
    have ht' := (hy _ hx).mono (show S ⊆ Icc s r from fun _ ht => ht.1)
    have := hu.nhdsWithin_neBot hn
    obtain ⟨t,hts,hlt⟩ := (eventually_mem_nhdsWithin.and
      (ht.tendsto.eventually_lt ht'.tendsto h)).exists
    exact hlt.not_ge hts.2
  refine ⟨_, ⟨hx.1, hx.2.lt_of_ne (by intro e; rw [e] at he; exact hr.not_ge he)⟩, he, ?_⟩
  intro t ht
  exact lt_of_not_ge fun he => ht.1.not_ge (hu.1 ⟨⟨hx.1.trans ht.1.le,ht.2⟩,he⟩)

private lemma scaleBound {p L t F u : ℝ} (hp : 1 < p) (ht : 0 < t)
    (hL : 0 ≤ L) (hF : 0 ≤ F) (hu : 0 ≤ u)
    (hle : F / t^m ≤ u^p) :
    t * (L * F^(1-1/p)) / t^(m+1) ≤ L * t^((1-(m:ℝ)/p)-1) * u^(p-1) := by
  have hp0 : 0 < p := by linarith
  have hq : 0 ≤ 1-1/p := sub_nonneg.mpr ((div_le_iff₀ hp0).mpr (by linarith))
  have hh := Real.rpow_le_rpow hF ((div_le_iff₀ (pow_pos ht m)).mp hle) hq
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hu,
    ← Real.rpow_natCast_mul ht.le, show p*(1-1/p) = p-1 by field_simp,
    show (m:ℝ)*(1-1/p) = ((1-(m:ℝ)/p)-1) + m by ring,
    Real.rpow_add ht, Real.rpow_natCast] at hh
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hh hL) ht.le) (by positivity)).trans ?_
  rw [pow_succ]
  apply le_of_eq
  field_simp

private lemma compareBarrier (h : V.admissibleRadius a R)
    {lam : LocalVectorMeasure U (E N)} (hl : V.HasNegativeFirstVariation lam)
    (W : RCOpen U) (hw : B a R ⊆ W.val)
    {s r : ℝ} (hs : 0 < s) (hsr : s < r) (hr : r < R)
    {y D : ℝ → ℝ} (hd : ∀ t ∈ Icc s r, HasDerivAt y (D t) t)
    (hc : ContinuousOn D (Icc s r))
    (hb : ∀ t ∈ Ioc s r, (V.massRatio a t).toReal < y t →
      D t ≤ radialMoment lam W a t / t^(m+1))
    (hy : (V.massRatio a r).toReal < y r) :
    (V.massRatio a s).toReal < y s := by
  by_contra! hn
  obtain ⟨x,hx,he,hlt⟩ := lastCrossing hsr.le
    (fun t ht => (radial_regularity V a R h).2 t ⟨hs.trans_le ht.1,ht.2.trans_lt hr⟩)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt) hn hy
  have hx0 := hs.trans_le hx.1
  have hsub : Icc x r ⊆ Icc s r := Icc_subset_Icc_left hx.1
  have hi : IntegrableOn D (Icc x r) := (hc.mono hsub).integrableOn_Icc
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := y) (f' := D) (a := x) (b := r)
    (by rw [uIcc_of_le hx.2.le]; exact fun t ht => hd t (hsub ht))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hx.2.le).mpr hi)
  rw [intervalIntegral.integral_of_le hx.2.le] at heq
  have hi' : IntegrableOn (fun t => radialMoment lam W a t / t^(m+1)) (Icc x r) := by
    simp only [div_eq_mul_inv]
    exact (momentInt a lam W hx0 hx.2).mul_continuousOn
      ((continuousOn_id.pow _).inv₀ fun t ht => (pow_pos (hx0.trans_le ht.1) _).ne') isCompact_Icc
  have hh := setIntegral_mono_on (hi.mono_set Ioc_subset_Icc_self)
    (hi'.mono_set Ioc_subset_Icc_self) measurableSet_Ioc
    (fun t ht => hb t ⟨hx.1.trans_lt ht.1,ht.2⟩ (hlt t ht))
  rw [heq, integral_Ioc_eq_integral_Ioo, ← integral_Ico_eq_integral_Ioo] at hh
  have H := radial_identity V a R h lam hl W hw x r hx0 hx.2 hr
  have hpos : 0 ≤ ∫ z in {z : GrassmannBundle U m | ‖z.1.val - a‖ ∈ Ico x r},
      ‖perpProj z.2 (z.1.val - a)‖ ^ 2 / ‖z.1.val - a‖ ^ (m+2) ∂V.val :=
    integral_nonneg fun _ => by positivity
  linarith

private lemma finiteMono (h : V.admissibleRadius a R)
    {lam : LocalVectorMeasure U (E N)} (hl : V.HasNegativeFirstVariation lam)
    {H : U → E N} (hH : CurvatureSpec.localRepresentation V a R lam H)
    {p : ℝ} (hp : (m:ℝ) < p)
    (hm : MemLp H (ENNReal.ofReal p) (V.weight.restrict (B a R))) :
    let L := (eLpNorm H (ENNReal.ofReal p) (V.weight.restrict (B a R))).toReal
    let α := 1 - (m:ℝ)/p
    MonotoneOn (fun t : ℝ => (V.massRatio a t).toReal ^ (1/p) + L/(p*α)*t^α)
      (Ioo 0 R) := by
  intro L α s hs r hr hsr
  rcases hsr.eq_or_lt with he|hsr
  · exact he ▸ le_rfl
  have hp1 : 1 < p := lt_of_le_of_lt (by exact_mod_cast h.1) hp
  have hp0 : 0 < p := by linarith
  have ha : 0 < α := sub_pos.mpr ((div_lt_one hp0).mpr hp)
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  let C := L/(p*α)
  have hC : 0 ≤ C := by unfold C; positivity
  let K := (V.massRatio a s).toReal ^ (1/p) + C*s^α
  let u := fun t : ℝ => K - C*t^α
  let y := fun t : ℝ => u t ^ p
  let D := fun t : ℝ => -(L * t^(α-1) * u t^(p-1))
  by_contra! hn
  have hur : (V.massRatio a r).toReal^(1/p) < u r := lt_sub_iff_add_lt.mpr hn
  have hu (t : ℝ) (ht : t ∈ Icc s r) : 0 < u t := by
    refine (lt_of_le_of_lt (by positivity) hur).trans_le ?_
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hs.1.trans_le ht.1).le ht.2 ha.le) hC) K
  have hy : (V.massRatio a r).toReal < y r := by
    have he := Real.rpow_lt_rpow (by positivity) hur hp0
    rwa [one_div, Real.rpow_inv_rpow ENNReal.toReal_nonneg hp0.ne'] at he
  have hd (t : ℝ) (ht : t ∈ Icc s r) : HasDerivAt y (D t) t := by
    have ht0 := hs.1.trans_le ht.1
    have hd' := (((hasDerivAt_id' t).rpow_const (p := α)
      (.inl ht0.ne')).const_mul C).const_sub K
    convert hd'.rpow_const (p := p) (.inr hp1.le) using 1
    change -(L * t^(α-1) * u t^(p-1)) = -(C*(1*α*t^(α-1)))*p*u t^(p-1)
    unfold C
    field_simp
  have hc : ContinuousOn D (Icc s r) := by
    have hcu : ContinuousOn u (Icc s r) :=
      continuousOn_const.sub (continuousOn_const.mul
        (continuousOn_id.rpow_const (fun _ _ => .inr ha.le)))
    exact ((continuousOn_const.mul (continuousOn_id.rpow_const
      (fun t ht => .inl (hs.1.trans_le ht.1).ne'))).mul
        (hcu.rpow_const (fun t ht => .inl (hu t ht).ne'))).neg
  obtain ⟨W,hw⟩ := ballOpen V a h
  have hb (t : ℝ) (ht : t ∈ Ioc s r) (hf : (V.massRatio a t).toReal < y t) :
      D t ≤ radialMoment lam W a t / t^(m+1) := by
    have ht0 := hs.1.trans ht.1
    have htR := ht.2.trans_lt hr.2
    have hh := (momentBound a lam W ht0).trans (mul_le_mul_of_nonneg_left
      (holderBall V a h hH W hw hp1 hm htR) ht0.le)
    rw [Real.norm_eq_abs] at hh
    rw [massRatio, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofReal ht0.le] at hf
    have hh' := (div_le_div_of_nonneg_right ((neg_le_abs _).trans hh)
      (pow_pos ht0 (m+1)).le).trans (scaleBound (m := m) hp1 ht0 hL
        ENNReal.toReal_nonneg (hu t ⟨ht.1.le,ht.2⟩).le hf.le)
    rw [neg_div] at hh'
    exact neg_le.mp hh'
  have hh := compareBarrier V a h hl W hw hs.1 hsr hr.2 hd hc hb hy
  simp only [y, u, K, add_sub_cancel_right, one_div,
    Real.rpow_inv_rpow ENNReal.toReal_nonneg hp0.ne', lt_self_iff_false] at hh

theorem curvature_finiteP : CurvatureSpec.finiteP := by
  intro N m U V a R h lam hl H hH p hp μ hm L α
  have hg := finiteMono V a h hl hH hp hm
  refine ⟨hg, ?_⟩
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg _) hp
  have ha : 0 < α := sub_pos.mpr ((div_lt_one hp0).mpr hp)
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  let C := L/(p*α)
  have hC : 0 ≤ C := by unfold C; positivity
  obtain ⟨c,hc⟩ := monoLimit (g := fun t => (V.massRatio a t).toReal ^ (1/p) + C*t^α)
    h.2.2.1 hg (fun t ht => by have := ht.1; positivity)
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have he := (hc.sub ((ht.rpow_const_nhds_zero ha).const_mul C)).rpow_const (.inr hp0.le)
  apply thetaLimit V a h (c := (c-C*0)^p)
  apply he.congr'
  filter_upwards with t
  simp only [id, add_sub_cancel_right, one_div, Real.rpow_inv_rpow ENNReal.toReal_nonneg hp0.ne']

end A056.Varifold
