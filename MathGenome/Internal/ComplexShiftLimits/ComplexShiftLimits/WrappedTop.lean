import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.WrappedDensity
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.WrappedTop
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace ComplexShiftLimits
noncomputable section

private abbrev period : ℝ := 2 * Real.pi
private theorem period_pos : 0 < period := by unfold period; positivity
private local instance : Fact (0 < period) := ⟨period_pos⟩

private theorem measurable_exp : Measurable Circle.exp := Circle.exp.continuous.measurable

open private measurable_angleDensity from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.WrappedDensity

private theorem measurable_wrappedDensity (k : ℕ) (b : ℝ) :
    Measurable (wrappedDensity k b) := by
  unfold wrappedDensity WrappedDensitySpec.wrappedDensity
  exact Measurable.tsum fun _ => (measurable_angleDensity k b).comp (by fun_prop)

/-- The angular density can be integrated over any complete angular period. -/
private theorem wrappedLaw_chart {k : ℕ} {b : ℝ} (hk : 0 < k) (hb : b ≠ 0) (t : ℝ) :
    wrappedLaw k b =
      ((volume.restrict (Ioc t (t + period))).withDensity
        (fun x => ENNReal.ofReal (wrappedDensity k b x))).map Circle.exp := by
  have h := wrappedLawDensity k b hk hb
  change wrappedLaw k b = _ at h
  rw [h, Measure.restrict_congr_set Ico_ae_eq_Ioc]
  ext s hs
  have hpre := measurable_exp hs
  simp only [Measure.map_apply measurable_exp hs, withDensity_apply _ hpre]
  rw [← lintegral_indicator hpre, ← lintegral_indicator hpre]
  let F := (Circle.exp ⁻¹' s).indicator (fun x => ENNReal.ofReal (wrappedDensity k b x))
  have hF : Function.Periodic F period := by
    intro x
    have hp := Circle.periodic_exp x
    have hm : x + period ∈ Circle.exp ⁻¹' s ↔ x ∈ Circle.exp ⁻¹' s := by
      simp only [mem_preimage, hp]
    by_cases hx : x ∈ Circle.exp ⁻¹' s
    · simp only [F, indicator_of_mem hx, indicator_of_mem (hm.mpr hx)]
      exact congrArg ENNReal.ofReal (wrappedDensityPeriodic k b x)
    · simp only [F, indicator_of_notMem hx, indicator_of_notMem (hm.not.mpr hx)]
  change (∫⁻ x in Ioc 0 period, F x) = ∫⁻ x in Ioc t (t + period), F x
  have hl (x : ℝ) : hF.lift (x : AddCircle period) = F x := rfl
  simpa only [zero_add, hl] using (AddCircle.lintegral_preimage period 0 hF.lift).trans
    (AddCircle.lintegral_preimage period t hF.lift).symm

private theorem angular_volume :
    (volume.restrict (Ioc (0 : ℝ) period)).map Circle.exp =
      ENNReal.ofReal period • WrappedTopSpec.haar := by
  let e : AddCircle period ≃ₜ Circle := AddCircle.homeomorphCircle'
  have he : Measurable e := e.continuous.measurable
  have hmk : Measurable ((↑) : ℝ → AddCircle period) := AddCircle.measurable_mk'
  have hm := (AddCircle.measurePreserving_mk period 0).map_eq
  rw [zero_add] at hm
  change (volume.restrict (Ioc (0 : ℝ) period)).map
      (e ∘ ((↑) : ℝ → AddCircle period)) = _
  rw [← Measure.map_map he hmk, hm]
  let ν := (volume : Measure (AddCircle period)).map e
  change ν = _
  let : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  let : ν.IsMulLeftInvariant := by
    constructor
    intro z
    obtain ⟨a, rfl⟩ := e.surjective z
    have ha : (fun w => e a * w) ∘ e = e ∘ (fun w => a + w) := by
      funext w
      induction a using QuotientAddGroup.induction_on
      induction w using QuotientAddGroup.induction_on
      exact (Circle.exp_add _ _).symm
    change ((volume : Measure (AddCircle period)).map e).map (fun w => e a * w) = _
    rw [Measure.map_map (measurable_const_mul _) he, ha,
      ← Measure.map_map he (measurable_const_add _), map_add_left_eq_self]
  have hv : ν univ = ENNReal.ofReal period := by
    simp [ν, Measure.map_apply he MeasurableSet.univ]
  simpa [hv, WrappedTopSpec.haar] using Measure.haarMeasure_unique ν ⊤

private theorem wrappedLaw_equivalent {k : ℕ} {b : ℝ} (hk : 0 < k) (hb : b ≠ 0) :
    wrappedLaw k b ≪ WrappedTopSpec.haar ∧ WrappedTopSpec.haar ≪ wrappedLaw k b := by
  let μ := volume.restrict (Ioc (0 : ℝ) period)
  let f := fun x => ENNReal.ofReal (wrappedDensity k b x)
  have hf : Measurable f := (measurable_wrappedDensity k b).ennreal_ofReal
  have hfpos : ∀ᵐ x ∂μ, f x ≠ 0 := Eventually.of_forall fun x =>
    (ENNReal.ofReal_pos.mpr (wrappedDensityPositive k b hk hb x)).ne'
  have hc := wrappedLaw_chart hk hb 0
  rw [zero_add] at hc
  change wrappedLaw k b = (μ.withDensity f).map Circle.exp at hc
  have h₁ := withDensity_absolutelyContinuous μ f
  have h₂ := withDensity_absolutelyContinuous' hf.aemeasurable hfpos
  have hper : ENNReal.ofReal period ≠ 0 := (ENNReal.ofReal_pos.mpr period_pos).ne'
  constructor
  · apply Measure.AbsolutelyContinuous.mk
    intro s hs h
    have h' : (μ.map Circle.exp) s = 0 := by
      rw [angular_volume, Measure.smul_apply, h, smul_zero]
    rw [hc, Measure.map_apply measurable_exp hs]
    rw [Measure.map_apply measurable_exp hs] at h'
    exact h₁ h'
  · apply Measure.AbsolutelyContinuous.mk
    intro s hs h
    rw [hc, Measure.map_apply measurable_exp hs] at h
    have h' : (μ.map Circle.exp) s = 0 := by
      rw [Measure.map_apply measurable_exp hs]
      exact h₂ h
    rwa [angular_volume, Measure.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right hper] at h'

private theorem arc_mass {k : ℕ} {b : ℝ} (hk : 0 < k) (hb : b ≠ 0)
    {a d : ℝ} (hd : d - a ≤ period) :
    wrappedLaw k b (Circle.exp '' Ioo a d) =
      ∫⁻ x in Ioo a d, ENNReal.ofReal (wrappedDensity k b x) := by
  have hs := (Circle.isCoveringMap_exp.isOpenMap (Ioo a d) isOpen_Ioo).measurableSet
  have hpre := measurable_exp hs
  rw [wrappedLaw_chart hk hb a, Measure.map_apply measurable_exp hs,
    withDensity_apply _ hpre, Measure.restrict_restrict hpre]
  suffices H : Circle.exp ⁻¹' (Circle.exp '' Ioo a d) ∩ Ioc a (a + period) = Ioo a d by rw [H]
  have hi : Ioo a d ⊆ Ioc a (a + period) := fun _ hx => ⟨hx.1, by linarith [hx.2]⟩
  have hj : InjOn Circle.exp (Ioc a (a + period)) :=
    Circle.exp_injOn_Ioc (by linarith)
  ext x
  constructor
  · rintro ⟨⟨y, hy, he⟩, hx⟩
    rwa [← hj (hi hy) hx he]
  · intro hx
    exact ⟨mem_image_of_mem _ hx, hi hx⟩


private theorem tendsto_arc_average {k : ℕ} {b x L : ℝ}
    (hk : 0 < k) (hb : b ≠ 0)
    {S : Set ℝ} {a d : ℝ → ℝ}
    (hL : Tendsto (wrappedDensity k b) (𝓝[S] x) (𝓝 L))
    (hlen : ∀ h > 0, d h - a h = h)
    (hnear : ∀ h > 0, ∀ y ∈ Ioo (a h) (d h), y ∈ S ∧ dist y x < h) :
    Tendsto (fun h => (wrappedLaw k b (Circle.exp '' Ioo (a h) (d h))).toReal / h)
      (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hev : ∀ᶠ y in 𝓝[S] x, dist (wrappedDensity k b y) L < ε / 2 :=
    Metric.tendsto_nhds.mp hL _ (by positivity)
  obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
  have hh : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), h < min δ period :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (lt_min hδ period_pos))
  filter_upwards [hh, self_mem_nhdsWithin] with h hh hhpos
  have hp : 0 < h := hhpos
  have hd := hlen h hp
  rw [arc_mass hk hb (hd.trans_le ((lt_min_iff.mp hh).2.le))]
  let A := ∫⁻ y in Ioo (a h) (d h), ENNReal.ofReal (wrappedDensity k b y)
  change dist (A.toReal / h) L < ε
  have hbds : ∀ y ∈ Ioo (a h) (d h),
      L - ε / 2 ≤ wrappedDensity k b y ∧ wrappedDensity k b y ≤ L + ε / 2 := by
    intro y hy
    obtain ⟨hyS, hyx⟩ := hnear h hp y hy
    have H := hδs (show y ∈ Metric.ball x δ from hyx.trans (lt_min_iff.mp hh).1) hyS
    rw [Real.dist_eq, abs_lt] at H
    constructor <;> linarith [H.1, H.2]
  have hconst (C : ℝ) :
      (∫⁻ _ in Ioo (a h) (d h), ENNReal.ofReal C) = ENNReal.ofReal C * ENNReal.ofReal h := by
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, hd]
  have hlo : ENNReal.ofReal (L - ε / 2) * ENNReal.ofReal h ≤ A := by
    rw [← hconst]
    exact setLIntegral_mono' measurableSet_Ioo fun y hy => ENNReal.ofReal_le_ofReal (hbds y hy).1
  have hhi : A ≤ ENNReal.ofReal (L + ε / 2) * ENNReal.ofReal h := by
    rw [← hconst]
    exact setLIntegral_mono' measurableSet_Ioo fun y hy => ENNReal.ofReal_le_ofReal (hbds y hy).2
  have hA : A ≠ ∞ := (hhi.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ENNReal.ofReal_lt_top)).ne
  have hnonneg : 0 ≤ L + ε / 2 := by
    have hm : (a h + d h) / 2 ∈ Ioo (a h) (d h) := by
      constructor <;> linarith
    exact (wrappedDensityPositive k b hk hb _).le.trans (hbds _ hm).2
  have hlow : L - ε / 2 ≤ A.toReal / h := by
    apply (le_div_iff₀ hp).mpr
    have H := ENNReal.toReal_mono hA hlo
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.le] at H
    have hclamp : L - ε / 2 ≤ (ENNReal.ofReal (L - ε / 2)).toReal := by
      rw [ENNReal.toReal_ofReal']
      exact le_max_left _ _
    exact (mul_le_mul_of_nonneg_right hclamp hp.le).trans H
  have hupp : A.toReal / h ≤ L + ε / 2 := by
    apply (div_le_iff₀ hp).mpr
    have H := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hhi
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal hnonneg] at H
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private theorem tends_left_arc_average {k : ℕ} {b x L : ℝ} (hk : 0 < k) (hb : b ≠ 0)
    (hL : Tendsto (wrappedDensity k b) (𝓝[<] x) (𝓝 L)) :
    Tendsto (fun h : ℝ => (wrappedLaw k b (Circle.exp '' Ioo (x - h) x)).toReal / h)
      (𝓝[>] 0) (𝓝 L) := by
  apply tendsto_arc_average hk hb hL (fun _ _ => by ring)
  rintro h _ y ⟨hy, hy'⟩
  refine ⟨hy', ?_⟩
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hy')]
  linarith

private theorem tends_right_arc_average {k : ℕ} {b x L : ℝ} (hk : 0 < k) (hb : b ≠ 0)
    (hL : Tendsto (wrappedDensity k b) (𝓝[>] x) (𝓝 L)) :
    Tendsto (fun h : ℝ => (wrappedLaw k b (Circle.exp '' Ioo x (x + h))).toReal / h)
      (𝓝[>] 0) (𝓝 L) := by
  apply tendsto_arc_average hk hb hL (fun _ _ => by ring)
  rintro h _ y ⟨hy, hy'⟩
  refine ⟨hy, ?_⟩
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy)]
  linarith

theorem wrappedTopArcJump : WrappedTopSpec.arcJumpStatement := by
  classical
  intro k b hk hb x
  have he : Circle.exp x = Circle.exp b ↔ ∃ n : ℤ, x + period * n = b := by
    rw [eq_comm, Circle.exp_eq_exp]
    simp only [mul_comm period, eq_comm]
  by_cases hx : Circle.exp x = Circle.exp b
  · obtain ⟨l, r, hl, hr, hd⟩ := wrappedDensityJump k b hk hb x (he.mp hx)
    exact ⟨l, r, tends_left_arc_average hk hb hl, tends_right_arc_average hk hb hr,
      by simp [hx, hd]⟩
  · have H : ContinuousAt (wrappedDensity k b) x :=
      wrappedDensityContinuous k b hk hb x fun n hn => hx (he.mpr ⟨n, hn⟩)
    exact ⟨_, _, tends_left_arc_average hk hb (H.tendsto.mono_left nhdsWithin_le_nhds),
      tends_right_arc_average hk hb (H.tendsto.mono_left nhdsWithin_le_nhds), by simp [hx]⟩


/-- Translating both endpoints in angular coordinates implements rotation. -/
private theorem rotated_arc (μ : Measure Circle) (a x y : ℝ) :
    (μ.map (fun w => Circle.exp a * w)) (Circle.exp '' Ioo (a + x) (a + y)) =
      μ (Circle.exp '' Ioo x y) := by
  rw [Measure.map_apply (measurable_const_mul _)
    (Circle.isCoveringMap_exp.isOpenMap _ isOpen_Ioo).measurableSet]
  congr 1
  ext z
  constructor
  · rintro ⟨w, hw, he⟩
    refine ⟨w - a, ⟨by linarith [hw.1], by linarith [hw.2]⟩, ?_⟩
    apply mul_left_cancel (a := Circle.exp a)
    rw [← Circle.exp_add, show a + (w - a) = w by ring]
    exact he
  · rintro ⟨w, hw, rfl⟩
    exact ⟨a + w, ⟨by linarith [hw.1], by linarith [hw.2]⟩, Circle.exp_add _ _⟩

private theorem wrappedTop_rotation {k : ℕ} {b c : ℝ} (hk : 0 < k)
    (hb : b ≠ 0) (hc : c ≠ 0) (z : Circle)
    (hrot : (wrappedLaw k b).map (fun w => z * w) = wrappedLaw k c) :
    b = c ∧ z = 1 := by
  classical
  obtain ⟨a, rfl⟩ := Circle.exp_surjective z
  obtain ⟨l, r, hl, hr, hj⟩ := wrappedTopArcJump k b hk hb b
  obtain ⟨l', r', hl', hr', hj'⟩ := wrappedTopArcJump k c hk hc (a + b)
  have eqL (h : ℝ) : wrappedLaw k c (Circle.exp '' Ioo (a + b - h) (a + b)) =
      wrappedLaw k b (Circle.exp '' Ioo (b - h) b) := by
    rw [← hrot, show a + b - h = a + (b - h) by ring, rotated_arc]
  have eqR (h : ℝ) : wrappedLaw k c (Circle.exp '' Ioo (a + b) (a + b + h)) =
      wrappedLaw k b (Circle.exp '' Ioo b (b + h)) := by
    rw [← hrot, show a + b + h = a + (b + h) by ring, rotated_arc]
  simp only [eqL] at hl'
  simp only [eqR] at hr'
  have hll : l = l' := tendsto_nhds_unique hl hl'
  have hrr : r = r' := tendsto_nhds_unique hr hr'
  rw [← hll, ← hrr] at hj'
  have hkb : (k : ℝ) * b ≠ 0 := mul_ne_zero (by exact_mod_cast hk.ne') hb
  rw [ite_eq_left (show Circle.exp b = Circle.exp b from rfl)] at hj
  have hjump : Circle.exp (a + b) = Circle.exp c := by
    by_contra hn
    simp only [ite_eq_right hn] at hj'
    exact (one_div_ne_zero hkb) (hj.symm.trans hj')
  rw [ite_eq_left hjump] at hj'
  have heq : (k : ℝ) * b = (k : ℝ) * c := by
    have E : 1 / ((k : ℝ) * b) = 1 / ((k : ℝ) * c) := hj.symm.trans hj'
    rwa [one_div, one_div, inv_inj] at E
  have hbc : b = c := mul_left_cancel₀ (by exact_mod_cast hk.ne') heq
  refine ⟨hbc, ?_⟩
  rw [← hbc, Circle.exp_add] at hjump
  exact mul_right_cancel (hjump.trans (one_mul _).symm)

private theorem haar_null_singletons : NullSingletonClass WrappedTopSpec.haar := by
  constructor
  intro z
  let D := Ioc (0 : ℝ) period
  have hD : InjOn Circle.exp D := Circle.exp_injOn_Ioc (by linarith)
  have hsub : (Circle.exp ⁻¹' {z} ∩ D).Subsingleton := by
    intro x hx y hy
    exact hD hx.2 hy.2 ((mem_singleton_iff.mp hx.1).trans (mem_singleton_iff.mp hy.1).symm)
  have hzero : (volume.restrict D).map Circle.exp {z} = 0 := by
    rw [Measure.map_apply measurable_exp (measurableSet_singleton _),
      Measure.restrict_apply (measurable_exp (measurableSet_singleton _))]
    exact hsub.countable.measure_zero _
  rw [angular_volume, Measure.smul_apply, smul_eq_mul, mul_eq_zero,
    or_iff_right (ENNReal.ofReal_pos.mpr period_pos).ne'] at hzero
  exact hzero

theorem wrappedTopIdentification : WrappedTopSpec.identificationStatement := by
  intro k b hk hb
  obtain ⟨hf, hg⟩ := wrappedLaw_equivalent hk hb
  let : NullSingletonClass WrappedTopSpec.haar := haar_null_singletons
  refine ⟨hf, hg, ⟨fun z => hf (measure_singleton z)⟩, ?_, ?_⟩
  · intro he
    have h := map_mul_left_eq_self WrappedTopSpec.haar (Circle.exp Real.pi)
    rw [← he] at h
    exact Circle.exp_pi_ne_one (wrappedTop_rotation hk hb hb _ h).2
  · intro c hc z h
    exact wrappedTop_rotation hk hb hc z h

theorem wrappedTopPower : WrappedTopSpec.powerStatement := by
  intro k b m _ _ _
  unfold WrappedDensitySpec.wrappedLaw
  have h : Measurable (fun u : ℝ => Circle.exp (b / u ^ k)) :=
    measurable_exp.comp (by fun_prop)
  rw [Measure.map_map (by fun_prop : Measurable (fun z : Circle => z ^ m)) h]
  congr 1
  funext u
  simp only [Function.comp_apply, ← Circle.exp_natCast_mul, mul_div_assoc]

end
end ComplexShiftLimits
