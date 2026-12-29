import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.VariationDensity
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D01_RADIAL
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.MassRatioData
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.Topology.Order.Monotone

noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace A056.Varifold
variable {N m : ℕ} {U : Set (E N)} (V : Varifold U m)

private lemma weight_local : IsLocallyFiniteMeasure V.weight := by
  have : LocallyCompactSpace U := V.property.1.locallyCompactSpace
  have : CompactSpace (G N m) := compactPlanes N m
  have : IsLocallyFiniteMeasure V.val := V.property.2.2.2.1
  have : IsFiniteMeasureOnCompacts V.weight := by
    constructor
    intro K hK
    rw [weight, Measure.map_apply measurable_fst hK.measurableSet]
    refine lt_of_le_of_lt (measure_mono (fun z hz => show z ∈ K ×ˢ (univ : Set (G N m)) from ⟨hz, trivial⟩)) ?_
    exact (hK.prod (isCompact_univ (X := G N m))).measure_lt_top (μ := V.val)
  infer_instance

/-- An increasing union over rational radii recovers the open ball.
This also works for a bound first proved on closed balls. -/
private lemma ball_bound (σ μ : Measure U) (x : U) (A : ℝ≥0∞) (r : ℝ)
    (h : ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) < r → σ (ball x q) ≤ A * μ (ball x r)) :
    σ (ball x r) ≤ A * μ (ball x r) := by
  let I := {q : ℚ // 0 < (q : ℝ) ∧ (q : ℝ) < r}
  let B := fun q : I => ball x (q.val : ℝ)
  have hd : Directed (· ⊆ ·) B := by
    intro i j
    rcases le_total (i.val : ℝ) (j.val : ℝ) with hij | hji
    · exact ⟨j, ball_subset_ball hij, Subset.rfl⟩
    · exact ⟨i, Subset.rfl, ball_subset_ball hji⟩
  have he : ball x r = ⋃ q, B q := by
    refine Subset.antisymm ?_ (iUnion_subset fun q => ball_subset_ball q.property.2.le)
    intro y hy
    obtain ⟨q, hq, hr⟩ := exists_rat_btwn (mem_ball.mp hy)
    exact mem_iUnion.mpr ⟨⟨q, dist_nonneg.trans_lt hq, hr⟩, mem_ball.mpr hq⟩
  conv_lhs => rw [he, hd.measure_iUnion]
  exact iSup_le fun q => h _ q.property.1 q.property.2

private lemma ball_meas (μ : Measure U) [SFinite μ] (r : ℝ) :
    Measurable fun x => μ (ball x r) :=
  measurable_measure_prodMk_left (ν := μ)
    (s := {p : U × U | dist p.2 p.1 < r})
    (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const)

theorem measurable_variation_good : VariationDensitySpec.measurable_variation_good := by
  rintro N m U V _ ⟨ν, _, rfl⟩ A R
  have : LocallyCompactSpace U := V.property.1.locallyCompactSpace
  have := weight_local V
  have := ν.variation_radon.2.1
  have he : {x : U | ∀ r ∈ Ioo 0 R,
      ν.variation (ball x r) ≤ ENNReal.ofReal A * V.weight (ball x r)} =
      ⋂ q : ℚ, ⋂ (_ : (q : ℝ) ∈ Ioo 0 R),
        {x : U | ν.variation (ball x q) ≤ ENNReal.ofReal A * V.weight (ball x q)} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun h q => h q, fun h r hr => ball_bound _ _ _ _ _ ?_⟩
    intro q hq hqr
    exact (h q ⟨hq, hqr.trans hr.2⟩).trans
      (mul_le_mul_right (measure_mono (ball_subset_ball hqr.le)) _)
  rw [he]
  exact MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
    measurableSet_le (ball_meas _ _) (measurable_const.mul (ball_meas _ _))

private lemma covering (U : Set (E N)) : HasBesicovitchCovering U := by
  obtain ⟨k, t, ht, hk⟩ := HasBesicovitchCovering.no_satelliteConfig (α := E N)
  exact ⟨k, t, ht, ⟨fun p => hk.false
    ⟨fun i => (p.c i).val, p.r, p.rpos, p.h, p.hlast, p.inter⟩⟩⟩

theorem ae_variation_bound : VariationDensitySpec.ae_variation_bound := by
  rintro N m U V hm _ ⟨ν, _, rfl⟩
  have : LocallyCompactSpace U := V.property.1.locallyCompactSpace
  have := weight_local V
  have := ν.variation_radon.2.1
  have := covering U
  filter_upwards [Measure.support_mem_ae (μ := V.weight),
    Besicovitch.ae_tendsto_rnDeriv ν.variation V.weight,
    Measure.rnDeriv_lt_top ν.variation V.weight] with x hx hlim hfin
  let A := (ν.variation.rnDeriv V.weight x).toReal + 1
  have hA : 0 < A := by unfold A; positivity
  have hlt : ν.variation.rnDeriv V.weight x < ENNReal.ofReal A :=
    (ENNReal.lt_ofReal_iff_toReal_lt hfin.ne).mpr (lt_add_one _)
  obtain ⟨δ, hδ, hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hlim (gt_mem_nhds hlt))
  obtain ⟨s, hs, hsub⟩ := nhds_basis_closedBall.mem_iff.mp (V.property.1.mem_nhds x.property)
  refine ⟨A, min s δ, hA, ⟨hm, x.property, lt_min hs hδ,
    (closedBall_subset_closedBall (min_le_left _ _)).trans hsub⟩, ?_⟩
  intro r hr
  refine ⟨(Measure.mem_support_iff_forall x).mp hx _ (ball_mem_nhds x hr.1),
    ball_bound _ _ _ _ _ ?_⟩
  intro q hq hqr
  have hq' : ν.variation (closedBall x q) / V.weight (closedBall x q) < ENNReal.ofReal A :=
    hd (show (q : ℝ) ∈ Ioo 0 δ from ⟨hq, (hqr.trans hr.2).trans_le (min_le_right _ _)⟩)
  have hle : ν.variation (closedBall x q) ≤ ENNReal.ofReal A * V.weight (closedBall x q) :=
    le_of_not_gt fun h => hq'.not_ge ((ENNReal.lt_div_iff_mul_lt
      (.inr ENNReal.ofReal_ne_top) (.inr (ENNReal.ofReal_pos.mpr hA).ne')).mpr h).le
  exact (measure_mono ball_subset_closedBall).trans (hle.trans
    (mul_le_mul_right (measure_mono (closedBall_subset_ball hqr)) _))

private lemma negative (ν : LocalVectorMeasure U (E N)) (hν : V.HasFirstVariation ν) :
    ∃ lam : LocalVectorMeasure U (E N), V.HasNegativeFirstVariation lam ∧
      lam.variation = ν.variation := by
  let L : LocalVectorMeasure U (E N) := ⟨fun W => -ν.val W, by
    constructor
    · intro W
      rw [VectorMeasure.variation_neg]
      exact ν.property.1 W
    · intro W Z hw
      rw [VectorMeasure.restrict_neg, ν.property.2 W Z hw]⟩
  refine ⟨L, ?_, ?_⟩
  · intro X W hx
    simp only [L, VectorMeasure.integral_neg_vectorMeasure, neg_neg, hν X W hx]
  · ext s hs
    simp only [LocalVectorMeasure.variation_iSup _ _ hs, L, VectorMeasure.variation_neg]

private lemma finite_of_monotone (a : E N) (A R : ℝ) (hR : V.admissibleRadius a R)
    (h : MonotoneOn (fun t => Real.exp (A*t) * (V.massRatio a t).toReal) (Ioo 0 R)) :
    ∃ c : ℝ≥0∞, c < ∞ ∧ V.HasTheta a c := by
  let f := fun t => Real.exp (A*t) * (V.massRatio a t).toReal
  let b := sInf (f '' Ioo 0 R)
  have hb : BddBelow (f '' Ioo 0 R) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, _, rfl⟩
    exact mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg
  have hf : Tendsto f (𝓝[>] 0) (𝓝 b) :=
    h.tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.mpr hR.2.2.1) hb
  have he : Tendsto (fun t : ℝ => Real.exp (A*t)) (𝓝[>] 0) (𝓝 1) := by
    simpa using (show Continuous (fun t : ℝ => Real.exp (A*t)) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  have hg : Tendsto (fun t => (V.massRatio a t).toReal) (𝓝[>] 0) (𝓝 b) := by
    have ht := hf.div he one_ne_zero
    rw [div_one] at ht
    exact ht.congr (fun t => mul_div_cancel_left₀ _ (Real.exp_pos (A*t)).ne')
  have hw : ω m ≠ 0 :=
    (isOpen_ball.measure_pos (euclideanVolume m) ⟨0, mem_ball_self zero_lt_one⟩).ne'
  refine ⟨ENNReal.ofReal b / ω m, (ENNReal.div_ne_top ENNReal.ofReal_ne_top hw).lt_top, ?_⟩
  apply (ENNReal.Tendsto.div (ENNReal.tendsto_ofReal hg) (.inr hw)
    tendsto_const_nhds (.inr ENNReal.ofReal_ne_top)).congr'
  filter_upwards [Ioo_mem_nhdsGT hR.2.2.1] with t ht
  have hfin : V.massRatio a t ≠ ∞ :=
    ENNReal.div_ne_top (ne_top_of_le_ne_top (V.ballMass_finite a hR)
      (measure_mono (ball_subset_ball ht.2.le))) (pow_ne_zero _ (ENNReal.ofReal_pos.mpr ht.1).ne')
  rw [ENNReal.ofReal_toReal hfin, V.densityRatio_massRatio a t ht.1]

theorem ae_finite_density : VariationDensitySpec.ae_finite_density := by
  rintro N m U V hm ⟨ν, hν⟩
  obtain ⟨lam, hl, he⟩ := negative V ν hν
  filter_upwards [ae_variation_bound V hm ν.variation ⟨ν, hν, rfl⟩] with x hx
  obtain ⟨A, R, hA, hR, hb⟩ := hx
  apply finite_of_monotone V x.val A R hR
  apply radial_exponential V x.val R hR lam hl A
  intro t ht
  have hw : V.ballMass x.val t = V.weight (ball x t) :=
    Measure.map_apply measurable_subtype_coe measurableSet_ball
  have hball : {y : U | ‖y.val - x.val‖ < t} = ball x t := by
    ext y
    change ‖y.val - x.val‖ < t ↔ dist y.val x.val < t
    rw [dist_eq_norm]
  have hfin : V.weight (ball x t) ≠ ∞ := by
    rw [← hw]
    exact ne_top_of_le_ne_top (V.ballMass_finite x.val hR)
      (measure_mono (ball_subset_ball ht.2.le))
  rw [he, hball, hw]
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) (hb t ht).2
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA.le] at h

end A056.Varifold
