import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.RadialDifferential
import Mathlib.MeasureTheory.VectorMeasure.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace
namespace A056.Varifold
variable {N m : ℕ} {U : Set (E N)} (V : Varifold U m) (a : E N) {R : ℝ}

private theorem projTrace (P : E N →L[ℝ] E N) (h : IsStarProjection P) :
    LinearMap.trace ℝ (E N) P.toLinearMap = (Module.finrank ℝ P.range : ℝ) :=
  (LinearMap.IsIdempotentElem.isProj_range (f := P.toLinearMap)
    (congrArg ContinuousLinearMap.toLinearMap h.isIdempotentElem.eq)).trace

theorem compactPlanes (N m : ℕ) : CompactSpace (G N m) := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_closedBall (0 : E N →L[ℝ] E N) 1).of_isClosed_subset
  · let T : (E N →L[ℝ] E N) →ₗ[ℝ] ℝ :=
      (LinearMap.trace ℝ (E N)).comp (ContinuousLinearMap.coeLM ℝ)
    have he : {p : E N →L[ℝ] E N | IsStarProjection p ∧ Module.finrank ℝ p.range = m} =
        ({p | p * p = p} ∩ {p | star p = p}) ∩ {p | T p = m} := by
      ext p
      constructor
      · rintro ⟨h, e⟩
        exact ⟨⟨h.1, h.2⟩, (projTrace p h).trans (by rw [e])⟩
      · rintro ⟨⟨h, e⟩, t⟩
        have hp : IsStarProjection p := ⟨h,e⟩
        exact ⟨hp, Nat.cast_injective (R := ℝ) ((projTrace p hp).symm.trans t)⟩
    change IsClosed {p : E N →L[ℝ] E N | IsStarProjection p ∧ Module.finrank ℝ p.range = m}
    rw [he]
    exact ((isClosed_eq (continuous_id.mul continuous_id) continuous_id).inter
      (isClosed_eq (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E N) (F := E N)).continuous continuous_id)).inter
        (isClosed_eq T.continuous_of_finiteDimensional continuous_const)
  · intro p hp
    simpa only [Metric.mem_closedBall, dist_zero_right] using hp.1.norm_le

theorem ballMass_eq (t : ℝ) : V.ballMass a t =
    V.val {z | ‖z.1.val - a‖ < t} := by
  rw [ballMass, ambientWeight, weight, Measure.map_apply measurable_subtype_coe
    Metric.isOpen_ball.measurableSet, Measure.map_apply measurable_fst
      (measurable_subtype_coe Metric.isOpen_ball.measurableSet)]
  simp only [Metric.ball, dist_eq_norm]
  rfl

private lemma finiteProd {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace (X × Y)] (μ : Measure (X × Y)) [IsLocallyFiniteMeasure μ]
    {s : Set X} (hs : IsCompact s) {t : Set (X × Y)} (ht : ∀ z ∈ t, z.1 ∈ s) : μ t ≠ ∞ := by
  exact ne_top_of_le_ne_top ((hs.prod (isCompact_univ (X := Y))).measure_lt_top (μ := μ)).ne
    (measure_mono fun z hz => ⟨ht z hz, trivial⟩)

/-- The ball itself is a valid domain for the local representative of λ. -/
def radialDomain (h : V.admissibleRadius a R) : RCOpen U := by
  have hc : IsCompact ((Subtype.val : U → E N) ⁻¹' Metric.closedBall a R) := by
    rw [IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_of_subset]
    · exact isCompact_closedBall _ _
    · rw [Subtype.range_val]; exact h.2.2.2
  refine ⟨{x | ‖x.val - a‖ < R}, isOpen_lt (by fun_prop) continuous_const,
    hc.of_isClosed_subset isClosed_closure (closure_minimal ?_ hc.isClosed)⟩
  intro x hx
  change dist x.val a ≤ R
  rw [dist_eq_norm]
  exact le_of_lt hx

theorem ballMass_finite (h : V.admissibleRadius a R) : V.ballMass a R ≠ ∞ := by
  have : CompactSpace (G N m) := compactPlanes N m
  have : IsLocallyFiniteMeasure V.val := V.property.2.2.2.1
  have hc : IsCompact ((Subtype.val : U → E N) ⁻¹' Metric.closedBall a R) := by
    rw [(IsEmbedding.subtypeVal).isCompact_iff, image_preimage_eq_of_subset]
    · exact isCompact_closedBall _ _
    · rw [Subtype.range_val]; exact h.2.2.2
  rw [ballMass_eq]
  apply finiteProd V.val hc
  intro z hz
  change dist z.1.val a ≤ R
  rw [dist_eq_norm]
  exact le_of_lt hz

theorem ballMass_left (t : ℝ) : Tendsto (V.ballMass a) (𝓝[<] t) (𝓝 (V.ballMass a t)) := by
  have mono : Monotone (V.ballMass a) := fun _ _ h => measure_mono (Metric.ball_subset_ball h)
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · have he : Metric.ball a t = ⋃ r : Iio t, Metric.ball a r.val := by
      ext x
      simp only [Metric.mem_ball, mem_iUnion]
      exact ⟨fun h => let ⟨r, hr, hr'⟩ := exists_between h; ⟨⟨r,hr'⟩,hr⟩,
        fun ⟨r,hr⟩ => hr.trans r.property⟩
    have hm : Monotone (fun r : Iio t => Metric.ball a r.val) :=
      fun _ _ h => Metric.ball_subset_ball h
    rw [ballMass, he, hm.measure_iUnion, lt_iSup_iff] at hb
    obtain ⟨r,hr⟩ := hb
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (show r.val < t from r.property))]
      with x hx using hr.trans_le (mono (le_of_lt hx))
  · filter_upwards [self_mem_nhdsWithin] with x hx using (mono (le_of_lt hx)).trans_lt hb

theorem radial_regularity : RadialDifferentialSpec.regularity := by
  intro N m U V a R h
  have hf (t : ℝ) (ht : t < R) : V.ballMass a t ≠ ∞ :=
    ne_top_of_le_ne_top (V.ballMass_finite a h) (measure_mono (Metric.ball_subset_ball ht.le))
  simp only [massRatio, ENNReal.toReal_div, ENNReal.toReal_pow]
  simp only [div_eq_mul_inv]
  constructor
  · have hm : MonotoneOn (fun t => (V.ballMass a t).toReal) (Ioo 0 R) :=
      fun x _ y hy hxy => ENNReal.toReal_mono (hf y hy.2) (measure_mono (Metric.ball_subset_ball hxy))
    have hn : MonotoneOn (fun t => -((ENNReal.ofReal t).toReal ^ m)⁻¹) (Ioo 0 R) := by
      intro x hx y hy hxy
      simp only [ENNReal.toReal_ofReal hx.1.le, ENNReal.toReal_ofReal hy.1.le]
      apply neg_le_neg
      simpa only [one_div] using one_div_le_one_div_of_le (pow_pos hx.1 m) (pow_le_pow_left₀ hx.1.le hxy m)
    have hc : MonotoneOn (fun _ : ℝ => (-1 : ℝ)) (Ioo 0 R) := monotone_const.monotoneOn _
    simpa only [Pi.mul_def, neg_mul, one_mul, neg_neg] using
      hm.locallyBoundedVariationOn.mul (hc.locallyBoundedVariationOn.mul hn.locallyBoundedVariationOn)
  · intro t ht
    have hb := (ENNReal.tendsto_toReal (hf t ht.2)).comp (V.ballMass_left a t)
    have hd := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp (ENNReal.continuous_ofReal.tendsto t)
    exact hb.mul (((hd.pow m).inv₀ (by rw [ENNReal.toReal_ofReal ht.1.le]; exact (pow_pos ht.1 m).ne')).mono_left nhdsWithin_le_nhds)

private def tailInt (R : ℝ) (g : ℝ → ℝ) (b : ℝ) := ∫ t in b..R, g t

private lemma tail_eq {g : ℝ → ℝ} (hs : tsupport g ⊆ Ioo 0 R) {b : ℝ} (hb : 0 ≤ b) :
    (∫ t in Ioo 0 R, (Ioi b).indicator g t) = tailInt R g b := by
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    show Ioi b ∩ Ioo 0 R = Ioo b R by
      ext t
      exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,hb.trans_lt h.1,h.2⟩⟩, tailInt]
  rcases le_total b R with h|h
  · rw [intervalIntegral.integral_of_le h, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [Ioo_eq_empty_of_le h, setIntegral_empty, intervalIntegral.integral_symm,
    intervalIntegral.integral_of_le h]
  symm
  apply neg_eq_zero.mpr
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact image_eq_zero_of_notMem_tsupport (fun he => (hs he).2.not_ge ht.1.le)

/-- Fubini with the finite signed measure of the radius interval and λ. -/
private lemma moment_swap (lam : LocalVectorMeasure U (E N)) (W : RCOpen U)
    {g : ℝ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) (hs : tsupport g ⊆ Ioo 0 R) :
    (∫ t in Ioo 0 R, g t * radialMoment lam W a t) =
      ∫ᵛ x, tailInt R g ‖x.val - a‖ • (x.val - a) ∂[innerSL ℝ; lam.val W] := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 R)
  have : IsFiniteMeasure μ := by unfold μ; infer_instance
  have : IsFiniteMeasure (lam.val W).variation := lam.property.1 W
  let k (t : ℝ) (x : U) := (Ioi ‖x.val - a‖).indicator g t • (x.val - a)
  have hi : Integrable (Function.uncurry k) (μ.toSignedMeasure.variation.prod (lam.val W).variation) := by
    rw [Measure.variation_toSignedMeasure]
    obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hg
    have hm : Measurable (Function.uncurry k) := by
      have he : Function.uncurry k = fun p : ℝ × U =>
          {q : ℝ × U | ‖q.2.val - a‖ < q.1}.indicator (g ∘ Prod.fst) p • (p.2.val - a) := by
        ext1 p
        simp [Function.uncurry, k, indicator]
      rw [he]
      exact ((hg.measurable.comp measurable_fst).indicator
        (measurableSet_lt (by fun_prop) measurable_fst)).smul (by fun_prop)
    apply Integrable.of_bound hm.aestronglyMeasurable (|C| * |R|)
    refine Eventually.of_forall fun ⟨t,x⟩ => ?_
    simp only [Function.uncurry, k, norm_smul]
    by_cases ht : ‖x.val - a‖ < t ∧ g t ≠ 0
    · rw [indicator_of_mem (show t ∈ Ioi ‖x.val - a‖ from ht.1)]
      exact mul_le_mul ((hC t).trans (le_abs_self C))
        (ht.1.le.trans ((hs (subset_tsupport g ht.2)).2.le.trans (le_abs_self R)))
        (norm_nonneg _) (abs_nonneg _)
    have hz : (Ioi ‖x.val - a‖).indicator g t = 0 := by
      by_cases he : ‖x.val - a‖ < t
      · simp [indicator, show g t = 0 by by_contra h; exact ht ⟨he,h⟩]
      exact indicator_of_notMem he _
    rw [hz, norm_zero, zero_mul]
    exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have : IsFiniteMeasure μ.toSignedMeasure.variation := by rw [Measure.variation_toSignedMeasure]; infer_instance
  have he := VectorMeasure.integral_integral_swap (μ := μ.toSignedMeasure) (ν := lam.val W)
    (f := k) (B := innerSL ℝ) (D := innerSL ℝ)
    (C := (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).flip)
    (A := (ContinuousLinearMap.lsmul ℝ ℝ (E := E N)).flip) hi
    (fun x y z => by simp)
  simp only [VectorMeasure.integral_toSignedMeasure] at he
  refine Eq.trans ?_ (he.trans ?_)
  · apply integral_congr_ae
    refine Eventually.of_forall fun t => ?_
    unfold radialMoment
    dsimp only
    rw [← smul_eq_mul, ← VectorMeasure.integral_fun_smul]
    apply VectorMeasure.integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    by_cases h : ‖x.val - a‖ < t <;> simp [k, indicator, h]
  · apply VectorMeasure.integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    unfold k μ
    dsimp only
    rw [integral_smul_const, tail_eq hs (norm_nonneg _)]

/-- The inner integral counts every radius strictly below t, including zero. -/
private lemma mass_swap (h : V.admissibleRadius a R)
    {g : ℝ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) (hs : tsupport g ⊆ Ioo 0 R) :
    (∫ t in Ioo 0 R, g t * (V.ballMass a t).toReal) =
      (∫ z, tailInt R g ‖z.1.val - a‖ ∂V.val) ∧
    Integrable (fun z => tailInt R g ‖z.1.val - a‖) V.val := by
  have : IsLocallyFiniteMeasure V.val := V.property.2.2.2.1
  let μ : Measure ℝ := volume.restrict (Ioo 0 R)
  have : IsFiniteMeasure μ := by unfold μ; infer_instance
  let s := {z : GrassmannBundle U m | ‖z.1.val - a‖ < R}
  have hf : V.val s ≠ ∞ := by rw [← ballMass_eq]; exact V.ballMass_finite a h
  let k (t : ℝ) (z : GrassmannBundle U m) := (Ioi ‖z.1.val - a‖).indicator g t
  have hi : Integrable (Function.uncurry k) (μ.prod V.val) := by
    obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hg
    have he : Function.uncurry k =
        {q : ℝ × GrassmannBundle U m | ‖q.2.1.val - a‖ < q.1}.indicator (g ∘ Prod.fst) := by
      funext p
      simp [Function.uncurry,k,indicator]
    have hfin : (μ.prod V.val) (univ ×ˢ s) ≠ ∞ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top (measure_ne_top _ _) hf
    have hms : MeasurableSet s := measurableSet_lt (by fun_prop) measurable_const
    refine ((integrableOn_const (C := C) hfin).integrable_indicator
      (MeasurableSet.univ.prod hms)).mono' ?_ ?_
    · rw [he]
      exact ((hg.measurable.comp measurable_fst).indicator
        (measurableSet_lt (by fun_prop) measurable_fst)).aestronglyMeasurable
    refine Eventually.of_forall fun ⟨t,z⟩ => ?_
    simp only [Function.uncurry, k]
    by_cases hz : z ∈ s
    · rw [indicator_of_mem (show (t,z) ∈ univ ×ˢ s from ⟨trivial,hz⟩)]
      exact (norm_indicator_le_norm_self _ _).trans (hC t)
    rw [indicator_of_notMem (show (t,z) ∉ univ ×ˢ s from fun h => hz h.2)]
    by_cases ht : ‖z.1.val - a‖ < t
    · have hg0 : g t = 0 := image_eq_zero_of_notMem_tsupport
        (fun he => hz (ht.trans (hs he).2))
      simp [indicator, hg0]
    simp [indicator, ht]
  have ht : (fun z => ∫ t, k t z ∂μ) = fun z => tailInt R g ‖z.1.val - a‖ :=
    funext fun z => tail_eq hs (norm_nonneg _)
  rw [← ht]
  refine ⟨Eq.trans ?_ (integral_integral_swap (f := k) hi), hi.integral_prod_right⟩
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  have he : k t = {z : GrassmannBundle U m | ‖z.1.val - a‖ < t}.indicator (fun _ => g t) := by
    funext z
    simp [k, indicator]
  dsimp only
  rw [he, integral_indicator (measurableSet_lt (by fun_prop) measurable_const),
    setIntegral_const, smul_eq_mul, mul_comm, ballMass_eq]
  rfl

private lemma tail_deriv {g : ℝ → ℝ} (hg : Continuous g) (b : ℝ) :
    HasDerivAt (tailInt R g) (-g b) b :=
  intervalIntegral.integral_hasDerivAt_left (hg.intervalIntegrable _ _)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt

private lemma tail_local {g : ℝ → ℝ} (hg : Continuous g) (hs : tsupport g ⊆ Ioo 0 R) {b : ℝ}
    (hb : b ∉ tsupport g) :
    tailInt R g =ᶠ[𝓝 b] fun _ => tailInt R g b := by
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp (notMem_tsupport_iff_eventuallyEq.mp hb)
  filter_upwards [Metric.ball_mem_nhds b hε] with x hx
  unfold tailInt
  have hz : (∫ t in x..b, g t) = 0 := by
    rw [← intervalIntegral.integral_zero (a := x) (b := b) (μ := volume) (E := ℝ)]
    apply intervalIntegral.integral_congr
    exact fun t ht => he (by
      exact (convex_ball b ε).ordConnected.uIcc_subset hx (Metric.mem_ball_self hε) ht)
  have hi : Integrable g := by
    exact (show Continuous g from by assumption).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
        ((subset_tsupport g).trans (hs.trans Ioo_subset_Icc_self)))
  exact (intervalIntegral.integral_add_adjacent_intervals
    hi.intervalIntegrable hi.intervalIntegrable).symm.trans (by rw [hz, zero_add])

private def fieldR (R : ℝ) (g : ℝ → ℝ) (x : E N) :=
  tailInt R g ‖x - a‖ • (x - a)

private lemma tail_out {g : ℝ → ℝ} (hs : tsupport g ⊆ Ioo 0 R)
    {b : ℝ} (hb : 0 ≤ b) (h : R ≤ b) : tailInt R g b = 0 := by
  rw [← tail_eq hs hb]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact indicator_of_notMem (not_lt.mpr (ht.2.le.trans h)) _

private lemma field_support {g : ℝ → ℝ} (hg : Continuous g) (hs : tsupport g ⊆ Ioo 0 R) :
    tsupport (fieldR a R g) ⊆ Metric.ball a R := by
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm]
  by_contra! he
  have ht := tail_local hg hs (b := ‖x - a‖) (fun h => (hs h).2.not_ge he)
  refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
  filter_upwards [((continuous_id.sub (continuous_const (y := a))).norm.tendsto x).eventually ht] with y hy
  change tailInt R g ‖y - a‖ = tailInt R g ‖x - a‖ at hy
  simp [fieldR, hy, tail_out hs (norm_nonneg _) he]

private lemma center_scalar {g : ℝ → ℝ} (hg : Continuous g) (hs : tsupport g ⊆ Ioo 0 R) :
    (fun x => tailInt R g ‖x - a‖) =ᶠ[𝓝 a] fun _ => tailInt R g 0 := by
  have ht := tail_local hg hs (b := 0) (fun h => (lt_irrefl _) (hs h).1)
  have he : Tendsto (fun x => ‖x - a‖) (𝓝 a) (𝓝 0) := by
    simpa using ((continuous_id.sub (continuous_const (y := a))).norm.tendsto a)
  exact he.eventually ht

private lemma field_diff {g : ℝ → ℝ} (hg : Continuous g) (hs : tsupport g ⊆ Ioo 0 R) :
    ContDiff ℝ 1 (fieldR a R g) := by
  have ht : ContDiff ℝ 1 (tailInt R g) := by
    rw [contDiff_one_iff_deriv]
    exact ⟨fun b => (tail_deriv hg b).differentiableAt, by
      rw [show deriv (tailInt R g) = fun b => -g b from funext fun b => (tail_deriv hg b).deriv]
      exact hg.neg⟩
  change ContDiff ℝ 1 ((fun x => tailInt R g ‖x - a‖) • (fun x => x - a))
  refine ContDiff.smul ?_ (contDiff_id.sub contDiff_const)
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases he : x = a
  · subst x
    exact contDiffAt_const.congr_of_eventuallyEq (center_scalar a hg hs)
  exact ht.contDiffAt.comp x ((contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr he))

private lemma proj_inner (S : G N m) (v : E N) :
    ⟪v, S.val v⟫_ℝ = ‖v‖^2 - ‖perpProj S v‖^2 := by
  have hp : IsStarProjection (perpProj S) := S.property.1.one_sub
  have he : ContinuousLinearMap.adjoint (perpProj S) = perpProj S := hp.2
  have hi : perpProj S (perpProj S v) = perpProj S v :=
    DFunLike.congr_fun hp.1.eq v
  rw [← real_inner_self_eq_norm_sq (perpProj S v), ← ContinuousLinearMap.adjoint_inner_right,
    he, hi]
  simp only [perpProj, sub_apply, one_apply_eq_self,
    inner_sub_right, real_inner_self_eq_norm_sq, sub_sub_cancel]

private lemma scalar_deriv {g : ℝ → ℝ} (hg : Continuous g) (hs : tsupport g ⊆ Ioo 0 R)
    (x : E N) :
    HasFDerivAt (fun y => tailInt R g ‖y - a‖)
      ((-g ‖x-a‖ / ‖x-a‖) • innerSL ℝ (x-a)) x := by
  by_cases he : x = a
  · subst x
    simpa using (hasFDerivAt_const (𝕜 := ℝ) (tailInt R g 0) a).congr_of_eventuallyEq
      (center_scalar a hg hs)
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr he)
  have hd := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const a).norm_sq.sqrt (pow_ne_zero 2 hn)
  simp only [id_eq, Real.sqrt_sq (norm_nonneg _), ContinuousLinearMap.comp_id] at hd
  have ht := (tail_deriv (R := R) hg ‖x-a‖).comp_hasFDerivAt x hd
  convert ht using 1
  all_goals try rfl
  ext1 y
  simp only [smul_apply, smul_eq_mul, two_smul, add_apply]
  field_simp
  ring

private lemma field_div {g : ℝ → ℝ} (hg : Continuous g) (hs : tsupport g ⊆ Ioo 0 R)
    (z : GrassmannBundle U m) :
    tangentialDiv z.2 (fieldR a R g) z.1.val =
      (m : ℝ) * tailInt R g ‖z.1.val-a‖ - g ‖z.1.val-a‖ * ‖z.1.val-a‖ +
      g ‖z.1.val-a‖ * ‖z.1.val-a‖ * radialDefect a z := by
  let v := z.1.val - a
  let D := (-g ‖v‖ / ‖v‖) • innerSL ℝ v
  have hd := (scalar_deriv a hg hs z.1.val).smul ((hasFDerivAt_id (𝕜 := ℝ) z.1.val).sub_const a)
  have he : (z.2.val.comp (fderiv ℝ (fieldR a R g) z.1.val)).toLinearMap =
      tailInt R g ‖v‖ • z.2.val.toLinearMap + D.toLinearMap.smulRight (z.2.val v) := by
    rw [show fderiv ℝ (fieldR a R g) z.1.val = _ from hd.fderiv]
    ext1 y
    simp [D, v]
  rw [tangentialDiv, he, map_add, map_smul, projTrace _ z.2.property.1, z.2.property.2,
    LinearMap.trace_smulRight]
  change tailInt R g ‖v‖ * m + (-g ‖v‖ / ‖v‖) * ⟪v, z.2.val v⟫_ℝ =
    m * tailInt R g ‖v‖ - g ‖v‖ * ‖v‖ + g ‖v‖ * ‖v‖ * (‖perpProj z.2 v‖^2 / ‖v‖^2)
  rw [proj_inner]
  by_cases hz : ‖v‖ = 0
  · rw [hz]; ring
  field_simp
  ring

private lemma quotient_data (k : ℕ) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hs : tsupport ψ ⊆ Ioo 0 R) :
    Continuous (fun t => ψ t / t^k) ∧ HasCompactSupport (fun t => ψ t / t^k) ∧
    tsupport (fun t => ψ t / t^k) ⊆ Ioo 0 R := by
  have h : tsupport (fun t => ψ t / t^k) ⊆ Ioo 0 R := by
    apply Subset.trans _ hs
    apply closure_mono
    intro t ht he
    exact ht (by simp [show ψ t = 0 from he])
  refine ⟨continuous_iff_continuousAt.mpr fun t => ?_,
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      ((subset_tsupport _).trans (h.trans Ioo_subset_Icc_self)), h⟩
  by_cases he : t = 0
  · subst t
    exact continuousAt_const.congr (notMem_tsupport_iff_eventuallyEq.mp
      (show 0 ∉ tsupport (fun t => ψ t / t^k) from fun ht => lt_irrefl _ (h ht).1)).symm
  exact hψ.continuousAt.div (continuousAt_id.pow k) (pow_ne_zero k he)

/-- Integrate the derivative of ψ(t)/t^m up to R, including b = 0. -/
private lemma weighted_tail (m : ℕ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hs : tsupport ψ ⊆ Ioo 0 R) (b : ℝ) :
    tailInt R (fun t => deriv ψ t / t^m) b =
      m * tailInt R (fun t => ψ t / t^(m+1)) b - ψ b / b^m := by
  have hg := (quotient_data (m+1) hψ.continuous hs).1
  have hk := (quotient_data m (contDiff_one_iff_deriv.mp hψ).2
    (tsupport_deriv_subset.trans hs)).1
  have hd (t : ℝ) : HasDerivAt (fun t => ψ t / t^m)
      (deriv ψ t / t^m - m * (ψ t / t^(m+1))) t := by
    by_cases he : t = 0
    · subst t
      have hn : (0 : ℝ) ∉ tsupport ψ := fun h => lt_irrefl _ (hs h).1
      rw [deriv_of_notMem_tsupport hn, image_eq_zero_of_notMem_tsupport hn,
        zero_div, zero_div, mul_zero, sub_zero]
      exact HasDerivAt.of_notMem_tsupport fun h =>
        lt_irrefl _ ((quotient_data m hψ.continuous hs).2.2 h).1
    have ht := ((contDiff_one_iff_deriv.mp hψ).1 t).hasDerivAt.div
      ((hasDerivAt_id' t).pow m) (pow_ne_zero m he)
    convert! ht using 1
    rw [pow_succ]
    cases m with
    | zero => simp
    | succ n =>
      simp only [Pi.pow_apply, Nat.add_sub_cancel, pow_succ]
      field_simp
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := b) (b := R)
    (fun t _ => hd t) ((hk.sub (continuous_const.mul hg)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (hk.intervalIntegrable _ _)
      ((show Continuous (fun t => (m : ℝ) * (ψ t / t^(m+1))) from continuous_const.mul hg).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    image_eq_zero_of_notMem_tsupport (show R ∉ tsupport ψ from fun h => lt_irrefl _ (hs h).2),
    zero_div, zero_sub] at hi
  unfold tailInt
  exact (sub_eq_iff_eq_add.mp hi).trans (by ring)

theorem defect_bound (z : GrassmannBundle U m) : ‖radialDefect a z‖ ≤ 1 := by
  unfold radialDefect
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
  have hp : ‖perpProj z.2‖ ≤ 1 := z.2.property.1.one_sub.norm_le
  exact div_le_one_of_le₀ (pow_le_pow_left₀ (norm_nonneg _)
    (((perpProj z.2).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hp)) _)
    (sq_nonneg _)

theorem defect_measurable : Measurable (radialDefect (U := U) (m := m) a) := by
  have hc : Continuous (fun z : GrassmannBundle U m => perpProj z.2 (z.1.val - a)) := by
    unfold perpProj
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).clm_apply
      ((continuous_subtype_val.comp continuous_fst).sub continuous_const)
  exact (hc.norm.pow 2).measurable.div (by fun_prop)

private lemma cancel_radius {ψ : ℝ → ℝ} (hs : tsupport ψ ⊆ Ioo 0 R) (m : ℕ) (t : ℝ) :
    ψ t / t^(m+1) * t = ψ t / t^m := by
  by_cases ht : t = 0
  · subst t
    rw [image_eq_zero_of_notMem_tsupport (show (0 : ℝ) ∉ tsupport ψ from
      fun h => lt_irrefl _ (hs h).1)]
    simp
  rw [pow_succ]
  field_simp

theorem radial_differential : RadialDifferentialSpec.differential := by
  intro N m U V a R h lam hlam W hw ψ hψ _ hs
  let g (t : ℝ) := ψ t / t^(m+1)
  let k (t : ℝ) := deriv ψ t / t^m
  obtain ⟨hg,hgc,hgs⟩ := quotient_data (m+1) hψ.continuous hs
  obtain ⟨hk,hkc,hks⟩ := quotient_data m (contDiff_one_iff_deriv.mp hψ).2
    (tsupport_deriv_subset.trans hs)
  have ht : tsupport (fieldR a R g) ⊆ Metric.ball a R := field_support a hg hgs
  let X : VariationTest U := ⟨fieldR a R g, field_diff a hg hgs,
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall a R)
      ((subset_tsupport _).trans (ht.trans Metric.ball_subset_closedBall)),
    ht.trans (Metric.ball_subset_closedBall.trans h.2.2.2)⟩
  have hw' : Subtype.val ⁻¹' tsupport X.val ⊆ W.val := by
    intro x hx
    apply hw
    change ‖x.val - a‖ < R
    rw [← dist_eq_norm]
    exact ht hx
  have hv := hlam X W hw'
  have hm := moment_swap a lam W hg hgc hgs
  let r (z : GrassmannBundle U m) := ‖z.1.val - a‖
  let d (z : GrassmannBundle U m) := ψ (r z) / r z ^ m
  have hi : Integrable (fun z => tailInt R k (r z)) V.val :=
    (mass_swap V a h hk hkc hks).2
  have hd : Integrable d V.val := by
    have hj := ((mass_swap V a h hg hgc hgs).2.const_mul (m : ℝ)).sub hi
    apply hj.congr
    refine Eventually.of_forall fun z => ?_
    change (m : ℝ) * tailInt R g (r z) - tailInt R (fun t => deriv ψ t / t^m) (r z) = d z
    rw [weighted_tail m hψ hs]
    exact sub_sub_cancel _ _
  have hq : Integrable (fun z => d z * radialDefect a z) V.val :=
    hd.mul_bdd (defect_measurable a).aestronglyMeasurable (Eventually.of_forall (defect_bound a))
  have hv' : V.firstVariation X =
      (∫ z, tailInt R k (r z) ∂V.val) + ∫ z, d z * radialDefect a z ∂V.val := by
    rw [← integral_add hi hq]
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    change tangentialDiv z.2 (fieldR a R g) z.1.val =
      tailInt R (fun t => deriv ψ t / t^m) (r z) + d z * radialDefect a z
    rw [field_div a hg hgs z, weighted_tail m hψ hs]
    unfold d r
    rw [cancel_radius hs]
  have he : (∫ t in Ioo 0 R, deriv ψ t * (V.massRatio a t).toReal) =
      ∫ z, tailInt R k (r z) ∂V.val := by
    refine Eq.trans ?_ (mass_swap V a h hk hkc hks).1
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    dsimp only
    rw [massRatio, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofReal ht.1.le]
    ring
  rw [he, hm]
  rw [hv'] at hv
  change -(∫ z, tailInt R k (r z) ∂V.val) =
    (∫ z, d z * radialDefect a z ∂V.val) + ∫ᵛ x, X.val x.val ∂[innerSL ℝ; lam.val W]
  exact neg_eq_iff_add_eq_zero.mpr (by rw [← add_assoc, hv, neg_add_cancel])

end A056.Varifold
