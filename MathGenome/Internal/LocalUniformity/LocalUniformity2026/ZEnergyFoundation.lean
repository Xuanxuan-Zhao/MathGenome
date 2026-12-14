import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZEnergyFoundation
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZQuotient
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

namespace LocalUniformity.Eisenstein.ZEnergy

open MeasureTheory Topology TopologicalSpace
open Hyperbolic ZQuotientSpec ZEnergySpec ZSeriesSpec
open scoped Matrix ENNReal ContDiff
open KubSpec (Group)
open scoped InnerProductSpace
open Filter Function
attribute [local instance] ZEnergySpec.orbitBorel ZEnergySpec.torusBorel

noncomputable section

theorem ends : endsStatement := by
  classical
  intro H m geom T hT
  obtain ⟨n, g, Λ, data, disjoint, compact⟩ := geom.2.2.2.2 T hT
  have chooseEnd (i : Fin n) : ∃ e : End H m T,
      e.representative = g i := by
    obtain ⟨lat, hopen, coord, hcoord⟩ := data i
    let : CompactSpace (ℂ ⧸ Λ i) := lat.2.1
    let : MeasurableSpace (ℂ ⧸ Λ i) := borel _
    let : BorelSpace (ℂ ⧸ Λ i) := ⟨rfl⟩
    let K : PositiveCompacts (ℂ ⧸ Λ i) := ⊤
    let μ : Measure (ℂ ⧸ Λ i) := Measure.addHaarMeasure K
    have hμ : μ.IsAddHaarMeasure := by
      dsimp only [μ]
      infer_instance
    have hprob : μ Set.univ = 1 := by
      simpa only [K, μ, ← PositiveCompacts.coe_top] using
        (Measure.addHaarMeasure_self (K₀ := K))
    exact ⟨⟨g i, Λ i, lat, hopen, coord, hcoord, μ, hμ, hprob⟩, rfl⟩
  choose e he using chooseEnd
  refine ⟨⟨n, e, ?_, ?_⟩⟩
  · simpa only [he] using disjoint
  · simpa only [he] using compact

private theorem isOpen_upper : IsOpen upper :=
  isOpen_lt continuous_const (continuous_apply 2)

/-- The isometric quotient charts give open Euclidean charts around every orbit. -/
theorem chart_cover {H : Subgroup Group} (h : QuotientCharts H) (x : OrbitSpace H) :
    ∃ c : Chart H, x ∈ Set.range c.chartMap := by
  obtain ⟨p, rfl⟩ := Quot.exists_rep x
  obtain ⟨U, hU, hp, hchart⟩ := h.2.2.1 p
  let f (q : U) : Coordinates := q.val.val
  have hf : IsOpenEmbedding f :=
    isOpen_upper.isOpenEmbedding_subtypeVal.comp hU.isOpenEmbedding_subtypeVal
  let e : U ≃ₜ Set.range f := hf.isEmbedding.toHomeomorph
  have hupper : Set.range f ⊆ upper := by
    rintro _ ⟨q, rfl⟩
    exact q.val.property
  let c : Chart H :=
    ⟨Set.range f, hf.isOpen_range, hupper, by
      convert hchart.comp e.symm.isOpenEmbedding using 1
      funext q
      congr 1
      apply Subtype.ext
      exact (congrArg Subtype.val (e.apply_symm_apply q)).symm⟩
  refine ⟨c, ⟨e ⟨p, hp⟩, ?_⟩⟩
  rfl

theorem cutoff_cover : cutoffCoverStatement := by
  classical
  intro H m geom K hK
  have around (x : OrbitSpace H) :
      ∃ (c : Chart H) (b : Coordinates → ℝ) (U : Set (OrbitSpace H)),
        ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ tsupport b ⊆ c.domain ∧
        (∀ p, 0 ≤ b p) ∧ IsOpen U ∧ x ∈ U ∧
        ∀ z ∈ U, ∃ p : c.domain, c.chartMap p = z ∧ 0 < b p.val := by
    obtain ⟨c, p, rfl⟩ := chart_cover geom.2.2.1 x
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp c.open_domain p.val p.property
    let b : ContDiffBump p.val := ⟨r / 4, r / 2, by positivity, by linarith⟩
    let W := (Subtype.val : c.domain → Coordinates) ⁻¹' Metric.ball p.val b.rOut
    refine ⟨c, b, c.chartMap '' W, b.contDiff, ?_, ?_, b.nonneg',
      c.open_embedding.isOpenMap _ (Metric.isOpen_ball.preimage continuous_subtype_val),
      ⟨p, Metric.mem_ball_self b.rOut_pos, rfl⟩, ?_⟩
    · change IsCompact (tsupport (b : Coordinates → ℝ))
      rw [b.tsupport_eq]
      exact isCompact_closedBall _ _
    · rw [b.tsupport_eq]
      exact (Metric.closedBall_subset_ball (by dsimp [b]; linarith)).trans hball
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨q, rfl, b.pos_of_mem_ball hq⟩
  choose c b U hb hsupp hsub hnonneg hU hx hpos using around
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hU
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hx x⟩)
  let e := s.equivFin.symm
  refine ⟨s.card, fun j => c (e j), fun j => b (e j),
    ⋃ j : Fin s.card, U (e j), fun j => ⟨hb _, hsupp _, hsub _, hnonneg _⟩,
    isOpen_iUnion (fun j => hU (e j)), ?_, ?_⟩
  · intro x hxK
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs hxK)
    obtain ⟨his, hxi⟩ := Set.mem_iUnion.mp hi
    refine Set.mem_iUnion.mpr ⟨s.equivFin ⟨i, his⟩, ?_⟩
    simpa [e] using hxi
  · intro x hxN
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hxN
    obtain ⟨p, hp, hbp⟩ := hpos _ x hj
    exact ⟨j, p, hp, hbp⟩

/-- Second countability makes local chartwise almost-everywhere statements global. -/
theorem countable_chart_cover {H : Subgroup Group} (h : QuotientCharts H) :
    ∃ c : ℕ → Chart H, (⋃ n, Set.range (c n).chartMap) = Set.univ := by
  let : SecondCountableTopology (OrbitSpace H) := h.2.1
  let p : Upper := ⟨fun _ : Fin 3 => (1 : ℝ), by exact Real.zero_lt_one⟩
  let : Nonempty (Chart H) := ⟨(chart_cover h (project H p)).choose⟩
  obtain ⟨c, hc⟩ := isLindelof_univ.indexed_countable_subcover
    (fun c : Chart H => Set.range c.chartMap)
    (fun c => c.open_embedding.isOpen_range)
    (fun x _ => by
      obtain ⟨c, hx⟩ := chart_cover h x
      exact Set.mem_iUnion.mpr ⟨c, hx⟩)
  exact ⟨c, Set.eq_univ_of_univ_subset hc⟩

local instance orbitBorelSpace (H : Subgroup Group) : BorelSpace (OrbitSpace H) :=
  ⟨rfl⟩

theorem chart_volume_image {H : Subgroup Group} (d : VolumeFrame H)
    (c : Chart H) {s : Set c.domain} (hs : MeasurableSet s) :
    d.measure (c.chartMap '' s) = hyperbolicVolume (Subtype.val '' s) := by
  have hc : MeasurableEmbedding c.chartMap := c.open_embedding.measurableEmbedding
  have hv : MeasurableEmbedding (Subtype.val : c.domain → Coordinates) :=
    c.open_domain.isOpenEmbedding_subtypeVal.measurableEmbedding
  have hsub : c.chartMap '' s ⊆ Set.range c.chartMap := Set.image_subset_range _ _
  have heq := congrArg (fun μ : Measure (OrbitSpace H) => μ (c.chartMap '' s)) (d.local_volume c)
  rw [hc.map_apply, Set.preimage_image_eq _ hc.injective, Measure.comap_apply _ hv.injective
    (fun t ht => hv.measurableSet_image.mpr ht) _ hs,
    Measure.restrict_apply (hc.measurableSet_image.mpr hs), Set.inter_eq_left.mpr hsub] at heq
  exact heq.symm

/-- Transport a quotient almost-everywhere statement into any chart. -/
theorem chart_ae_of_ae {H : Subgroup Group} (d : VolumeFrame H) (c : Chart H)
    {P : OrbitSpace H → Prop} (hP : ∀ᵐ x ∂d.measure, P x) :
    ∀ᵐ p ∂(Measure.comap (Subtype.val : c.domain → Coordinates) hyperbolicVolume),
      P (c.chartMap p) := by
  have hc : Measurable c.chartMap := c.open_embedding.continuous.measurable
  apply Measure.tendsto_ae_map hc.aemeasurable
  rw [d.local_volume]
  exact ae_restrict_of_ae hP

private theorem hyperbolicVolume_compact_lt_top {K : Set Coordinates}
    (hK : IsCompact K) (hupper : K ⊆ upper) : hyperbolicVolume K < ⊤ := by
  let density (x : Coordinates) : ℝ := 1 / x 2 ^ 3
  have hd : ContinuousOn density K :=
    continuousOn_const.div ((continuous_apply 2).pow 3).continuousOn
      (fun p hp => pow_ne_zero _ (ne_of_gt (hupper hp)))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hd
  rw [hyperbolicVolume, withDensity_apply _ hK.isClosed.measurableSet,
    Measure.restrict_restrict hK.isClosed.measurableSet, Set.inter_eq_left.mpr hupper]
  calc
    (∫⁻ p, ENNReal.ofReal (density p) ∂volume.restrict K) ≤
        ∫⁻ _ : Coordinates, ENNReal.ofReal C ∂volume.restrict K := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) hK.isClosed.measurableSet] with p hp
      exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (by simpa only [← Real.norm_eq_abs] using hC p hp))
    _ < ⊤ := by
      rw [lintegral_const, Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

theorem volume_locallyFinite {H : Subgroup Group} (h : QuotientCharts H) (d : VolumeFrame H) :
    IsLocallyFiniteMeasure d.measure := by
  refine ⟨fun x => ?_⟩
  obtain ⟨c, p, rfl⟩ := chart_cover h x
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp c.open_domain p.val p.property
  have hclosed : Metric.closedBall p.val (r / 2) ⊆ c.domain :=
    (Metric.closedBall_subset_ball (by linarith)).trans hrsub
  let s := (Subtype.val : c.domain → Coordinates) ⁻¹' Metric.ball p.val (r / 2)
  have hs : IsOpen s := Metric.isOpen_ball.preimage continuous_subtype_val
  have himage : Subtype.val '' s ⊆ Metric.closedBall p.val (r / 2) := by
    rintro _ ⟨q, hq, rfl⟩
    exact Metric.ball_subset_closedBall hq
  refine ⟨c.chartMap '' s, (c.open_embedding.isOpenMap _ hs).mem_nhds
    ⟨p, Metric.mem_ball_self (by positivity), rfl⟩, ?_⟩
  rw [chart_volume_image d c hs.measurableSet]
  exact (measure_mono himage).trans_lt
    (hyperbolicVolume_compact_lt_top (isCompact_closedBall _ _) (hclosed.trans c.upper_domain))

theorem smoothTest_scalar_memLp {H : Subgroup Group} (h : QuotientCharts H)
    (d : VolumeFrame H) {u : OrbitSpace H → ℂ} (hu : SmoothTest u) :
    MemLp u 2 d.measure := by
  let : IsLocallyFiniteMeasure d.measure := volume_locallyFinite h d
  have hu' : Continuous u := by
    apply isQuotientMap_quot_mk.continuous_iff.mpr
    have hc := continuousOn_iff_continuous_domRestrict.mp hu.2.continuousOn
    convert hc using 1
    funext p
    simp [liftScalar, p.property]
  exact hu'.memLp_of_hasCompactSupport hu.1

private theorem integralAction_det (g : Group) : (g.val.map embedding).det = 1 := by
  change ((embedding.toRingHom.mapMatrix g.val).det) = 1
  rw [← embedding.toRingHom.map_det, g.property, map_one]

private theorem integralAction_mem_upper (g : Group) (p : Upper) :
    integralAction g p.val ∈ upper :=
  (Hyperbolic.Implementation.actionFormula _ _ (integralAction_det g) p.property).1

private def chartMeasure {H : Subgroup Group} (c : Chart H) : Measure (OrbitSpace H) :=
  Measure.map c.chartMap (Measure.comap Subtype.val hyperbolicVolume)

private def chartLiftSet {H : Subgroup Group} (c : Chart H)
    (s : Set (OrbitSpace H)) : Set Coordinates :=
  (Subtype.val : c.domain → Coordinates) '' (c.chartMap ⁻¹' s)

private theorem chartLiftSet_measurable {H : Subgroup Group} (c : Chart H)
    {s : Set (OrbitSpace H)} (hs : MeasurableSet s) :
    MeasurableSet (chartLiftSet c s) :=
  (MeasurableEmbedding.subtype_coe c.open_domain.measurableSet).measurableSet_image.mpr
    (c.open_embedding.continuous.measurable hs)

private theorem chartMeasure_apply {H : Subgroup Group} (c : Chart H)
    {s : Set (OrbitSpace H)} (_hs : MeasurableSet s) :
    chartMeasure c s = hyperbolicVolume (chartLiftSet c s) := by
  have he : MeasurableEmbedding c.chartMap := c.open_embedding.measurableEmbedding
  rw [chartMeasure, he.map_apply]
  exact comap_subtype_coe_apply c.open_domain.measurableSet _ _

open private act_mul act_one from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZQuotient
open private action_injOn action_measurable from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSpace

private theorem action_eq_unique {H : Subgroup Group} (hF : FreeAction H)
    (a b : H) (p : Upper) (he : integralAction a.val p.val = integralAction b.val p.val) :
    a = b := by
  have ht : integralAction (b.val⁻¹ * a.val) p.val = p.val := by
    rw [act_mul _ _ p.property, he, ← act_mul _ _ p.property, inv_mul_cancel, act_one p.property]
  have ha := hF _ (H.mul_mem (H.inv_mem b.property) a.property) _ ht
  apply Subtype.ext
  calc
    a.val = b.val * (b.val⁻¹ * a.val) := by group
    _ = b.val := by rw [ha, mul_one]

private theorem integralAction_volume_image (g : Group) {s : Set Coordinates}
    (hs : s ⊆ upper) (hi : MeasurableSet (integralAction g '' s)) :
    hyperbolicVolume (integralAction g '' s) = hyperbolicVolume s := by
  have he := Hyperbolic.Implementation.volumeInvariance _ (integralAction_det g)
  change Measure.map (integralAction g) hyperbolicVolume = hyperbolicVolume at he
  have hm : Measurable (integralAction g) := action_measurable _
  conv_lhs => rw [← he, Measure.map_apply hm hi]
  have heq :
      integralAction g ⁻¹' (integralAction g '' s) ∩ upper = s := by
    ext p
    constructor
    · rintro ⟨⟨q, hq, he⟩, hp⟩
      exact (action_injOn _ (integralAction_det g) (hs hq) hp he) ▸ hq
    · intro hp
      exact ⟨⟨p, hp, rfl⟩, hs hp⟩
  have hae : ∀ᵐ p ∂hyperbolicVolume, p ∈ upper :=
    withDensity_absolutelyContinuous _ _ (ae_restrict_mem isOpen_upper.measurableSet)
  apply measure_congr
  filter_upwards [hae] with p hp
  apply propext
  calc
    _ ↔ p ∈ integralAction g ⁻¹' (integralAction g '' s) ∩ upper :=
      (and_iff_left hp).symm
    _ ↔ _ := by rw [heq]

/-- The chart volumes agree on measurable subsets of a chart overlap. -/
private theorem chartMeasure_overlap {H : Subgroup Group} (hF : FreeAction H)
    (hQ : QuotientCharts H) (c c' : Chart H) {s : Set (OrbitSpace H)}
    (hs : MeasurableSet s) (hc : s ⊆ Set.range c.chartMap) (hc' : s ⊆ Set.range c'.chartMap) :
    chartMeasure c s = chartMeasure c' s := by
  classical
  have hI : Function.Injective (fun a : Integer => (a.re, a.im)) :=
    fun _ _ h => QuadraticAlgebra.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  let : Countable Integer := hI.countable
  let : Countable Group :=
    (show Function.Injective (fun (g : Group) (i j : Fin 2) => g.val i j) from
      fun _ _ h => Subtype.ext (Matrix.ext fun i j => congrFun (congrFun h i) j)).countable
  let : Countable H := inferInstance
  let V (a : H) :=
    c.chartMap '' {p : c.domain | integralAction a.val p.val ∈ c'.domain}
  have hV (a : H) : MeasurableSet (V a) :=
    c.open_embedding.measurableEmbedding.measurableSet_image.mpr
      ((action_measurable _).comp measurable_subtype_coe c'.open_domain.measurableSet)
  have hVdisj : Pairwise (Disjoint on V) := by
    intro a b hab
    refine Set.disjoint_left.mpr ?_
    rintro x ⟨p, hp, rfl⟩ ⟨q, hq, he⟩
    have hqp := c.open_embedding.injective he
    subst q
    let p' : c'.domain := ⟨integralAction a.val p.val, hp⟩
    let q' : c'.domain := ⟨integralAction b.val p.val, hq⟩
    have hpp : c.chartMap p = c'.chartMap p' := Quot.sound ⟨a.val, a.property, rfl⟩
    have hpq : c.chartMap p = c'.chartMap q' := Quot.sound ⟨b.val, b.property, rfl⟩
    exact hab (action_eq_unique hF a b ⟨p.val, c.upper_domain p.property⟩
      (congrArg Subtype.val (c'.open_embedding.injective (hpp.symm.trans hpq))))
  let W (a : H) := s ∩ V a
  have hW (a : H) : MeasurableSet (W a) := hs.inter (hV a)
  have hWdisj : Pairwise (Disjoint on W) :=
    hVdisj.mono fun _ _ h => h.mono Set.inter_subset_right Set.inter_subset_right
  have hu : (⋃ a, W a) = s := by
    refine Set.Subset.antisymm (Set.iUnion_subset fun _ => Set.inter_subset_left) ?_
    intro x hx
    obtain ⟨p, hp⟩ := hc hx
    obtain ⟨q, hq⟩ := hc' hx
    obtain ⟨a, ha, hap, _, _⟩ := hQ.2.2.2
      ⟨p.val, c.upper_domain p.property⟩ ⟨q.val, c'.upper_domain q.property⟩
      (hp.trans hq.symm)
    exact Set.mem_iUnion.mpr ⟨⟨a, ha⟩, hx, ⟨p, by change integralAction a p.val ∈ c'.domain; rw [show integralAction a p.val = q.val from hap]; exact q.property, hp⟩⟩
  rw [← hu, measure_iUnion hWdisj hW, measure_iUnion hWdisj hW]
  apply tsum_congr
  intro a
  rw [chartMeasure_apply c (hW a), chartMeasure_apply c' (hW a)]
  have hImage : integralAction a.val '' chartLiftSet c (W a) = chartLiftSet c' (W a) := by
    ext p
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      obtain ⟨q', hq', he⟩ := hq.2
      have heq := c.open_embedding.injective he
      subst q'
      let q'' : c'.domain := ⟨integralAction a.val q.val, hq'⟩
      have he' : c.chartMap q = c'.chartMap q'' := Quot.sound ⟨a.val, a.property, rfl⟩
      exact ⟨q'', by change c'.chartMap q'' ∈ W a; rwa [← he'], rfl⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨p, hp, he⟩ := hq.2
      let p' : c'.domain := ⟨integralAction a.val p.val, hp⟩
      have he' : c.chartMap p = c'.chartMap p' := Quot.sound ⟨a.val, a.property, rfl⟩
      have heq := c'.open_embedding.injective (he'.symm.trans he)
      exact ⟨p.val, ⟨p, by change c.chartMap p ∈ W a; rwa [he], rfl⟩, congrArg Subtype.val heq⟩
  rw [← hImage]
  exact (integralAction_volume_image a.val
    (by rintro _ ⟨q, _, rfl⟩; exact c.upper_domain q.property)
    (by rw [hImage]; exact chartLiftSet_measurable c' (hW a))).symm

/-- Glue the common hyperbolic density by a disjoint measurable chart cover. -/
theorem exists_quotient_volume {H : Subgroup Group} (hF : FreeAction H)
    (hQ : QuotientCharts H) : ∃ μ : Measure (OrbitSpace H),
      ∀ c : Chart H, chartMeasure c = μ.restrict (Set.range c.chartMap) := by
  classical
  obtain ⟨c, hc⟩ := countable_chart_cover hQ
  let U (n : ℕ) := Set.range (c n).chartMap
  let W := disjointed U
  have hU (n : ℕ) : MeasurableSet (U n) := (c n).open_embedding.isOpen_range.measurableSet
  have hW (n : ℕ) : MeasurableSet (W n) := MeasurableSet.disjointed hU _
  have hsub (n : ℕ) : W n ⊆ U n := disjointed_subset _ _
  let μ := Measure.sum (fun n => (chartMeasure (c n)).restrict (W n))
  refine ⟨μ, fun d => ?_⟩
  ext s hs
  let s' := s ∩ Set.range d.chartMap
  have hs' : MeasurableSet s' := hs.inter d.open_embedding.isOpen_range.measurableSet
  have he : chartMeasure d s = chartMeasure d s' := by
    rw [chartMeasure_apply d hs, chartMeasure_apply d hs']
    simp only [chartLiftSet, s', Set.preimage_inter, Set.preimage_range, Set.inter_univ]
  rw [he, Measure.restrict_apply hs]
  change chartMeasure d s' = μ s'
  rw [Measure.sum_apply _ hs']
  have hsplit : (⋃ n, s' ∩ W n) = s' := by
    rw [← Set.inter_iUnion, iUnion_disjointed, hc, Set.inter_univ]
  conv_lhs => rw [← hsplit, measure_iUnion
    ((disjoint_disjointed U).mono fun _ _ h => h.mono Set.inter_subset_right Set.inter_subset_right)
    (fun n => hs'.inter (hW n))]
  apply tsum_congr
  intro n
  rw [Measure.restrict_apply hs']
  exact chartMeasure_overlap hF hQ _ _ (hs'.inter (hW n))
    (Set.inter_subset_left.trans Set.inter_subset_right) (Set.inter_subset_right.trans (hsub n))

private def normalizedDerivative (a : Group) (p : Coordinates) (v : Coordinates) :
    Coordinates :=
  (p 2 / integralAction a p 2) • fderiv ℝ (integralAction a) p v

private def normalizedJacobian (a : Group) (p : Coordinates) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => normalizedDerivative a p (Pi.single j 1) i

private theorem normalizedJacobian_mulVec (a : Group) (p v : Coordinates) :
    (normalizedJacobian a p).mulVec v = normalizedDerivative a p v := by
  let D := (p 2 / integralAction a p 2) • fderiv ℝ (integralAction a) p
  have he (z : Coordinates) : (∑ j : Fin 3, z j • Pi.single j 1) = z := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  change _ = D v
  conv_rhs => rw [← he v, map_sum]
  ext i
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, map_smul, Pi.smul_apply,
    smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

private theorem normalizedJacobian_orthogonal (a : Group) (p : Upper) :
    (normalizedJacobian a p.val)ᵀ * normalizedJacobian a p.val = 1 := by
  ext i j
  let u : Coordinates := Pi.single i 1
  let v : Coordinates := Pi.single j 1
  have hm := (Hyperbolic.Implementation.metricInvariance _ _ (integralAction_det a)
    p.property).2 u v
  let q := integralAction a p.val
  have hq : q ∈ upper := integralAction_mem_upper a p
  have hp0 : p.val 2 ≠ 0 := ne_of_gt p.property
  have hq0 : q 2 ≠ 0 := ne_of_gt hq
  change (∑ k, (normalizedDerivative a p.val u) k *
    (normalizedDerivative a p.val v) k) = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j
  have huv : (∑ k, u k * v k) = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
    simp [u, v, Pi.single_apply, Matrix.one_apply, eq_comm]
  rw [← huv]
  simp only [normalizedDerivative, Pi.smul_apply, smul_eq_mul]
  simp only [metric] at hm
  change (∑ i, fderiv ℝ (integralAction a) p.val u i *
    fderiv ℝ (integralAction a) p.val v i) / q 2 ^ 2 =
      (∑ i, u i * v i) / p.val 2 ^ 2 at hm
  calc
    _ = (p.val 2 / q 2)^2 * ∑ i, fderiv ℝ (integralAction a) p.val u i *
        fderiv ℝ (integralAction a) p.val v i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by field_simp at hm ⊢; nlinarith only [hm]

private theorem normalizedDerivative_chain (a b : Group) (p : Upper) (v : Coordinates) :
    normalizedDerivative a (integralAction b p.val) (normalizedDerivative b p.val v) =
      normalizedDerivative (a * b) p.val v := by
  let q : Upper := ⟨integralAction b p.val, integralAction_mem_upper b p⟩
  have ha := (Hyperbolic.Implementation.metricInvariance _ _ (integralAction_det a)
    q.property).1.differentiableAt (by simp)
  have hb := (Hyperbolic.Implementation.metricInvariance _ _ (integralAction_det b)
    p.property).1.differentiableAt (by simp)
  have he : (integralAction a ∘ integralAction b) =ᶠ[𝓝 p.val] integralAction (a * b) := by
    filter_upwards [isOpen_upper.mem_nhds p.property] with r hr
    exact (act_mul _ _ hr).symm
  have hd := fderiv_comp p.val ha hb
  change fderiv ℝ (integralAction a ∘ integralAction b) p.val =
    (fderiv ℝ (integralAction a) (integralAction b p.val)).comp
      (fderiv ℝ (integralAction b) p.val) at hd
  rw [he.fderiv_eq] at hd
  simp only [normalizedDerivative, hd, act_mul _ _ p.property,
    ContinuousLinearMap.comp_apply, map_smul, smul_smul]
  congr 1
  have hq : integralAction b p.val 2 ≠ 0 := ne_of_gt q.property
  field_simp

private theorem normalizedJacobian_measurable (a : Group) (i j : Fin 3) :
    Measurable (fun p : Upper => normalizedJacobian a p.val i j) := by
  have h : ContDiffOn ℝ 1 (integralAction a) upper := by
    intro p hp
    exact ((Hyperbolic.Implementation.metricInvariance _ _ (integralAction_det a)
      hp).1.of_le (by simp)).contDiffWithinAt
  have hf := h.continuousOn_fderiv_of_isOpen isOpen_upper le_rfl
  have h₁ : Continuous (fun p : Upper => integralAction a p.val) :=
    continuousOn_iff_continuous_domRestrict.mp h.continuousOn
  have h₂ : Continuous (fun p : Upper => fderiv ℝ (integralAction a) p.val) :=
    continuousOn_iff_continuous_domRestrict.mp hf
  change Measurable (fun p : Upper => (p.val 2 / integralAction a p.val 2) *
    fderiv ℝ (integralAction a) p.val (Pi.single j 1) i)
  exact (((continuous_apply 2).comp continuous_subtype_val).measurable.div
    ((continuous_apply 2).comp h₁).measurable).mul
    ((continuous_apply i).comp (h₂.clm_apply continuous_const)).measurable

/-- Choose one lift per orbit from a countable chart cover. Its transition
from any other lift is the normalized derivative of the unique transporter. -/
theorem volume_frame : volumeFrameStatement := by
  classical
  intro H m geom
  have hF := geom.1
  have hQ := geom.2.2.1
  obtain ⟨μ, hμ⟩ := exists_quotient_volume hF hQ
  obtain ⟨c, hc⟩ := countable_chart_cover hQ
  let U (n : ℕ) := Set.range (c n).chartMap
  let W := disjointed U
  have hWunion : (⋃ n, W n) = Set.univ := (iUnion_disjointed (f := U)).trans hc
  have hWmeas (n : ℕ) : MeasurableSet (W n) :=
    MeasurableSet.disjointed (fun i => (c i).open_embedding.isOpen_range.measurableSet) n
  have hWsub (n : ℕ) : W n ⊆ U n := disjointed_subset U n
  have projMeas : Measurable (project H) :=
    isQuotientMap_quot_mk.continuous.measurable
  have hI : Function.Injective (fun a : Integer => (a.re, a.im)) :=
    fun _ _ h => QuadraticAlgebra.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  let : Countable Integer := hI.countable
  let : Countable Group :=
    (show Function.Injective (fun (g : Group) (i j : Fin 2) => g.val i j) from
      fun _ _ h => Subtype.ext (Matrix.ext fun i j => congrFun (congrFun h i) j)).countable
  let : Countable H := inferInstance
  let D (na : ℕ × H) : Set Upper :=
    {p | project H p ∈ W na.1 ∧ integralAction na.2.val p.val ∈ (c na.1).domain}
  have hDmeas (na : ℕ × H) : MeasurableSet (D na) :=
    (projMeas (hWmeas na.1)).inter
      (((show Measurable (integralAction na.2.val) from action_measurable _).comp
        measurable_subtype_coe) (c na.1).open_domain.measurableSet)
  have htarget (p : Upper) (na : ℕ × H) (hp : p ∈ D na) :
      ∃ q : (c na.1).domain, q.val = integralAction na.2.val p.val ∧
        project H p = (c na.1).chartMap q :=
    ⟨⟨_, hp.2⟩, rfl, Quot.sound ⟨na.2.val, na.2.property, rfl⟩⟩
  have hex (p : Upper) : ∃ na, p ∈ D na := by
    have hp : project H p ∈ ⋃ n, W n := by rw [hWunion]; trivial
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hp
    obtain ⟨q, hq⟩ := hWsub n hn
    obtain ⟨a, ha, he, _, _⟩ := hQ.2.2.2 p ⟨q.val, (c n).upper_domain q.property⟩ hq.symm
    exact ⟨(n, ⟨a, ha⟩), hn, by change integralAction a p.val ∈ (c n).domain; rw [show integralAction a p.val = q.val from he]; exact q.property⟩
  choose select hselect using hex
  have hn_eq (p q : Upper) (hpq : project H p = project H q)
      (na nb : ℕ × H) (hp : p ∈ D na) (hq : q ∈ D nb) : na.1 = nb.1 := by
    by_contra hne
    exact Set.disjoint_left.mp (disjoint_disjointed U hne) hp.1 (hpq ▸ hq.1)
  have hselect_eq (p : Upper) (na : ℕ × H) (hp : p ∈ D na) : select p = na := by
    rcases hs : select p with ⟨n, a⟩
    rcases na with ⟨k, b⟩
    have h := hs ▸ hselect p
    have hk : n = k := hn_eq p p rfl _ _ h hp
    subst k
    obtain ⟨qa, hqa, hpa⟩ := htarget p _ h
    obtain ⟨qb, hqb, hpb⟩ := htarget p _ hp
    have hqq := (c n).open_embedding.injective (hpa.symm.trans hpb)
    have hab : a = b := action_eq_unique hF a b p
      (hqa.symm.trans ((congrArg Subtype.val hqq).trans hqb))
    exact Prod.ext rfl hab
  let F (p : Upper) := normalizedJacobian (select p).2.val p.val
  refine ⟨⟨μ, hμ, F, ?_, fun p => normalizedJacobian_orthogonal _ p, ?_⟩⟩
  · intro i j s hs
    have he : (fun p => F p i j) ⁻¹' s =
        ⋃ na : ℕ × H, D na ∩
          (fun p : Upper => normalizedJacobian na.2.val p.val i j) ⁻¹' s := by
      ext p
      constructor
      · intro hp
        exact Set.mem_iUnion.mpr ⟨select p, hselect p, hp⟩
      · intro hp
        obtain ⟨na, ha, hp⟩ := Set.mem_iUnion.mp hp
        simpa only [F, Set.mem_preimage, hselect_eq p na ha] using hp
    rw [he]
    exact MeasurableSet.iUnion fun na =>
      (hDmeas na).inter (normalizedJacobian_measurable na.2.val i j hs)
  · intro a ha p q hpq v
    have he : project H p = project H q := Quot.sound ⟨a, ha, hpq⟩
    have hn := hn_eq p q he _ _ (hselect p) (hselect q)
    obtain ⟨rp, hrp, hpr⟩ := htarget p _ (hselect p)
    obtain ⟨rq, hrq, hqr⟩ := htarget q _ (hselect q)
    have hcoord : rp.val = rq.val := by
      generalize hs : select p = P at hn rp hpr ⊢
      generalize hs' : select q = Q at hn rq hqr ⊢
      obtain ⟨n, b⟩ := P
      obtain ⟨k, b'⟩ := Q
      change n = k at hn
      subst k
      exact congrArg Subtype.val ((c n).open_embedding.injective
        (hpr.symm.trans (he.trans hqr)))
    have heq : (select p).2.val = (select q).2.val * a := by
      apply congrArg Subtype.val (action_eq_unique hF (select p).2
        ((select q).2 * ⟨a, ha⟩) p ?_)
      change integralAction (select p).2.val p.val =
        integralAction ((select q).2.val * a) p.val
      rw [act_mul _ _ p.property, hpq, ← hrp, ← hrq]
      exact hcoord
    change (normalizedJacobian (select q).2.val q.val).mulVec _ =
      (normalizedJacobian (select p).2.val p.val).mulVec v
    rw [normalizedJacobian_mulVec, normalizedJacobian_mulVec, heq, ← normalizedDerivative_chain]
    simp only [normalizedDerivative, hpq]

private theorem smoothGradient_component {H : Subgroup Group} (d : VolumeFrame H)
    (u : OrbitSpace H → ℂ) (p : Upper) (i : Fin 3) :
    smoothGradient d u p i =
      fderiv ℝ (liftScalar u) p.val (p.val 2 • d.frame p i) := by
  let D := fderiv ℝ (liftScalar u) p.val
  change (∑ j : Fin 3, (d.frame p i j : ℂ) *
    (p.val 2 : ℂ) * D (Pi.single j 1)) = D (p.val 2 • d.frame p i)
  have hexpand (v : Coordinates) : (∑ j : Fin 3, v j • Pi.single j 1) = v := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [← hexpand (p.val 2 • d.frame p i)]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul]
  ring

private theorem frame_mulVec_row {H : Subgroup Group} (d : VolumeFrame H)
    (p : Upper) (i : Fin 3) :
    (d.frame p).mulVec (d.frame p i) = Pi.single i 1 := by
  have h := (mul_eq_one_comm.mp (d.orthogonal p))
  have hrow : d.frame p i = (d.frame p)ᵀ.mulVec (Pi.single i 1) := by
    simp
    rfl
  conv_lhs => arg 2; rw [hrow]
  rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

/-- The framed gradient of a smooth quotient function is constant on orbits. -/
theorem smoothGradient_respects_orbits {H : Subgroup Group} (d : VolumeFrame H)
    {u : OrbitSpace H → ℂ} (hu : SmoothTest u) {p q : Upper}
    (hpq : OrbitRelation H p q) :
    smoothGradient d u p = smoothGradient d u q := by
  obtain ⟨h, hh, hq⟩ := hpq
  have hdiff (r : Upper) : DifferentiableAt ℝ (liftScalar u) r.val :=
    ((hu.2.contDiffAt (isOpen_upper.mem_nhds r.property)).differentiableAt (by simp))
  have hact : DifferentiableAt ℝ (integralAction h) p.val := by
    have hA : ContDiffAt ℝ ⊤ (integralAction h) p.val :=
      (Hyperbolic.Implementation.metricInvariance _ _ (integralAction_det h) p.property).1
    exact hA.differentiableAt (by simp)
  have hloc : (liftScalar u ∘ integralAction h) =ᶠ[𝓝 p.val] liftScalar u := by
    filter_upwards [isOpen_upper.mem_nhds p.property] with x hx
    have hax : integralAction h x ∈ upper := integralAction_mem_upper h ⟨x, hx⟩
    have heq : project H ⟨x, hx⟩ = project H ⟨integralAction h x, hax⟩ :=
      Quot.sound ⟨h, hh, rfl⟩
    simp [liftScalar, hx, hax, heq]
  have hchain : (fderiv ℝ (liftScalar u) q.val).comp
      (fderiv ℝ (integralAction h) p.val) = fderiv ℝ (liftScalar u) p.val := by
    have hqdiff : DifferentiableAt ℝ (liftScalar u) (integralAction h p.val) := hq ▸ hdiff q
    have hcalc := fderiv_comp p.val hqdiff hact
    rw [hq, hloc.fderiv_eq] at hcalc
    exact hcalc.symm
  apply PiLp.ext
  intro i
  rw [smoothGradient_component, smoothGradient_component]
  let D := fderiv ℝ (integralAction h) p.val
  have hD : (d.frame q).mulVec ((p.val 2 / q.val 2) • D (d.frame p i)) =
      (d.frame q).mulVec (d.frame q i) := by
    rw [d.transition h hh p q hq, frame_mulVec_row, frame_mulVec_row]
  have hvec : (p.val 2 / q.val 2) • D (d.frame p i) = d.frame q i := by
    have := congrArg (d.frame q)ᵀ.mulVec hD
    simpa only [Matrix.mulVec_mulVec, d.orthogonal, Matrix.one_mulVec] using this
  have hpqscale : D (p.val 2 • d.frame p i) = q.val 2 • d.frame q i := by
    rw [map_smul, ← hvec, smul_smul, mul_div_cancel₀ _ (ne_of_gt q.property)]
  rw [← hchain, ContinuousLinearMap.comp_apply]
  exact congrArg (fderiv ℝ (liftScalar u) q.val) hpqscale

private theorem measurable_of_chartwise {H : Subgroup Group} {E : Type*} [MeasurableSpace E]
    (h : QuotientCharts H) {f : OrbitSpace H → E}
    (hf : ∀ c : Chart H, Measurable (f ∘ c.chartMap)) : Measurable f := by
  obtain ⟨c, hc⟩ := countable_chart_cover h
  intro s hs
  have heq : f ⁻¹' s = ⋃ n, (c n).chartMap '' ((f ∘ (c n).chartMap) ⁻¹' s) := by
    ext x
    constructor
    · intro hx
      have hcx : x ∈ ⋃ n, Set.range (c n).chartMap := by rw [hc]; trivial
      obtain ⟨n, y, rfl⟩ := Set.mem_iUnion.mp hcx
      exact Set.mem_iUnion.mpr ⟨n, y, hx, rfl⟩
    · intro hx
      obtain ⟨n, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
      exact hy
  rw [heq]
  exact MeasurableSet.iUnion fun n =>
    (c n).open_embedding.measurableEmbedding.measurableSet_image.mpr (hf (c n) hs)

private theorem sum_sq_mulVec {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ * A = 1)
    (v : Coordinates) : ∑ i, (A.mulVec v i) ^ 2 = ∑ i, (v i) ^ 2 := by
  simp only [pow_two]
  change A.mulVec v ⬝ᵥ A.mulVec v = v ⬝ᵥ v
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hA,
    Matrix.one_mulVec]

private theorem framed_norm_sq {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ * A = 1)
    (v : Fin 3 → ℂ) :
    ‖(WithLp.toLp 2 (fun i => ∑ j, (A i j : ℂ) * v j) : Gradient)‖ ^ 2 =
      ∑ i, ‖v i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  change (∑ i, ‖∑ j, (A i j : ℂ) * v j‖ ^ 2) = ∑ i, ‖v i‖ ^ 2
  simp only [Complex.sq_norm, Complex.normSq_apply, ← Complex.reCLM_apply,
    ← Complex.imCLM_apply, map_sum, Finset.sum_add_distrib]
  simp only [Complex.reCLM_apply, Complex.imCLM_apply, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  simpa only [Matrix.mulVec, dotProduct, pow_two] using
    congrArg₂ (· + ·) (sum_sq_mulVec hA (fun i => (v i).re))
      (sum_sq_mulVec hA (fun i => (v i).im))

private theorem smoothGradient_norm_sq {H : Subgroup Group} (d : VolumeFrame H)
    (u : OrbitSpace H → ℂ) (p : Upper) :
    ‖smoothGradient d u p‖ ^ 2 =
      ∑ i : Fin 3, ‖(p.val 2 : ℂ) * partialDerivative i (liftScalar u) p.val‖ ^ 2 := by
  simp only [smoothGradient, mul_assoc]
  exact framed_norm_sq (d.orthogonal p) _

theorem smooth_graph : smoothGraphStatement := by
  classical
  intro H m h d u hu
  have charts := h.2.2.1
  let : T2Space (OrbitSpace H) := charts.1
  let g : OrbitSpace H → Gradient :=
    Quot.lift (smoothGradient d u) (fun _ _ hpq => smoothGradient_respects_orbits d hu hpq)
  have hgEq (p : Upper) : g (project H p) = smoothGradient d u p := rfl
  have hpart (i : Fin 3) :
      Continuous (fun p : Upper => partialDerivative i (liftScalar u) p.val) := by
    have hp : ContinuousOn (partialDerivative i (liftScalar u)) upper :=
      (hu.2.continuousOn_fderiv_of_isOpen isOpen_upper (by simp)).clm_apply
        continuousOn_const
    exact continuousOn_iff_continuous_domRestrict.mp hp
  have hy : Continuous (fun p : Upper => (p.val 2 : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_apply 2).comp continuous_subtype_val)
  have hgChartFun : Measurable (fun p : Upper => smoothGradient d u p) := by
    unfold smoothGradient
    apply (PiLp.continuous_toLp 2 _).measurable.comp
    apply Measurable.of_eval
    intro i
    exact Finset.measurable_sum _ fun j _ =>
      ((Complex.continuous_ofReal.measurable.comp (d.measurable_frame i j)).mul
        hy.measurable).mul (hpart j).measurable
  have hgm : Measurable g := by
    apply measurable_of_chartwise charts
    intro c
    let j (p : c.domain) : Upper := ⟨p.val, c.upper_domain p.property⟩
    have hj : Continuous j := continuous_subtype_val.subtype_mk _
    exact hgChartFun.comp hj.measurable
  have hnormsq : Continuous (fun x => ‖g x‖ ^ 2) := by
    apply isQuotientMap_quot_mk.continuous_iff.mpr
    change Continuous (fun p : Upper => ‖g (project H p)‖ ^ 2)
    simp_rw [hgEq, smoothGradient_norm_sq]
    exact continuous_finsetSum _ fun i _ => ((hy.mul (hpart i)).norm).pow 2
  have hnorm : Continuous (fun x => ‖g x‖) := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using hnormsq.sqrt
  have hgzero (x : OrbitSpace H) (hx : x ∉ tsupport u) : g x = 0 := by
    obtain ⟨p, rfl⟩ := Quot.exists_rep x
    let U : Set Upper := project H ⁻¹' (tsupport u)ᶜ
    have hU : IsOpen U := isClosed_closure.isOpen_compl.preimage continuous_quot_mk
    have hpU : p.val ∈ (Subtype.val : Upper → Coordinates) '' U := ⟨p, hx, rfl⟩
    have hu0 : liftScalar u =ᶠ[𝓝 p.val] (fun _ => 0) := by
      filter_upwards [((isOpen_upper.isOpenMap_subtype_val _ hU).mem_nhds hpU)] with y hy
      obtain ⟨q, hq, rfl⟩ := hy
      simp [liftScalar, q.property, image_eq_zero_of_notMem_tsupport hq]
    rw [hgEq]
    apply PiLp.ext
    intro i
    rw [smoothGradient_component, hu0.fderiv_eq]
    simp
  have hsupp : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact hu.1
    intro x hx
    by_contra hxu
    exact hx (hgzero x hxu)
  obtain ⟨C, hC⟩ := hu.1.exists_bound_of_continuousOn hnorm.continuousOn
  let : IsLocallyFiniteMeasure d.measure := volume_locallyFinite charts d
  refine ⟨g, smoothTest_scalar_memLp charts d hu,
    hsupp.memLp_of_bound hgm.aestronglyMeasurable (max C 0) ?_, hgEq⟩
  filter_upwards with x
  by_cases hx : x ∈ tsupport u
  · exact (Real.norm_of_nonneg (norm_nonneg (g x)) ▸ hC x hx).trans (le_max_left _ _)
  · rw [hgzero x hx, norm_zero]
    exact le_max_right _ _

/-- Undoing the frame recovers the usual partial derivative for a smooth test. -/
theorem smoothGradient_coordinate_partial {H : Subgroup Group}
    (d : VolumeFrame H) (u : OrbitSpace H → ℂ) (p : Upper) (i : Fin 3) :
    (∑ j : Fin 3, (d.frame p j i : ℂ) * smoothGradient d u p j) / (p.val 2 : ℂ) =
      partialDerivative i (liftScalar u) p.val := by
  let A : Matrix (Fin 3) (Fin 3) ℂ := (d.frame p).map Complex.ofReal
  let z (j : Fin 3) := (p.val 2 : ℂ) * partialDerivative j (liftScalar u) p.val
  have hA : Aᵀ * A = 1 := by
    have h := congrArg (Complex.ofRealHom.mapMatrix) (d.orthogonal p)
    change ((d.frame p)ᵀ.map Complex.ofReal) * A = 1
    have hh : ((d.frame p)ᵀ.map (Complex.ofRealHom : ℝ → ℂ)) *
        (d.frame p).map (Complex.ofRealHom : ℝ → ℂ) = 1 := by
      simpa using h
    exact hh
  have hcoord (j : Fin 3) : smoothGradient d u p j = A.mulVec z j := by
    change (∑ k : Fin 3, (d.frame p j k : ℂ) * (p.val 2 : ℂ) *
      partialDerivative k (liftScalar u) p.val) = ∑ k, (d.frame p j k : ℂ) * z k
    simp [z, mul_assoc]
  simp_rw [hcoord]
  change (Aᵀ.mulVec (A.mulVec z)) i / (p.val 2 : ℂ) = _
  rw [Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]
  dsimp [z]
  have hp : (p.val 2 : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt p.property
  field_simp

/-- Smooth ambient tests with compact support inside an open coordinate region
span a dense subspace of its Euclidean squared-integral space. -/
theorem chartTest_dense_span (U : Set Coordinates) (hU : IsOpen U) :
    (Submodule.span ℂ {u : Lp ℂ 2 (volume.restrict U) |
      ∃ (φ : Coordinates → ℂ) (hφ : MemLp φ 2 (volume.restrict U)),
        ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U ∧
          u = hφ.toLp φ}).topologicalClosure = ⊤ := by
  let V := Submodule.span ℂ {u : Lp ℂ 2 (volume.restrict U) |
    ∃ (φ : Coordinates → ℂ) (hφ : MemLp φ 2 (volume.restrict U)),
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U ∧ u = hφ.toLp φ}
  change V.topologicalClosure = ⊤
  apply Submodule.orthogonal_eq_bot_iff.mp
  rw [Submodule.orthogonal_closure, Submodule.eq_bot_iff]
  intro f hf
  have hloc := locallyIntegrableOn_of_locallyIntegrable_restrict
    ((Lp.memLp f).locallyIntegrable (by norm_num))
  have hzero : ∀ᵐ p ∂(volume : Measure Coordinates), p ∈ U → f p = 0 := by
    apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
    intro φ hφ hc hs
    let ψ : Coordinates → ℂ := fun p => (φ p : ℂ)
    have hp : ContDiff ℝ ∞ ψ :=
      Complex.ofRealCLM.contDiff.comp hφ
    have hsup : tsupport ψ ⊆ tsupport φ := by
      apply closure_mono
      intro p hp h
      exact hp (by simp [ψ, h])
    have hcomp : HasCompactSupport ψ := hc.of_isClosed_subset (isClosed_tsupport _) hsup
    have hmem : MemLp ψ 2 (volume.restrict U) :=
      hp.continuous.memLp_of_hasCompactSupport hcomp
    have hin : hmem.toLp ψ ∈ V :=
      Submodule.subset_span ⟨ψ, hmem, hp, hcomp, hsup.trans hs, rfl⟩
    have h := V.inner_right_of_mem_orthogonal hin hf
    rw [MeasureTheory.L2.inner_def] at h
    have he :
        (∫ p, ⟪hmem.toLp ψ p, f p⟫_ℂ ∂volume.restrict U) =
          ∫ p in U, φ p • f p := by
      apply integral_congr_ae
      filter_upwards [hmem.coeFn_toLp] with p hp
      simp [hp, ψ, Complex.real_smul, mul_comm]
    rw [he] at h
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := U) (fun p hp => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hp (hs h)), zero_smul])]
    exact h
  apply Lp.ext
  filter_upwards [(ae_restrict_iff' hU.measurableSet).2 hzero,
    Lp.coeFn_zero ℂ 2 (volume.restrict U)] with p hp hp'
  exact hp.trans hp'.symm

open private product_integrable partial_smooth from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSpace

/-- Coordinate integration by parts for every smooth test supported inside the chart. -/
theorem smooth_chart_integration_by_parts {H : Subgroup Group}
    (c : Chart H) (i : Fin 3) {u : OrbitSpace H → ℂ} (hu : SmoothTest u)
    {φ : Coordinates → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ c.domain) :
    (∫ p in c.domain, partialDerivative i (liftScalar u) p * star (φ p)) =
      -(∫ p in c.domain, liftScalar u p * star (partialDerivative i φ p)) := by
  let k := fun p => Complex.conjCLE (φ p)
  have hk : ContDiff ℝ ∞ k :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.comp hφ
  have hks : tsupport k ⊆ tsupport φ := by
    apply closure_mono
    intro p hp
    exact fun he => hp (by simp [k, he])
  have hkc : HasCompactSupport k := hc.of_isClosed_subset (isClosed_tsupport _) hks
  have hdks : tsupport (partialDerivative i k) ⊆ tsupport k :=
    tsupport_fderiv_apply_subset ℝ _
  have hfu : ContDiffOn ℝ 1 (liftScalar u) upper := hu.2.of_le (by simp)
  have hfk : ContDiff ℝ 1 k := hk.of_le (by simp)
  have hu' : ContinuousOn (partialDerivative i (liftScalar u)) upper :=
    fun p hp => (partial_smooth (n := 0) i
      ((hfu p hp).contDiffAt (isOpen_upper.mem_nhds hp))).continuousAt.continuousWithinAt
  have hk' : ContinuousOn (partialDerivative i k) upper :=
    fun p _ => (partial_smooth (n := 0) i
      hfk.contDiffAt).continuousAt.continuousWithinAt
  have hl := product_integrable hkc (hks.trans (hs.trans c.upper_domain))
    hu' hfk.continuous.continuousOn
  have hr := product_integrable (hkc.fderiv_apply ℝ (Pi.single i 1))
    (hdks.trans (hks.trans (hs.trans c.upper_domain))) hfu.continuousOn hk'
  have hm := product_integrable hkc (hks.trans (hs.trans c.upper_domain))
    hfu.continuousOn hfk.continuous.continuousOn
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hl hr hm
    (fun p hp => ((hfu p (c.upper_domain (hs (hks hp)))).contDiffAt
      (isOpen_upper.mem_nhds (c.upper_domain (hs (hks hp))))).differentiableAt (by simp))
    (fun _ _ => hfk.differentiable (by simp) _)
  change (∫ p, liftScalar u p * partialDerivative i k p) =
    -(∫ p, partialDerivative i (liftScalar u) p * k p) at h
  have hd (p : Coordinates) : partialDerivative i k p = star (partialDerivative i φ p) := by
    have hh := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp p
      ((hφ.differentiable (by simp) p).hasFDerivAt)
    exact congrArg (fun D : Coordinates →L[ℝ] ℂ => D (Pi.single i 1)) hh.fderiv
  simp_rw [← hd]
  change (∫ p in c.domain, partialDerivative i (liftScalar u) p * k p) =
    -(∫ p in c.domain, liftScalar u p * partialDerivative i k p)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun p hp => mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport
        (fun hpk => hp (hs (hks hpk))))),
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun p hp => mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport
        (fun hpk => hp (hs (hks (hdks hpk))))))]
  simpa using congrArg Neg.neg h.symm

private theorem chart_ae_hyperbolic_iff {H : Subgroup Group} (c : Chart H)
    {P : Coordinates → Prop} :
    (∀ᵐ p ∂hyperbolicVolume.restrict c.domain, P p) ↔
      ∀ᵐ p ∂(volume : Measure Coordinates).restrict c.domain, P p := by
  let ρ := fun p : Coordinates => ENNReal.ofReal (1 / p 2 ^ 3)
  have hρ : Measurable ρ := by dsimp [ρ]; fun_prop
  rw [hyperbolicVolume, restrict_withDensity c.open_domain.measurableSet,
    Measure.restrict_restrict c.open_domain.measurableSet,
    Set.inter_eq_left.mpr c.upper_domain, ae_withDensity_iff hρ]
  constructor
  · intro h
    filter_upwards [h, ae_restrict_mem (μ := volume) c.open_domain.measurableSet] with p hp hd
    exact hp (ENNReal.ofReal_pos.mpr (one_div_pos.mpr (pow_pos (c.upper_domain hd) _))).ne'
  · intro h
    exact h.mono fun p hp _ => hp

/-- Pull quotient almost-everywhere identities back to Lebesgue measure on a chart. -/
theorem chart_ae_euclidean_of_ae {H : Subgroup Group} (d : VolumeFrame H)
    (c : Chart H) {P : Coordinates → Prop}
    (h : ∀ᵐ x ∂d.measure, ∀ p : c.domain, c.chartMap p = x → P p.val) :
    ∀ᵐ p ∂(volume : Measure Coordinates).restrict c.domain, P p := by
  apply (chart_ae_hyperbolic_iff c).1
  apply (ae_restrict_iff_subtype c.open_domain.measurableSet).2
  exact (chart_ae_of_ae d c h).mono fun p hp => hp p rfl

private theorem chart_pairing {H : Subgroup Group} (d : VolumeFrame H) (c : Chart H)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (k : Coordinates → E) (g : Lp E 2 d.measure) :
    let K : OrbitSpace H → E :=
      Function.extend c.chartMap (fun p : c.domain => (p.val 2 ^ 3) • k p.val) 0
    let f : Coordinates → ℂ := by
      classical
      exact fun p => if hp : p ∈ upper then ⟪k p, g (project H ⟨p, hp⟩)⟫_ℂ else 0
    ((∫ x, ⟪K x, g x⟫_ℂ ∂d.measure) = ∫ p in c.domain, f p) ∧
      (Integrable (fun x => ⟪K x, g x⟫_ℂ) d.measure → IntegrableOn f c.domain) := by
  classical
  let K : OrbitSpace H → E :=
    Function.extend c.chartMap (fun p : c.domain => (p.val 2 ^ 3) • k p.val) 0
  let J (p : Coordinates) : ℂ :=
    if hp : p ∈ upper then ⟪(p 2 ^ 3) • k p, g (project H ⟨p, hp⟩)⟫_ℂ else 0
  let f (p : Coordinates) : ℂ :=
    if hp : p ∈ upper then ⟪k p, g (project H ⟨p, hp⟩)⟫_ℂ else 0
  let ρ (p : Coordinates) := ENNReal.ofReal (1 / p 2 ^ 3)
  have hρ : Measurable ρ := by dsimp [ρ]; fun_prop
  have hρtop : ∀ᵐ p ∂(volume : Measure Coordinates).restrict c.domain, ρ p < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have h_density : (fun p => (ρ p).toReal • J p) =ᵐ[(volume : Measure Coordinates).restrict c.domain] f := by
    filter_upwards [ae_restrict_mem (μ := volume) c.open_domain.measurableSet] with p hp
    have hy : 0 < p 2 := c.upper_domain hp
    simp only [ρ, J, f, dite_eq_left (c.upper_domain hp),
      ENNReal.toReal_ofReal (le_of_lt (one_div_pos.mpr (pow_pos hy _)))]
    have he : (p 2 ^ 3) • k p = ((p 2 ^ 3 : ℝ) : ℂ) • k p :=
      (algebraMap_smul ℂ (p 2 ^ 3) (k p)).symm
    rw [he, inner_smul_left]
    change (1 / p 2 ^ 3) •
      (star ((p 2 ^ 3 : ℝ) : ℂ) * ⟪k p, g (project H ⟨p, hy⟩)⟫_ℂ) = _
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.real_smul,
      smul_smul, one_div_mul_cancel (pow_ne_zero _ hy.ne'), one_smul]
  have hC : MeasurableEmbedding c.chartMap := c.open_embedding.measurableEmbedding
  have hC' : MeasurePreserving c.chartMap _ (d.measure.restrict (Set.range c.chartMap)) :=
    ⟨hC.measurable, d.local_volume c⟩
  have hpoint (p : c.domain) : ⟪K (c.chartMap p), g (c.chartMap p)⟫_ℂ = J p.val := by
    dsimp [K, J]
    rw [hC.injective.extend_apply, dite_eq_left (c.upper_domain p.property)]
    rfl
  constructor
  · change (∫ x, ⟪K x, g x⟫_ℂ ∂d.measure) = ∫ p in c.domain, f p
    calc
      _ = ∫ x in Set.range c.chartMap, ⟪K x, g x⟫_ℂ ∂d.measure := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        rw [show K x = 0 from Function.extend_apply' _ _ _ hx, inner_zero_left]
      _ = ∫ p : c.domain, J p.val ∂(Measure.comap Subtype.val hyperbolicVolume) := by
        rw [← hC'.integral_comp hC]
        exact integral_congr_ae (ae_of_all _ hpoint)
      _ = ∫ p in c.domain, J p ∂hyperbolicVolume :=
        integral_subtype_comap c.open_domain.measurableSet _
      _ = _ := by
        unfold hyperbolicVolume
        rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hρ
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) J c.open_domain.measurableSet,
          Measure.restrict_restrict c.open_domain.measurableSet,
          Set.inter_eq_left.mpr c.upper_domain]
        exact integral_congr_ae h_density
  · intro hK
    have hsub := (hC'.integrable_comp_emb hC).2 hK.integrableOn
    have hsub' : Integrable (fun p : c.domain => J p.val)
        (Measure.comap Subtype.val hyperbolicVolume) :=
      (integrable_congr (ae_of_all _ hpoint)).mp hsub
    have hJ : IntegrableOn J c.domain hyperbolicVolume := by
      unfold IntegrableOn
      rw [← map_comap_subtype_coe c.open_domain.measurableSet]
      exact (MeasurableEmbedding.subtype_coe c.open_domain.measurableSet).integrable_map_iff.mpr hsub'
    unfold IntegrableOn hyperbolicVolume at hJ
    rw [restrict_withDensity c.open_domain.measurableSet,
      Measure.restrict_restrict c.open_domain.measurableSet,
      Set.inter_eq_left.mpr c.upper_domain] at hJ
    exact ((integrable_withDensity_iff_integrable_smul' hρ hρtop).mp hJ).congr h_density

private theorem chart_pairing_continuous {H : Subgroup Group} (h : QuotientCharts H)
    (d : VolumeFrame H) (c : Chart H)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (k : Coordinates → E) (hk : Measurable (fun p : c.domain => k p.val))
    {S : Set Coordinates} (hS : IsCompact S) (hSc : S ⊆ c.domain)
    (hkS : ∀ p ∉ S, k p = 0)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ p : c.domain, ‖(p.val 2 ^ 3) • k p.val‖ ≤ C) :
    let f : Lp E 2 d.measure → Coordinates → ℂ := by
      classical
      exact fun g p => if hp : p ∈ upper then ⟪k p, g (project H ⟨p, hp⟩)⟫_ℂ else 0
    Continuous (fun g => ∫ p in c.domain, f g p) ∧
      ∀ g, IntegrableOn (f g) c.domain := by
  classical
  let : T2Space (OrbitSpace H) := h.1
  let : IsLocallyFiniteMeasure d.measure := volume_locallyFinite h d
  let K : OrbitSpace H → E :=
    Function.extend c.chartMap (fun p : c.domain => (p.val 2 ^ 3) • k p.val) 0
  let S' := c.chartMap '' ((Subtype.val : c.domain → Coordinates) ⁻¹' S)
  have hS' : IsCompact S' := ((Topology.IsEmbedding.subtypeVal.isCompact_iff).2
    (by rwa [Set.image_preimage_eq_inter_range, Subtype.range_coe, Set.inter_eq_left.mpr hSc])).image
      c.open_embedding.continuous
  have cInj : Function.Injective c.chartMap := c.open_embedding.injective
  have hKm : Measurable K := c.open_embedding.measurableEmbedding.measurable_extend
    (((continuous_apply 2).comp continuous_subtype_val).measurable.pow_const 3 |>.smul hk)
    measurable_const
  have hKz (x : OrbitSpace H) (hx : x ∉ S') : K x = 0 := by
    by_cases hmem : x ∈ Set.range c.chartMap
    · obtain ⟨p, rfl⟩ := hmem
      dsimp [K]
      rw [cInj.extend_apply,
        hkS p.val (fun hp => hx ⟨p, hp, rfl⟩), smul_zero]
    · exact Function.extend_apply' _ _ _ hmem
  have hKb (x : OrbitSpace H) : ‖K x‖ ≤ C := by
    by_cases hmem : x ∈ Set.range c.chartMap
    · obtain ⟨p, rfl⟩ := hmem
      dsimp [K]
      rw [cInj.extend_apply]
      exact hbound p
    · rw [show K x = 0 from Function.extend_apply' _ _ _ hmem, norm_zero]
      exact hC
  let : IsFiniteMeasure (d.measure.restrict S') := ⟨by
    rw [Measure.restrict_apply_univ]; exact hS'.measure_lt_top⟩
  have hmemr : MemLp K 2 (d.measure.restrict S') :=
    MemLp.of_bound hKm.aestronglyMeasurable C (ae_of_all _ hKb)
  have hmem : MemLp K 2 d.measure := by
    have he : S'.indicator K = K := Set.indicator_eq_self.mpr
      (fun x hx => by by_contra h; exact hx (hKz x h))
    rw [← he]
    exact (memLp_indicator_iff_restrict hS'.isClosed.measurableSet.nullMeasurableSet).mpr hmemr
  have he (g : Lp E 2 d.measure) :
      (∫ p in c.domain, (if hp : p ∈ upper then ⟪k p, g (project H ⟨p, hp⟩)⟫_ℂ else 0)) =
        ⟪hmem.toLp K, g⟫_ℂ := by
    rw [← (chart_pairing d c k g).1, MeasureTheory.L2.inner_def]
    exact integral_congr_ae (hmem.coeFn_toLp.mono fun x hx => congrArg (fun t => ⟪t, g x⟫_ℂ) hx.symm)
  constructor
  · simp_rw [he]
    exact continuous_const.inner continuous_id
  · intro g
    apply (chart_pairing d c k g).2
    exact (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (hmem.toLp K) g).congr
      (hmem.coeFn_toLp.mono fun x hx => congrArg (fun t => ⟪t, g x⟫_ℂ) hx)

private theorem scalar_chart_pairing_continuous {H : Subgroup Group} (h : QuotientCharts H)
    (d : VolumeFrame H) (c : Chart H) {φ : Coordinates → ℂ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ c.domain) :
    Continuous (fun u : ScalarL2 d =>
      ∫ p in c.domain, liftScalar (fun x => u x) p * star (φ p)) := by
  classical
  have hF : Continuous (fun p : Coordinates => (p 2 ^ 3) • φ p) :=
    ((continuous_apply 2).pow 3).smul hφ
  obtain ⟨C, hbound⟩ := hc.exists_bound_of_continuousOn hF.continuousOn
  have hb (p : c.domain) : ‖(p.val 2 ^ 3) • φ p.val‖ ≤ max 0 C := by
    by_cases hp : p.val ∈ tsupport φ
    · exact (hbound p.val hp).trans (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport hp, smul_zero, norm_zero]
      exact le_max_left _ _
  convert (chart_pairing_continuous h d c φ (hφ.measurable.comp measurable_subtype_coe)
    hc hs (fun _ => image_eq_zero_of_notMem_tsupport) (le_max_left 0 C) hb).1 using 1
  funext u
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) c.open_domain.measurableSet] with p hp
  simp [liftScalar, c.upper_domain hp, mul_comm]

private def gradientChartTest {H : Subgroup Group} (d : VolumeFrame H) (i : Fin 3)
    (φ : Coordinates → ℂ) (p : Coordinates) : Gradient := by
  classical
  exact if hp : p ∈ upper then
    WithLp.toLp 2 fun j => (d.frame ⟨p, hp⟩ j i : ℂ) * (φ p / (p 2 : ℂ))
  else 0

private theorem gradientChartTest_norm {H : Subgroup Group} (d : VolumeFrame H)
    (i : Fin 3) (φ : Coordinates → ℂ) (p : Upper) :
    ‖gradientChartTest d i φ p.val‖ = ‖φ p.val / (p.val 2 : ℂ)‖ := by
  classical
  let v : Fin 3 → ℂ := Pi.single i (φ p.val / (p.val 2 : ℂ))
  have hv : gradientChartTest d i φ p.val =
      WithLp.toLp 2 (fun j => ∑ k, (d.frame p j k : ℂ) * v k) := by
    rw [gradientChartTest, dite_eq_left p.property]
    congr 1
    funext j
    simp [v, Pi.single_apply, mul_ite]
  have he := framed_norm_sq (d.orthogonal p) v
  rw [← hv] at he
  apply le_antisymm <;> apply le_of_sq_le_sq <;> try positivity
  · simpa [v, Pi.single_apply, apply_ite] using he.le
  · simpa [v, Pi.single_apply, apply_ite] using he.ge

private theorem gradient_chart_pairing_continuous {H : Subgroup Group} (h : QuotientCharts H)
    (d : VolumeFrame H) (c : Chart H) (i : Fin 3) {φ : Coordinates → ℂ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ c.domain) :
    Continuous (fun g : GradientL2 d =>
      ∫ p in c.domain, chartPartial d g i p * star (φ p)) ∧
      ∀ g : GradientL2 d, IntegrableOn (fun p => chartPartial d g i p * star (φ p)) c.domain := by
  classical
  let k := gradientChartTest d i φ
  have hk : Measurable (fun p : c.domain => k p.val) := by
    let f : c.domain → Upper := fun p => ⟨p.val, c.upper_domain p.property⟩
    have hf : Measurable f := measurable_subtype_coe.subtype_mk
    have he (p : c.domain) : k p.val =
        WithLp.toLp 2 (fun j => (d.frame (f p) j i : ℂ) * (φ p.val / (p.val 2 : ℂ))) := by
      simp [k, gradientChartTest, f, c.upper_domain p.property]
    simp_rw [he]
    apply (PiLp.continuous_toLp 2 _).measurable.comp
    apply Measurable.of_eval
    intro j
    exact (Complex.continuous_ofReal.measurable.comp ((d.measurable_frame j i).comp hf)).mul
      ((hφ.measurable.comp measurable_subtype_coe).div
        (Complex.continuous_ofReal.measurable.comp
          (((continuous_apply (A := fun _ : Fin 3 => ℝ) 2).comp
            continuous_subtype_val).measurable)))
  have hk0 (p : Coordinates) (hp : p ∉ tsupport φ) : k p = 0 := by
    by_cases hy : p ∈ upper <;>
      simp [k, gradientChartTest, hy, image_eq_zero_of_notMem_tsupport hp, Pi.zero_def]
  have hF : Continuous (fun p : Coordinates => p 2 ^ 2 * ‖φ p‖) :=
    ((continuous_apply 2).pow 2).mul hφ.norm
  obtain ⟨C, hbound⟩ := hc.exists_bound_of_continuousOn hF.continuousOn
  have hb (p : c.domain) : ‖(p.val 2 ^ 3) • k p.val‖ ≤ max 0 C := by
    by_cases hp : p.val ∈ tsupport φ
    · have hy : 0 < p.val 2 := c.upper_domain p.property
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hy _),
        gradientChartTest_norm d i φ ⟨p.val, hy⟩, norm_div,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy]
      calc
        _ = p.val 2 ^ 2 * ‖φ p.val‖ := by field_simp
        _ ≤ max 0 C := (le_abs_self _).trans
          ((Real.norm_eq_abs _ ▸ hbound p.val hp).trans (le_max_right _ _))
    · rw [hk0 p.val hp, smul_zero, norm_zero]
      exact le_max_left _ _
  let f (g : GradientL2 d) (p : Coordinates) : ℂ :=
    if hp : p ∈ upper then ⟪k p, g (project H ⟨p, hp⟩)⟫_ℂ else 0
  have he (g : GradientL2 d) :
      (fun p => chartPartial d g i p * star (φ p)) =ᵐ[(volume : Measure Coordinates).restrict c.domain] f g := by
    filter_upwards [ae_restrict_mem (μ := volume) c.open_domain.measurableSet] with p hp
    have hy := c.upper_domain hp
    dsimp only [f, k]
    rw [chartPartial, dite_eq_left hy, dite_eq_left hy, gradientChartTest, dite_eq_left hy]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct]
    rw [Finset.sum_div, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    change _ = g (project H ⟨p, hy⟩) j *
      star ((d.frame ⟨p, hy⟩ j i : ℂ) * (φ p / (p 2 : ℂ)))
    simp only [star_mul, star_div₀, Complex.star_def, Complex.conj_ofReal]
    ring
  obtain ⟨hcont, hint⟩ := chart_pairing_continuous h d c k hk hc hs hk0 (le_max_left 0 C) hb
  constructor
  · simp_rw [integral_congr_ae (he _)]
    exact hcont
  · intro g
    exact (hint g).congr_fun_ae (he g).symm

private theorem liftScalar_add {H : Subgroup Group} (u v : OrbitSpace H → ℂ) :
    liftScalar (u + v) = liftScalar u + liftScalar v := by
  funext p
  by_cases hp : p ∈ upper <;> simp [liftScalar, hp]

private theorem liftScalar_smul {H : Subgroup Group} (c : ℂ) (u : OrbitSpace H → ℂ) :
    liftScalar (c • u) = c • liftScalar u := by
  funext p
  by_cases hp : p ∈ upper <;> simp [liftScalar, hp]

private def smoothGraphSubmodule {H : Subgroup Group} (d : VolumeFrame H) :
    Submodule ℂ (Ambient d) where
  carrier := {a | SmoothGraph d a}
  zero_mem' := by
    refine ⟨0, 0, MemLp.zero, MemLp.zero, ?_, ?_, ?_⟩
    · refine ⟨HasCompactSupport.zero, ?_⟩
      have hzero : liftScalar (0 : OrbitSpace H → ℂ) = 0 := by
        funext p
        by_cases hp : p ∈ upper <;> simp [liftScalar, hp]
      rw [hzero]
      exact contDiffOn_const
    · intro p
      apply PiLp.ext
      intro i
      rw [smoothGradient_component]
      have hzero : liftScalar (0 : OrbitSpace H → ℂ) = 0 := by
        funext p
        by_cases hp : p ∈ upper <;> simp [liftScalar, hp]
      rw [hzero]
      simp
    · rfl
  add_mem' := by
    rintro _ _ ⟨u, g, hu, hg, usu, ug, rfl⟩ ⟨v, k, hv, hk, usv, vk, rfl⟩
    refine ⟨u + v, g + k, hu.add hv, hg.add hk, ?_, ?_, ?_⟩
    · exact ⟨usu.1.add usv.1, liftScalar_add u v ▸ usu.2.add usv.2⟩
    · intro p
      apply PiLp.ext
      intro i
      change (g (project H p)) i + (k (project H p)) i = _
      rw [ug, vk, smoothGradient_component, smoothGradient_component, smoothGradient_component,
        liftScalar_add, fderiv_add]
      · rfl
      · exact (usu.2.contDiffAt (isOpen_upper.mem_nhds p.property)).differentiableAt (by simp)
      · exact (usv.2.contDiffAt (isOpen_upper.mem_nhds p.property)).differentiableAt (by simp)
    · rfl
  smul_mem' := by
    rintro c _ ⟨u, g, hu, hg, usu, ug, rfl⟩
    refine ⟨c • u, c • g, hu.const_smul c, hg.const_smul c, ?_, ?_, ?_⟩
    · refine ⟨HasCompactSupport.smul_left usu.1, ?_⟩
      rw [liftScalar_smul]
      exact usu.2.const_smul c
    · intro p
      apply PiLp.ext
      intro i
      change c * (g (project H p)) i = _
      rw [ug, smoothGradient_component, smoothGradient_component, liftScalar_smul,
        fderiv_const_smul_field]
      rfl
    · rfl

/-- The smooth graph is already linear, so its closure alone realizes the
energy completion in the Hilbert product. -/
theorem energySubmodule_eq_closure {H : Subgroup Group} (d : VolumeFrame H) :
    (energySubmodule d : Set (Ambient d)) = closure {a | SmoothGraph d a} := by
  change (((Submodule.span ℂ (smoothGraphSubmodule d : Set (Ambient d))).topologicalClosure :
    Submodule ℂ (Ambient d)) : Set (Ambient d)) = _
  rw [Submodule.span_eq, Submodule.topologicalClosure_coe]
  rfl

/-- The height truncation in a cusp is exactly the open part cut out by its
height coordinate. -/
private theorem smoothGraph_isWeakGradient {H : Subgroup Group} {d : VolumeFrame H}
    {a : Ambient d} (ha : SmoothGraph d a) :
    IsWeakGradient d (WithLp.ofLp a).1 (WithLp.ofLp a).2 := by
  obtain ⟨u, g, hu, hg, hsmooth, hgrad, rfl⟩ := ha
  intro c i φ hφ hc hs
  let P (p : Coordinates) :=
    ∀ hp : p ∈ upper, hu.toLp u (project H ⟨p, hp⟩) = u (project H ⟨p, hp⟩) ∧
      hg.toLp g (project H ⟨p, hp⟩) = g (project H ⟨p, hp⟩)
  have hAE := chart_ae_euclidean_of_ae d c (P := P)
    ((hu.coeFn_toLp.and hg.coeFn_toLp).mono (fun x hx p he hp => by
      change hu.toLp u (c.chartMap p) = u (c.chartMap p) ∧
        hg.toLp g (c.chartMap p) = g (c.chartMap p)
      rw [he]
      exact hx))
  change (∫ p in c.domain, chartPartial d (hg.toLp g) i p * star (φ p)) =
    -(∫ p in c.domain, liftScalar (fun x => hu.toLp u x) p * star (partialDerivative i φ p))
  have hleft :
      (∫ p in c.domain, chartPartial d (hg.toLp g) i p * star (φ p)) =
        ∫ p in c.domain, partialDerivative i (liftScalar u) p * star (φ p) := by
    apply integral_congr_ae
    filter_upwards [hAE, ae_restrict_mem (μ := volume) c.open_domain.measurableSet] with p hp hp'
    have hupper := c.upper_domain hp'
    rw [chartPartial, dite_eq_left hupper]
    simp_rw [(hp hupper).2, hgrad]
    rw [smoothGradient_coordinate_partial d u ⟨p, hupper⟩ i]
  have hright :
      (∫ p in c.domain, liftScalar (fun x => hu.toLp u x) p * star (partialDerivative i φ p)) =
        ∫ p in c.domain, liftScalar u p * star (partialDerivative i φ p) := by
    apply integral_congr_ae
    filter_upwards [hAE, ae_restrict_mem (μ := volume) c.open_domain.measurableSet] with p hp hp'
    have hupper := c.upper_domain hp'
    exact congrArg (fun v : ℂ => v * star (partialDerivative i φ p))
      (by simpa only [liftScalar, dite_eq_left hupper] using (hp hupper).1)
  rw [hleft, hright]
  exact smooth_chart_integration_by_parts c i hsmooth hφ hc hs

/-- The weak identities survive passage from smooth tests to the completed graph. -/
theorem energySpace_isWeakGradient {H : Subgroup Group} (h : QuotientCharts H)
    (d : VolumeFrame H) (a : EnergySpace d) :
    IsWeakGradient d (scalarMap d a) (gradientMap d a) := by
  intro c i φ hφ hc hs
  let Q : Set (Ambient d) :=
    {b | (∫ p in c.domain, chartPartial d (WithLp.ofLp b).2 i p * star (φ p)) =
      -(∫ p in c.domain, liftScalar (fun x => (WithLp.ofLp b).1 x) p *
          star (partialDerivative i φ p))}
  have hφ' : Continuous (partialDerivative i φ) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hQ : IsClosed Q := isClosed_eq
    ((gradient_chart_pairing_continuous h d c i hφ.continuous hc hs).1.comp
      (WithLp.sndL 2 ℂ (ScalarL2 d) (GradientL2 d)).continuous)
    (((scalar_chart_pairing_continuous h d c hφ' (hc.fderiv_apply ℝ _)
      ((tsupport_fderiv_apply_subset ℝ _).trans hs)).comp
        (WithLp.fstL 2 ℂ (ScalarL2 d) (GradientL2 d)).continuous).neg)
  have hQa : a.val ∈ Q := by
    have ham : a.val ∈ (energySubmodule d : Set (Ambient d)) := a.property
    rw [energySubmodule_eq_closure] at ham
    exact closure_minimal (fun _ hb => smoothGraph_isWeakGradient hb c i φ hφ hc hs) hQ ham
  exact hQa

private theorem chartPartial_locallyIntegrable {H : Subgroup Group} (h : QuotientCharts H)
    (d : VolumeFrame H) (c : Chart H) (i : Fin 3) (g : GradientL2 d) :
    LocallyIntegrableOn (chartPartial d g i) c.domain := by
  intro p hp
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp c.open_domain p hp
  let b : ContDiffBump p := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let φ (q : Coordinates) : ℂ := (b q : ℂ)
  have hφ : ContDiff ℝ ∞ φ := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hts : tsupport φ ⊆ tsupport (b : Coordinates → ℝ) := by
    apply closure_mono
    intro q hq hm
    exact hq (by simp [φ, hm])
  have hK : IsCompact (tsupport (b : Coordinates → ℝ)) := by
    rw [b.tsupport_eq]
    exact isCompact_closedBall _ _
  have hc : HasCompactSupport φ := hK.of_isClosed_subset (isClosed_tsupport _) hts
  have hs : tsupport φ ⊆ c.domain := hts.trans (by
    rw [b.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by dsimp [b]; linarith)).trans hball)
  have hI := (gradient_chart_pairing_continuous h d c i hφ.continuous hc hs).2 g
  have hsub : Metric.ball p b.rIn ⊆ c.domain :=
    (Metric.ball_subset_ball (by dsimp [b]; linarith)).trans hball
  refine ⟨Metric.ball p b.rIn,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p b.rIn_pos), ?_⟩
  apply (hI.mono_set hsub).congr_fun
  · intro q hq
    simp [φ, b.one_of_mem_closedBall (Metric.ball_subset_closedBall hq)]
  · exact Metric.isOpen_ball.measurableSet

private theorem gradient_eq_zero_of_weak_zero {H : Subgroup Group} (h : QuotientCharts H)
    (d : VolumeFrame H) (g : GradientL2 d) (hg : IsWeakGradient d 0 g) :
    g = 0 := by
  classical
  obtain ⟨charts, hcover⟩ := countable_chart_cover h
  have hchart (c : Chart H) (i : Fin 3) :
      ∀ᵐ p ∂(volume : Measure Coordinates).restrict c.domain, chartPartial d g i p = 0 := by
    apply (ae_restrict_iff' c.open_domain.measurableSet).2
    apply c.open_domain.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (chartPartial_locallyIntegrable h d c i g)
    intro b hb hbc hbs
    let φ (p : Coordinates) : ℂ := (b p : ℂ)
    have hφ : ContDiff ℝ ∞ φ := Complex.ofRealCLM.contDiff.comp hb
    have hts : tsupport φ ⊆ tsupport b := by
      apply closure_mono
      intro p hp h
      exact hp (by simp [φ, h])
    have hi := hg c i φ hφ (hbc.of_isClosed_subset (isClosed_tsupport _) hts) (hts.trans hbs)
    have hzero : (∫ p in c.domain, liftScalar (fun x => (0 : ScalarL2 d) x) p *
        star (partialDerivative i φ p)) = 0 := by
      have hAE := chart_ae_euclidean_of_ae d c
        (P := fun p => liftScalar (fun x => (0 : ScalarL2 d) x) p = 0)
        ((Lp.coeFn_zero ℂ 2 d.measure).mono (fun x hx p hp => by
          simp only [liftScalar, dite_eq_left (c.upper_domain p.property)]
          change (0 : ScalarL2 d) (c.chartMap p) = 0
          rwa [hp]))
      rw [← integral_zero (G := ℂ) (μ := (volume : Measure Coordinates).restrict c.domain)]
      apply integral_congr_ae
      filter_upwards [hAE] with p hp
      rw [hp, zero_mul]
    rw [hzero, neg_zero] at hi
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := c.domain) (fun p hp => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hp (hbs h)), zero_smul])]
    simpa only [φ, Complex.real_smul, Complex.star_def, Complex.conj_ofReal, mul_comm] using hi
  have hzeroIn (c : Chart H) :
      ∀ᵐ x ∂d.measure.restrict (Set.range c.chartMap), g x = 0 := by
    have hc : MeasurableEmbedding c.chartMap := c.open_embedding.measurableEmbedding
    rw [← d.local_volume, hc.ae_map_iff]
    have ha : ∀ᵐ p ∂hyperbolicVolume.restrict c.domain,
        ∀ i : Fin 3, chartPartial d g i p = 0 :=
      (chart_ae_hyperbolic_iff c).2 (ae_all_iff.mpr (hchart c))
    have hb := (ae_restrict_iff_subtype c.open_domain.measurableSet).1 ha
    filter_upwards [hb] with p hp
    let q : Upper := ⟨p.val, c.upper_domain p.property⟩
    let A : Matrix (Fin 3) (Fin 3) ℂ := (d.frame q).map Complex.ofReal
    let v : Fin 3 → ℂ := (g (c.chartMap p)).ofLp
    have hA : Aᵀ * A = 1 := by
      change ((d.frame q)ᵀ.map (Complex.ofRealHom : ℝ → ℂ)) *
        (d.frame q).map (Complex.ofRealHom : ℝ → ℂ) = 1
      simpa using congrArg (Complex.ofRealHom.mapMatrix) (d.orthogonal q)
    have hz : Aᵀ.mulVec v = 0 := by
      funext i
      have hi := hp i
      rw [chartPartial, dite_eq_left q.property] at hi
      exact (div_eq_zero_iff.mp hi).resolve_right (Complex.ofReal_ne_zero.mpr q.property.ne')
    have hv : v = 0 := by
      have he := congrArg A.mulVec hz
      simpa only [Matrix.mulVec_mulVec, mul_eq_one_comm.mp hA, Matrix.one_mulVec,
        Matrix.mulVec_zero] using he
    apply PiLp.ext
    intro i
    exact congrFun hv i
  let P (x : OrbitSpace H) : Prop := g x = 0
  have hg' : ∀ᵐ x ∂d.measure, P x := by
    have ha : ∀ᵐ x ∂d.measure.restrict (⋃ n, Set.range (charts n).chartMap), P x :=
      (ae_restrict_iUnion_iff _ _).2 (fun n => hzeroIn (charts n))
    rwa [hcover, Measure.restrict_univ] at ha
  apply Lp.ext
  filter_upwards [hg', Lp.coeFn_zero Gradient 2 d.measure] with x hx hx'
  exact hx.trans hx'.symm

theorem weak_gradient : weakGradientStatement := by
  intro H m geom d
  have hw := energySpace_isWeakGradient geom.2.2.1 d
  refine ⟨(injective_iff_map_eq_zero (scalarMap d)).2 ?_, hw⟩
  intro a ha
  have hg := hw a
  rw [ha] at hg
  have hgz := gradient_eq_zero_of_weak_zero geom.2.2.1 d _ hg
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  exact Prod.ext ha hgz

theorem End.isOpen_highRegion {H : Subgroup Group} {m : Integer} {T : ℝ}
    (e : End H m T) {Y : ℝ} (hT : 0 ≤ T) (hTY : T ≤ Y) :
    IsOpen (cuspRegion H e.representative Y) := by
  let s : Set ((ℂ ⧸ e.lattice) × Set.Ioi T) := {x | Y < x.2.val}
  have hs : IsOpen s := isOpen_lt continuous_const
    (continuous_subtype_val.comp continuous_snd)
  have hopen : IsOpen (Subtype.val '' (e.coord '' s)) :=
    e.open_region.isOpenMap_subtype_val _ (e.coord.isOpenMap _ hs)
  convert hopen using 1
  ext x
  constructor
  · rintro ⟨p, hp, q, hq, rfl⟩
    have hpT : p ∈ high T := hTY.trans_lt hp
    let v : (ℂ ⧸ e.lattice) × Set.Ioi T :=
      (QuotientAddGroup.mk (horizontal p.val), ⟨p.val 2, hpT⟩)
    exact ⟨e.coord v, ⟨v, hp, rfl⟩, e.coord_lift p hpT q hq⟩
  · rintro ⟨_, ⟨⟨z, y⟩, hy, rfl⟩, rfl⟩
    obtain ⟨w, rfl⟩ := (QuotientAddGroup.mk'_surjective e.lattice) z
    let p : Upper := ⟨![w.re, w.im, y.val], by
      exact (lt_of_le_of_lt hT y.property)⟩
    let q : Upper := ⟨integralAction e.representative p.val,
      integralAction_mem_upper e.representative p⟩
    refine ⟨p, hy, q, rfl, ?_⟩
    change project H q = (e.coord (QuotientAddGroup.mk w, y)).val
    simpa [p, horizontal] using (e.coord_lift p y.property q rfl).symm

theorem isOpen_tail {H : Subgroup Group} {m : Integer} {T Y : ℝ}
    (e : Ends H m T) (hT : 0 ≤ T) (hTY : T ≤ Y) : IsOpen (tail e Y) :=
  isOpen_iUnion fun i => End.isOpen_highRegion (e.endAt i) hT hTY

private theorem compact_lifts (Λ : AddSubgroup ℂ) [CompactSpace (ℂ ⧸ Λ)] :
    ∃ K : Set ℂ, IsCompact K ∧
      ∀ z : ℂ ⧸ Λ, ∃ w ∈ K, (QuotientAddGroup.mk w : ℂ ⧸ Λ) = z := by
  let mk (w : ℂ) : ℂ ⧸ Λ := QuotientAddGroup.mk w
  let U (n : ℕ) := mk '' Metric.ball (0 : ℂ) (n : ℝ)
  have hU (n : ℕ) : IsOpen (U n) :=
    QuotientAddGroup.isOpenMap_coe _ Metric.isOpen_ball
  have hcover : Set.univ ⊆ ⋃ n, U n := by
    intro z _
    obtain ⟨w, rfl⟩ := (QuotientAddGroup.mk'_surjective Λ) z
    obtain ⟨n, hn⟩ := exists_nat_gt ‖w‖
    exact Set.mem_iUnion.mpr ⟨n, w, by simpa [Metric.mem_ball] using hn, rfl⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU hcover
  let N := s.sup id
  refine ⟨Metric.closedBall 0 (N : ℝ), isCompact_closedBall _ _, fun z => ?_⟩
  obtain ⟨n, hn, w, hw, rfl⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ z))
  have hnN : n ≤ N := Finset.le_sup (f := id) hn
  exact ⟨w, Metric.mem_closedBall.mpr
    ((Metric.mem_ball.mp hw).le.trans (by exact_mod_cast hnN)), rfl⟩

/-- A truncated end is contained in the projection of a compact set upstairs.
Including its bottom face avoids any compactness assertion about the
half-open height interval in the end chart itself. -/
theorem End.truncated_subset_compact {H : Subgroup Group} {m : Integer} {T Y : ℝ}
    (e : End H m T) (hT : 0 < T) :
    ∃ K : Set (OrbitSpace H), IsCompact K ∧
      cuspRegion H e.representative T \ cuspRegion H e.representative Y ⊆ K := by
  classical
  let : CompactSpace (ℂ ⧸ e.lattice) := e.lattice_at.2.1
  obtain ⟨B, hB, lift⟩ := compact_lifts e.lattice
  let flat (p : ℂ × ℝ) : Coordinates := ![p.1.re, p.1.im, p.2]
  have hflat : Continuous flat := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact Complex.continuous_re.comp continuous_fst
    · exact Complex.continuous_im.comp continuous_fst
    · exact continuous_snd
  let g := e.representative
  let K₀ : Set Coordinates := flat '' (B ×ˢ Set.Icc T Y)
  have hK₀ : IsCompact K₀ := (hB.prod isCompact_Icc).image hflat
  have hupper : K₀ ⊆ upper := by
    rintro _ ⟨p, hp, rfl⟩
    exact hT.trans_le hp.2.1
  let actionK (p : K₀) : Upper :=
    ⟨integralAction g p.val, integralAction_mem_upper g ⟨p.val, hupper p.property⟩⟩
  have hgdet := integralAction_det g
  have hg : ContinuousOn (integralAction g) upper := by
    intro p hp
    have hc : ContinuousAt (integralAction g) p :=
      (Hyperbolic.Implementation.metricInvariance _ _ hgdet hp).1.continuousAt
    exact hc.continuousWithinAt
  have hactionK : Continuous actionK :=
    (continuousOn_iff_continuous_domRestrict.mp (hg.mono hupper)).subtype_mk _
  let : CompactSpace K₀ := isCompact_iff_compactSpace.mp hK₀
  refine ⟨Set.range (project H ∘ actionK),
    isCompact_range (continuous_quot_mk.comp hactionK), ?_⟩
  rintro x ⟨⟨p, hp, q, hq, rfl⟩, hx⟩
  have hY : p.val 2 ≤ Y := by
    by_contra! h
    exact hx ⟨p, h, q, hq, rfl⟩
  obtain ⟨w, hw, hwq⟩ := lift (QuotientAddGroup.mk (horizontal p.val))
  let pt : K₀ := ⟨flat (w, p.val 2), ⟨(w, p.val 2), ⟨hw, hp.le, hY⟩, rfl⟩⟩
  let p' : Upper := ⟨pt.val, hupper pt.property⟩
  have hp' : p' ∈ high T := hp
  have hor : (QuotientAddGroup.mk (horizontal p'.val) : ℂ ⧸ e.lattice) =
      QuotientAddGroup.mk (horizontal p.val) := by
    simpa [p', pt, flat, horizontal] using hwq
  refine ⟨pt, ?_⟩
  have hleft := e.coord_lift p' hp' (actionK pt) rfl
  have hright := e.coord_lift p hp q hq
  change project H (actionK pt) = project H q
  rw [← hleft, ← hright, hor]
  rfl

theorem compact_truncation {H : Subgroup Group} {m : Integer} {T Y : ℝ}
    (e : Ends H m T) (hT : 0 < T) (hTY : T ≤ Y) :
    IsCompact (tail e Y)ᶜ := by
  classical
  choose K hK contain using fun i => End.truncated_subset_compact (Y := Y) (e.endAt i) hT
  apply (e.compact_core.union (isCompact_iUnion hK)).of_isClosed_subset
    (isOpen_tail e hT.le hTY).isClosed_compl
  intro x hx
  by_cases hcore : x ∈ (tail e T)ᶜ
  · exact Or.inl hcore
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (not_not.mp hcore)
    exact Or.inr (Set.mem_iUnion.mpr ⟨i,
      contain i ⟨hi, fun hxi => hx (Set.mem_iUnion.mpr ⟨i, hxi⟩)⟩⟩)

theorem energySpace_complete {H : Subgroup Group} (d : VolumeFrame H) :
    CompleteSpace (EnergySpace d) := by
  unfold EnergySpace energySubmodule
  infer_instance

theorem l2Pair_eq_integral {H : Subgroup Group} {d : VolumeFrame H}
    (u v : ScalarL2 d) :
    l2Pair u v = ∫ x, u x * star (v x) ∂d.measure := by
  rw [l2Pair, L2.inner_def]
  rfl

theorem energyPair_eq_integrals {H : Subgroup Group} {d : VolumeFrame H}
    (u v : EnergySpace d) :
    energyPair u v =
      (∫ x, scalarMap d u x * star (scalarMap d v x) ∂d.measure) +
      ∫ x, ∑ i : Fin 3, (gradientMap d u x) i * star ((gradientMap d v x) i) ∂d.measure := by
  change l2Pair (scalarMap d u) (scalarMap d v) +
    ⟪gradientMap d v, gradientMap d u⟫_ℂ = _
  rw [l2Pair_eq_integral, L2.inner_def]
  rfl

/-- Squared norm of integration on a finite measure space, before normalizing
the measure to take an average. -/
theorem norm_integral_sq_le {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → E} (hf : MemLp f 2 μ) :
    ‖∫ x, f x ∂μ‖ ^ 2 ≤ μ.real Set.univ * ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have htwo : (2 : ℝ).HolderConjugate 2 := by
    norm_num [Real.holderConjugate_iff]
  have hone : MemLp (fun _ : X => (1 : ℝ)) 2 μ := memLp_const 1
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) htwo
    (f := fun x => ‖f x‖) (g := fun _ => 1)
    (Filter.Eventually.of_forall fun x => norm_nonneg (f x))
    (Filter.Eventually.of_forall fun _ => zero_le_one)
    (by simpa using hf.norm) (by simpa using hone)
  have holder : (∫ x, ‖f x‖ ∂μ) ≤
      Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) * Real.sqrt (μ.real Set.univ) := by
    simpa only [mul_one, Real.rpow_two, ← Real.sqrt_eq_rpow,
      one_pow, integral_const, smul_eq_mul] using h
  have hnorm := (norm_integral_le_integral_norm f).trans holder
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (show 0 ≤ μ.real Set.univ from ENNReal.toReal_nonneg), mul_comm] at hsq
  exact hsq

private theorem memLp_Ioc_of_continuous {f : ℝ → ℂ} (hf : Continuous f) (a b : ℝ) :
    MemLp f 2 (volume.restrict (Set.Ioc a b)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
    (s := Set.Icc a b)
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
  exact hC x (Set.Ioc_subset_Icc_self hx)

/-- The one-dimensional estimate used by the successive box averages. -/
theorem interval_poincare {a b : ℝ} (hab : a < b) {f : ℝ → ℂ}
    (hf : ContDiff ℝ 1 f) :
    let mean : ℂ := (b - a)⁻¹ • ∫ x in Set.Ioc a b, f x
    (∫ x in Set.Ioc a b, ‖f x - mean‖ ^ 2) ≤
      (b - a) ^ 2 * ∫ x in Set.Ioc a b, ‖deriv f x‖ ^ 2 := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc a b)
  let L := b - a
  have hL : 0 < L := sub_pos.mpr hab
  have hμ : μ.real Set.univ = L := by
    simp [μ, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal hL.le, L]
  let K : ℝ := ∫ x, ‖deriv f x‖ ∂μ
  let mean : ℂ := L⁻¹ • ∫ x, f x ∂μ
  change (∫ x, ‖f x - mean‖ ^ 2 ∂μ) ≤ L ^ 2 * ∫ x, ‖deriv f x‖ ^ 2 ∂μ
  have hf' : Continuous (deriv f) := hf.continuous_deriv_one
  have hderiv : MemLp (deriv f) 2 μ := memLp_Ioc_of_continuous hf' a b
  have hnorm : Integrable (fun x => ‖deriv f x‖) μ :=
    hderiv.norm.integrable (by norm_num)
  have hordered (t x : ℝ) (ht : t ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b) (htx : t ≤ x) :
      ‖f x - f t‖ ≤ K := by
    have hftc : (∫ r in t..x, deriv f r) = f x - f t :=
      intervalIntegral.integral_deriv_eq_sub' f rfl
        (fun z _ => hf.differentiable_one z) hf'.continuousOn
    rw [← hftc]
    refine (intervalIntegral.norm_integral_le_integral_norm htx).trans ?_
    rw [intervalIntegral.integral_of_le htx]
    exact setIntegral_mono_set hnorm (ae_of_all _ fun r => norm_nonneg (deriv f r))
      (ae_of_all _ fun r hr => ⟨ht.1.trans_lt hr.1, hr.2.trans hx.2⟩)
  have hosc (x t : ℝ) (hx : x ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
      ‖f x - f t‖ ≤ K := by
    rcases le_total t x with htx | hxt
    · exact hordered t x ht hx htx
    · rw [norm_sub_rev]
      exact hordered x t hx ht hxt
  have hK : 0 ≤ K := integral_nonneg fun _ => norm_nonneg _
  have hfLp : MemLp f 2 μ := memLp_Ioc_of_continuous hf.continuous a b
  have hm (x : ℝ) (hx : x ∈ Set.Icc a b) : ‖f x - mean‖ ≤ K := by
    have hsplit : (∫ t, f x - f t ∂μ) = L • (f x - mean) := by
      rw [integral_sub (integrable_const _) (hfLp.integrable (by norm_num)),
        integral_const, hμ, smul_sub]
      simp [mean, hL.ne']
    have hbound := norm_integral_le_of_norm_le_const
      (μ := μ) (f := fun t => f x - f t) (C := K)
      ((ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun t ht =>
        hosc x t hx (Set.Ioc_subset_Icc_self ht))
    rw [hsplit, norm_smul, Real.norm_of_nonneg hL.le, hμ, mul_comm K]
      at hbound
    exact le_of_mul_le_mul_left hbound hL
  calc
    (∫ x, ‖f x - mean‖ ^ 2 ∂μ) ≤ ∫ _ : ℝ, K ^ 2 ∂μ := by
      refine integral_mono_ae ((hfLp.sub (memLp_const mean)).norm.integrable_sq)
        (integrable_const _) ?_
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
      exact pow_le_pow_left₀ (norm_nonneg _) (hm x (Set.Ioc_subset_Icc_self hx)) 2
    _ = L * K ^ 2 := by rw [integral_const, hμ, smul_eq_mul]
    _ ≤ L * (L * ∫ x, ‖deriv f x‖ ^ 2 ∂μ) := by
      refine mul_le_mul_of_nonneg_left ?_ hL.le
      have h := norm_integral_sq_le hderiv.norm
      rw [hμ, Real.norm_of_nonneg hK] at h
      simpa only [Real.norm_of_nonneg (norm_nonneg _)] using h
    _ = _ := by ring

private theorem complexLp_norm_sq {X : Type} [MeasurableSpace X] {μ : Measure X}
    (f : Lp ℂ 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  apply Complex.ofReal_injective
  calc
    ((‖f‖ ^ 2 : ℝ) : ℂ) = ⟪f, f⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
      rfl
    _ = ∫ x, ((‖f x‖ ^ 2 : ℝ) : ℂ) ∂μ := by
      rw [L2.inner_def]
      congr 1
      funext x
      rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
      rfl
    _ = _ := integral_complex_ofReal

section FiberAverage

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [IsProbabilityMeasure ν]

omit [SFinite μ] in
private theorem fiber_memLp {f : X × Y → ℂ} (hf : MemLp f 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, MemLp (fun y => f (x, y)) 2 ν := by
  have hsq := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hI := ((integrable_prod_iff hsq.aestronglyMeasurable).1 hsq).1
  filter_upwards [hf.aestronglyMeasurable.prodMk_left, hI] with x hx hIx
  exact (memLp_two_iff_integrable_sq_norm hx).2 hIx

omit [SFinite μ] in
private theorem fiberMean_memLp {f : X × Y → ℂ} (hf : MemLp f 2 (μ.prod ν)) :
    MemLp (fun x => ∫ y, f (x, y) ∂ν) 2 μ := by
  have hsq := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hcontrol : Integrable (fun x => ∫ y, ‖f (x, y)‖ ^ 2 ∂ν) μ :=
    hsq.integral_prod_left
  have hm := hf.aestronglyMeasurable.integral_prod_right'
  apply (memLp_two_iff_integrable_sq_norm hm).2
  apply hcontrol.mono' (hm.norm.pow 2)
  filter_upwards [fiber_memLp μ ν hf] with x hx
  have h := norm_integral_sq_le hx
  simpa [Measure.real, measure_univ, Real.norm_of_nonneg (sq_nonneg _)] using h

private theorem fiberMean_norm_sq_le (f : Lp ℂ 2 (μ.prod ν)) :
    ‖(fiberMean_memLp μ ν (Lp.memLp f)).toLp (fun x => ∫ y, f (x, y) ∂ν)‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  let m := fun x => ∫ y, f (x, y) ∂ν
  let hm := fiberMean_memLp μ ν (Lp.memLp f)
  have hs := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  rw [complexLp_norm_sq, complexLp_norm_sq, MeasureTheory.integral_prod _ hs]
  apply integral_mono_ae
  · exact (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1 (Lp.memLp _)
  · exact hs.integral_prod_left
  · filter_upwards [hm.coeFn_toLp, fiber_memLp μ ν (Lp.memLp f)] with x hx hx'
    change ‖hm.toLp m x‖ ^ 2 ≤ _
    rw [hx]
    simpa [Measure.real, measure_univ, m] using norm_integral_sq_le hx'

/-- Average over the probability factor of a product, as an L² contraction. -/
def fiberAverage : Lp ℂ 2 (μ.prod ν) →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f => (fiberMean_memLp μ ν (Lp.memLp f)).toLp _
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [(fiberMean_memLp μ ν (Lp.memLp (f + g))).coeFn_toLp,
          (fiberMean_memLp μ ν (Lp.memLp f)).coeFn_toLp,
          (fiberMean_memLp μ ν (Lp.memLp g)).coeFn_toLp,
          Lp.coeFn_add ((fiberMean_memLp μ ν (Lp.memLp f)).toLp _)
            ((fiberMean_memLp μ ν (Lp.memLp g)).toLp _),
          Measure.ae_ae_of_ae_prod (Lp.coeFn_add f g),
          fiber_memLp μ ν (Lp.memLp f), fiber_memLp μ ν (Lp.memLp g)] with x hfg hf hg
            hadd hslice hIf hIg
        rw [hfg, hadd]
        change (∫ y, (f + g) (x, y) ∂ν) =
          ((fiberMean_memLp μ ν (Lp.memLp f)).toLp _ x) +
            ((fiberMean_memLp μ ν (Lp.memLp g)).toLp _ x)
        rw [hf, hg, ← integral_add (hIf.integrable (by norm_num))
          (hIg.integrable (by norm_num))]
        exact integral_congr_ae hslice
      map_smul' := fun a f => by
        apply Lp.ext
        filter_upwards [(fiberMean_memLp μ ν (Lp.memLp (a • f))).coeFn_toLp,
          (fiberMean_memLp μ ν (Lp.memLp f)).coeFn_toLp,
          Lp.coeFn_smul a ((fiberMean_memLp μ ν (Lp.memLp f)).toLp _),
          Measure.ae_ae_of_ae_prod (Lp.coeFn_smul a f)] with x haf hf hsmul hslice
        simp only [RingHom.id_apply]
        rw [haf, hsmul]
        change (∫ y, (a • f) (x, y) ∂ν) =
          a • ((fiberMean_memLp μ ν (Lp.memLp f)).toLp _ x)
        rw [hf, ← integral_smul]
        exact integral_congr_ae hslice }
    1 (fun f => by
      rw [one_mul]
      exact le_of_sq_le_sq (fiberMean_norm_sq_le μ ν f) (norm_nonneg _))

theorem fiberAverage_ae (f : Lp ℂ 2 (μ.prod ν)) :
    (fiberAverage μ ν f : X → ℂ) =ᵐ[μ] fun x => ∫ y, f (x, y) ∂ν :=
  (fiberMean_memLp μ ν (Lp.memLp f)).coeFn_toLp

theorem norm_fiberAverage_le (f : Lp ℂ 2 (μ.prod ν)) :
    ‖fiberAverage μ ν f‖ ≤ ‖f‖ :=
  le_of_sq_le_sq (fiberMean_norm_sq_le μ ν f) (norm_nonneg _)

end FiberAverage

/-- Pull back a squared-integrable function along a map whose pushforward
measure is dominated by the original measure. -/
private def pullbackL2 {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y} (hf : Measurable f)
    (h : Measure.map f μ ≤ ν) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ := by
  let R := Lp.LpToLpOfMeasureLeSMul (E := ℂ) (p := 2) ENNReal.one_ne_top
    (show Measure.map f μ ≤ (1 : ℝ≥0∞) • ν by simpa using h)
  let P := (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) (μ := μ) ℂ f ⟨hf, rfl⟩).toContinuousLinearMap
  let S : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 (Measure.map f μ) :=
    { toFun := R
      map_add' := R.map_add
      map_smul' := fun a u => by
        apply Lp.ext
        have h₁ := Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℂ) (p := 2) ENNReal.one_ne_top
          (show Measure.map f μ ≤ (1 : ℝ≥0∞) • ν by simpa using h) (a • u)
        have h₂ := Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℂ) (p := 2) ENNReal.one_ne_top
          (show Measure.map f μ ≤ (1 : ℝ≥0∞) • ν by simpa using h) u
        have h₃ := (Measure.absolutelyContinuous_of_le h).ae_eq (Lp.coeFn_smul a u)
        simpa only [RingHom.id_apply] using
          h₁.trans (h₃.trans ((h₂.symm.const_smul a).trans (Lp.coeFn_smul a (R u)).symm))
      cont := R.continuous }
  exact P.comp S

private theorem pullbackL2_ae {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y} (hf : Measurable f)
    (h : Measure.map f μ ≤ ν) (u : Lp ℂ 2 ν) :
    (pullbackL2 hf h u : X → ℂ) =ᵐ[μ] fun x => u (f x) := by
  let R := Lp.LpToLpOfMeasureLeSMul (E := ℂ) (p := 2) ENNReal.one_ne_top
    (show Measure.map f μ ≤ (1 : ℝ≥0∞) • ν by simpa using h)
  have hMP : MeasurePreserving f μ (Measure.map f μ) := ⟨hf, rfl⟩
  exact (Lp.coeFn_compMeasurePreserving (R u) hMP).trans
    (hMP.quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℂ) (p := 2) ENNReal.one_ne_top
        (show Measure.map f μ ≤ (1 : ℝ≥0∞) • ν by simpa using h) u))

/-- The zero horizontal means cut out a closed subspace once the end chart
volume is written as a product with a height measure of the same null sets. -/
theorem mean_zero_of_end_measure {H : Subgroup Group} {m : Integer} {T : ℝ}
    (d : VolumeFrame H) (e : Ends H m T)
    (τ : Fin e.count → Measure (Set.Ioi T)) [∀ i, SFinite (τ i)]
    (height_ae : ∀ i, ae (τ i) =
      ae (Measure.comap Subtype.val (volume.restrict (Set.Ioi (2 * T)))))
    (hMeas : ∀ i, Measurable
      (fun z : Set.Ioi T × (ℂ ⧸ (e.endAt i).lattice) => ((e.endAt i).coord (z.2, z.1)).val))
    (hVol : ∀ i, Measure.map
      (fun z : Set.Ioi T × (ℂ ⧸ (e.endAt i).lattice) => ((e.endAt i).coord (z.2, z.1)).val)
      ((τ i).prod (e.endAt i).horizontalMeasure) ≤ d.measure) :
    ∃ S : Submodule ℂ (EnergySpace d), IsClosed (S : Set (EnergySpace d)) ∧
      ∀ u, u ∈ S ↔ HasZeroMeans e u := by
  let P (i : Fin e.count) := pullbackL2 (hMeas i) (hVol i)
  let A (i : Fin e.count) : EnergySpace d →L[ℂ] Lp ℂ 2 (τ i) := by
    let : IsProbabilityMeasure (e.endAt i).horizontalMeasure := ⟨(e.endAt i).probability⟩
    exact (fiberAverage (τ i) (e.endAt i).horizontalMeasure).comp ((P i).comp (scalarMap d))
  have hA (i) (u : EnergySpace d) :
      (A i u : Set.Ioi T → ℂ) =ᵐ[τ i]
        horizontalMean (e.endAt i) (fun x => scalarMap d u x) := by
    let : IsProbabilityMeasure (e.endAt i).horizontalMeasure := ⟨(e.endAt i).probability⟩
    have hp := pullbackL2_ae (hMeas i) (hVol i) (scalarMap d u)
    exact (fiberAverage_ae _ _ (P i (scalarMap d u))).trans
      ((Measure.ae_ae_of_ae_prod hp).mono fun y hy => integral_congr_ae hy)
  let S := ⨅ i, (A i).ker
  refine ⟨S, ?_, fun u => ?_⟩
  · have he : (S : Set (EnergySpace d)) = ⋂ i, ((A i).ker : Set (EnergySpace d)) := by
      ext u
      simp [S]
    rw [he]
    exact isClosed_iInter fun i => (A i).isClosed_ker
  · rw [Submodule.mem_iInf]
    apply forall_congr'
    intro i
    change A i u = 0 ↔ _
    rw [Lp.eq_zero_iff_ae_eq_zero]
    exact ⟨fun hu => (height_ae i) ▸ ((hA i u).symm.trans hu),
      fun hu => (hA i u).trans ((height_ae i).symm ▸ hu)⟩

private theorem exists_small_positive {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ C * δ ^ 2 ≤ ε ^ 2 / 8 := by
  let δ := ε / (4 * (C + 1))
  have hden : 0 < 4 * (C + 1) := by positivity
  have hδ : 0 < δ := div_pos hε hden
  have hid : 4 * (C + 1) * δ = ε := by
    dsimp [δ]
    field_simp
  have hsmall : δ ≤ ε / 4 := by
    have h₀ : 0 ≤ C * δ := mul_nonneg hC hδ.le
    nlinarith [hid]
  have hprod : C * δ ≤ ε / 4 := by nlinarith [hid]
  refine ⟨δ, hδ, ?_⟩
  calc
    C * δ ^ 2 = (C * δ) * δ := by ring
    _ ≤ (ε / 4) * (ε / 4) := mul_le_mul hprod hsmall hδ.le (by positivity)
    _ ≤ ε ^ 2 / 8 := by nlinarith [sq_nonneg ε]

/-- Combining the two quantitative estimates gives convergence in operator norm. -/
theorem approximation_of_estimates {H : Subgroup Group} {m : Integer} {T : ℝ}
    (d : VolumeFrame H) (e : Ends H m T) (S : Submodule ℂ (EnergySpace d))
    (hmean : ∀ u, u ∈ S ↔ HasZeroMeans e u)
    (hmeas : ∀ Y > 2 * T, MeasurableSet (tail e Y))
    (htail : tailEstimate d e) (hcore : coreEstimate d e) :
    finiteRankApproximation d S := by
  intro ε hε
  obtain ⟨C, hC, htail⟩ := htail
  have ht : Tendsto (fun Y : ℝ => C * Y⁻¹ ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.pow 2).const_mul C
  have hs : ∀ᶠ Y : ℝ in atTop, C * Y⁻¹ ^ 2 < ε ^ 2 / 8 :=
    ht.eventually_lt_const (by positivity)
  obtain ⟨Y, hY, hCY⟩ := ((eventually_gt_atTop (2 * T)).and hs).exists
  obtain ⟨B, hB, hcore⟩ := hcore Y hY
  obtain ⟨δ, hδ, hBδ⟩ := exists_small_positive hB hε
  obtain ⟨_, _, A, hA, _, hzero, herror⟩ := hcore δ hδ
  let A' : ↥S →L[ℂ] ScalarL2 d := A.comp S.subtypeL
  refine ⟨A', ?_, ?_⟩
  · let : FiniteDimensional ℂ (LinearMap.range A.toLinearMap) := hA
    exact Submodule.finiteDimensional_of_le
      (LinearMap.range_comp_le_range S.subtype A.toLinearMap)
  · let L : ↥S →L[ℂ] ScalarL2 d := (scalarMap d).comp S.subtypeL - A'
    change ‖L‖ < ε
    have hL : ‖L‖ ≤ ε / 2 := by
      change sInf {c : ℝ | 0 ≤ c ∧ ∀ u : ↥S, ‖L u‖ ≤ c * ‖u‖} ≤ ε / 2
      refine csInf_le ⟨0, fun x hx => hx.1⟩ ⟨by positivity, fun u => ?_⟩
      let f : ScalarL2 d := scalarMap d u.val - A u.val
      change ‖f‖ ≤ ε / 2 * ‖u‖
      have hnorm : ‖f‖ ^ 2 = ∫ x, ‖scalarMap d u.val x - A u.val x‖ ^ 2 ∂d.measure := by
        rw [complexLp_norm_sq]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_sub (scalarMap d u.val) (A u.val)] with x hx
        change f x = scalarMap d u.val x - A u.val x at hx
        rw [hx]
      have hi : Integrable (fun x => ‖scalarMap d u.val x - A u.val x‖ ^ 2) d.measure :=
        ((Lp.memLp (scalarMap d u.val)).sub (Lp.memLp (A u.val))).norm.integrable_sq
      have hsplit := integral_add_compl (hmeas Y hY) hi
      have hz :
          (∫ x in tail e Y, ‖scalarMap d u.val x - A u.val x‖ ^ 2 ∂d.measure) =
          ∫ x in tail e Y, ‖scalarMap d u.val x‖ ^ 2 ∂d.measure := by
        apply integral_congr_ae
        filter_upwards [hzero u.val] with x hx
        rw [hx, sub_zero]
      have hsq : ‖f‖ ^ 2 ≤ (ε / 2 * ‖u‖) ^ 2 := by
        rw [hnorm, ← hsplit, hz]
        calc
          _ ≤ C * Y⁻¹ ^ 2 * ‖u.val‖ ^ 2 + B * δ ^ 2 * ‖u.val‖ ^ 2 :=
            add_le_add (htail Y hY u.val ((hmean u.val).mp u.property)) (herror u.val)
          _ ≤ (ε ^ 2 / 8) * ‖u.val‖ ^ 2 + (ε ^ 2 / 8) * ‖u.val‖ ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_right hCY.le (sq_nonneg _))
              (mul_le_mul_of_nonneg_right hBδ (sq_nonneg _))
          _ = (ε / 2 * ‖u‖) ^ 2 := by
            change _ = (ε / 2 * ‖u.val‖) ^ 2
            ring
      exact le_of_sq_le_sq hsq (by positivity)
    linarith

/-- With the two estimates in hand, the actual cusp truncation supplies the
measurability needed for the finite-rank argument. -/
theorem approximation_of_cusp_estimates {H : Subgroup Group} {m : Integer} {T : ℝ}
    (hT : 2 ≤ T) (d : VolumeFrame H) (e : Ends H m T)
    (S : Submodule ℂ (EnergySpace d)) (hmean : ∀ u, u ∈ S ↔ HasZeroMeans e u)
    (htail : tailEstimate d e) (hcore : coreEstimate d e) :
    finiteRankApproximation d S :=
  approximation_of_estimates d e S hmean
    (fun Y hY => (isOpen_tail e (by linarith) (by linarith)).measurableSet)
    htail hcore

end
end LocalUniformity.Eisenstein.ZEnergy
