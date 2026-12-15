import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KSideLower
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KAngles
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KGerms
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.SegmentLaws
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KHingeMono

open Filter Set unitInterval
open scoped Topology ENNReal

noncomputable section

namespace Geo05.HingeMono

open KModels

universe u

variable {X : Type u} [MetricSpace X] {p : X}
variable {k : ℝ} {U : Set X} {a b : GermRepresentative p}
variable {s t s' t' : ℝ}

@[inherit_doc HingeMonoSpec.staysThrough]
abbrev staysThrough (U : Set X) (a : GermRepresentative p) (s : ℝ) : Prop :=
  HingeMonoSpec.staysThrough U a s

private theorem staysThrough_of_le (hs : staysThrough U a s) (hx : 0 < s') (hxs : s' ≤ s) :
    staysThrough U a s' :=
  ⟨⟨hx, hxs.trans hs.1.2⟩, fun r hr => hs.2 r ⟨hr.1, hr.2.trans hxs⟩⟩

private theorem dist_point_point (a : GermRepresentative p) {r q : ℝ}
    (hr : r ∈ Icc 0 a.length) (hq : q ∈ Icc 0 a.length) :
    dist (a.point r) (a.point q) = |r - q| := by
  change dist (if h : r ∈ Icc 0 a.length then a.segment.val ⟨r, h⟩ else p)
    (if h : q ∈ Icc 0 a.length then a.segment.val ⟨q, h⟩ else p) = _
  rw [dite_eq_left hr, dite_eq_left hq, a.segment.property.1.dist_eq]
  exact Real.dist_eq _ _

private theorem initialSegment (a : GermRepresentative p) (hs : s ∈ Ioc 0 a.length) :
    ∃ q : GeodesicSegment p (a.point s), ∀ r : I, q.val r = a.point ((r : ℝ) * s) := by
  have hd := a.dist_point_base ⟨hs.1.le, hs.2⟩
  rw [dist_comm] at hd
  let f (v : SegmentSpec.ArcInterval p (a.point s)) : SegmentSpec.ArcInterval p a.endpoint :=
    ⟨v.val, v.property.1, by
      have hv := v.property.2
      change v.val ≤ dist p (a.point s) at hv
      rw [hd] at hv
      exact hv.trans hs.2⟩
  let q : UnitSegment p (a.point s) := ⟨fun v => a.segment.val (f v), by
    refine ⟨a.segment.property.1.comp (Isometry.of_dist_eq fun _ _ => rfl), ?_, ?_⟩
    · exact a.segment.property.2.1
    · change a.segment.val (f (SegmentSpec.arcEnd p (a.point s))) =
        (if h : s ∈ Icc 0 a.length then a.segment.val ⟨s, h⟩ else p)
      rw [dite_eq_left (show s ∈ Icc 0 a.length from ⟨hs.1.le, hs.2⟩)]
      exact congrArg a.segment.val (Subtype.ext hd)⟩
  obtain ⟨e, he, _⟩ := SegmentLaws.segment_equiv p (a.point s)
  refine ⟨e q, fun r => ?_⟩
  rw [he]
  change a.segment.val (f (SegmentSpec.arcParameter p (a.point s) r)) =
    (if h : (r : ℝ) * s ∈ Icc 0 a.length then a.segment.val ⟨(r : ℝ) * s, h⟩ else p)
  rw [dite_eq_left (show (r : ℝ) * s ∈ Icc 0 a.length from
    ⟨mul_nonneg r.property.1 hs.1.le, (mul_le_of_le_one_left hs.1.le r.property.2).trans hs.2⟩)]
  exact congrArg a.segment.val (Subtype.ext (congrArg ((r : ℝ) * ·) hd))

private theorem angleDefined_symm {k l m d : ℝ} (h : AngleDefined k l m d) :
    AngleDefined k m l d := by
  obtain ⟨hl, hm, hd, hl', hm', hd', hp⟩ := (admissibleLengths_iff _ _ _ _).1 h.1
  exact ⟨(admissibleLengths_iff _ _ _ _).2
    ⟨hm, hl, hd, hm', hl', by rwa [add_comm m l], by rwa [add_comm m l]⟩, h.2.2, h.2.1⟩

private theorem comparisonAngle_comm (k l m d : ℝ) :
    comparisonAngle k l m d = comparisonAngle k m l d := by
  unfold comparisonAngle Specs.Geo05.KModels.comparisonAngleValue Specs.Geo05.KModels.angleCosineValue
  split_ifs <;> congr 1 <;> ring

private theorem angleDefined_of_perimeter {x y : X} {l m : ℝ}
    (hl : dist x p = l) (hm : dist y p = m) (hl' : 0 < l) (hm' : 0 < m)
    (hp : ENNReal.ofReal (l + m + dist x y) < 2 * D k) :
    AngleDefined k l m (dist x y) := by
  refine ⟨(admissibleLengths_iff _ _ _ _).2
    ⟨hl'.le, hm'.le, dist_nonneg, ?_, ?_, ?_, hp⟩, hl', hm'⟩
  · rw [← hl, ← hm]
    linarith [dist_triangle_left x p y, dist_comm x y]
  · rw [← hl, ← hm]
    linarith [dist_triangle_left y p x, dist_comm y x]
  · rw [← hl, ← hm]
    exact dist_triangle_right x y p

private theorem sidePointDistance_one {l m d : ℝ} (h : AngleDefined k l m d) (v : ℝ) :
    sidePointDistance k l m d v 1 =
      oppositeLength k (v * l) m (comparisonAngle k l m d) := by
  by_cases hk : k = 0
  · subst k
    simpa only [one_mul] using KAngles.flatSidePointDistance h v 1
  · simp only [sidePointDistance, Specs.Geo05.KModels.sidePointDistanceValue, h.2.1.ne',
      h.2.2.ne', hk, ite_false, one_mul]

/-- The model distance for the shortened legs gives back the original angle. -/
private theorem comparisonAngle_le_of_model_le {l m d l' d' : ℝ}
    (h : AngleDefined k l m d) (h' : AngleDefined k l' m d')
    (hle : oppositeLength k l' m (comparisonAngle k l m d) ≤ d') :
    comparisonAngle k l m d ≤ comparisonAngle k l' m d' := by
  let θ := comparisonAngle k l m d
  let c := oppositeLength k l' m θ
  have hθ : θ ∈ Icc 0 Real.pi := KAngles.comparisonAngleMem h
  obtain ⟨hlD, hmD, _⟩ := KAngles.sidesLtD h'.1
  have hmono := KAngles.oppositeLengthStrictMono h'.2.1 h'.2.2 hlD hmD
  have habs : |l' - m| ≤ c := by
    rw [← (KAngles.oppositeLengthEndpoints h'.2.1 h'.2.2 hlD hmD).1]
    exact hmono.monotoneOn ⟨le_rfl, Real.pi_pos.le⟩ hθ hθ.1
  obtain ⟨hl', hm', _, _, _, htri, hp⟩ := (admissibleLengths_iff _ _ _ _).1 h'.1
  have hmodel : AngleDefined k l' m c := by
    refine ⟨(admissibleLengths_iff _ _ _ _).2
      ⟨hl', hm', (abs_nonneg _).trans habs, ?_, ?_, hle.trans htri, ?_⟩, h'.2⟩
    · linarith [le_abs_self (l' - m)]
    · linarith [neg_le_abs (l' - m)]
    · exact (ENNReal.ofReal_le_ofReal (add_le_add_right hle (l' + m))).trans_lt hp
  change θ ≤ comparisonAngle k l' m d'
  exact (KAngles.comparisonAngleOppositeLength hθ hmodel).symm.le.trans
    (KAngles.comparisonAngleMonotone k l' m hmodel h' hle)

private theorem shorten_first (hU : LowerSideComparisonOn k U)
    (ha : staysThrough U a s) (hb : staysThrough U b t)
    (h : AngleDefined k s t (dist (a.point s) (b.point t)))
    (hs' : 0 < s') (hss' : s' ≤ s) :
    AngleDefined k s' t (dist (a.point s') (b.point t)) ∧
      hingeComparisonAngle k a b (s, t) ≤ hingeComparisonAngle k a b (s', t) := by
  have ha' := staysThrough_of_le ha hs' hss'
  have hsa := a.dist_point_base ⟨ha.1.1.le, ha.1.2⟩
  have hsa' := a.dist_point_base ⟨ha'.1.1.le, ha'.1.2⟩
  have htb := b.dist_point_base ⟨hb.1.1.le, hb.1.2⟩
  have hp := ((admissibleLengths_iff _ _ _ _).1 h.1).2.2.2.2.2.2
  have hstep : dist (a.point s') (a.point s) = s - s' := by
    rw [dist_point_point a ⟨ha'.1.1.le, ha'.1.2⟩ ⟨ha.1.1.le, ha.1.2⟩,
      abs_of_nonpos (sub_nonpos.mpr hss'), neg_sub]
  have hp' : ENNReal.ofReal (s' + t + dist (a.point s') (b.point t)) < 2 * D k := by
    apply lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hp
    have htri := dist_triangle (a.point s') (a.point s) (b.point t)
    rw [hstep] at htri
    linarith
  have h' := angleDefined_of_perimeter hsa' htb hs' hb.1.1 hp'
  refine ⟨h', ?_⟩
  obtain ⟨q, hq⟩ := initialSegment a ha.1
  let v : I := ⟨s' / s, (div_pos hs' ha.1.1).le, (div_le_one ha.1.1).2 hss'⟩
  have hv : (v : ℝ) * s = s' := div_mul_cancel₀ _ ha.1.1.ne'
  have hqU (r : I) : q.val r ∈ U := by
    rw [hq]
    exact ha.2 _ ⟨mul_nonneg r.property.1 ha.1.1.le, mul_le_of_le_one_left ha.1.1.le r.property.2⟩
  have hcmp := hU p (a.point s) (b.point t) q hqU (hb.2 t ⟨hb.1.1.le, le_rfl⟩)
    (by
      change ENNReal.ofReal (dist p (a.point s) + dist (a.point s) (b.point t) +
        dist (b.point t) p) < 2 * D k
      rwa [dist_comm p (a.point s), hsa, htb, add_right_comm]) v
  change sidePointDistance k (dist p (a.point s)) (dist p (b.point t))
    (dist (a.point s) (b.point t)) (v : ℝ) 1 ≤ dist (b.point t) (q.val v) at hcmp
  rw [dist_comm p (a.point s), dist_comm p (b.point t), hsa, htb,
    sidePointDistance_one h, hv, hq, hv, dist_comm (b.point t)] at hcmp
  exact comparisonAngle_le_of_model_le h h' hcmp

private theorem hingeComparisonAngle_swap (k : ℝ) (a b : GermRepresentative p) (s t : ℝ) :
    hingeComparisonAngle k a b (s, t) = hingeComparisonAngle k b a (t, s) := by
  change comparisonAngle k s t (dist (a.point s) (b.point t)) =
    comparisonAngle k t s (dist (b.point t) (a.point s))
  rw [dist_comm (b.point t), comparisonAngle_comm k s t]

theorem shorten (hU : LowerSideComparisonOn k U) (a b : GermRepresentative p)
    {s t s' t' : ℝ}
    (ha : staysThrough U a s) (hb : staysThrough U b t)
    (h : AngleDefined k s t (dist (a.point s) (b.point t)))
    (hs' : 0 < s') (hss' : s' ≤ s) (ht' : 0 < t') (htt' : t' ≤ t) :
    AngleDefined k s' t' (dist (a.point s') (b.point t')) ∧
      hingeComparisonAngle k a b (s, t) ≤ hingeComparisonAngle k a b (s', t') := by
  obtain ⟨h', hle⟩ := shorten_first hU ha hb h hs' hss'
  have hswap : AngleDefined k t s' (dist (b.point t) (a.point s')) := by
    rw [dist_comm]
    exact angleDefined_symm h'
  obtain ⟨h'', hle'⟩ := shorten_first hU hb (staysThrough_of_le ha hs' hss') hswap ht' htt'
  refine ⟨?_, hle.trans ?_⟩
  · rw [dist_comm]
    exact angleDefined_symm h''
  · rw [hingeComparisonAngle_swap k a b s' t, hingeComparisonAngle_swap k a b s' t']
    exact hle'


private theorem tendsto_sSup_image {A : Type*} {F : Filter A} {S : Set A} {f : A → ℝ}
    (hS : S.Nonempty) (hbdd : BddAbove (f '' S)) (hmem : S ∈ F)
    (hcofinal : ∀ x ∈ S, ∀ᶠ y in F, f x ≤ f y) :
    Tendsto f F (𝓝 (sSup (f '' S))) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro v hv
    obtain ⟨_, ⟨x, hx, rfl⟩, hvx⟩ := exists_lt_of_lt_csSup (hS.image f) hv
    filter_upwards [hcofinal x hx] with y hy using hvx.trans_le hy
  · intro v hv
    filter_upwards [hmem] with y hy using
      (le_csSup hbdd (mem_image_of_mem f hy)).trans_lt hv

theorem jointLimitOn (hU : LowerSideComparisonOn k U) (a b : GermRepresentative p)
    {s t : ℝ}
    (ha : staysThrough U a s) (hb : staysThrough U b t)
    (h : AngleDefined k s t (dist (a.point s) (b.point t))) :
    let θ := germAngle k a.toGerm b.toGerm
    HasHingeAngle k a b θ ∧ θ ∈ Icc 0 Real.pi ∧
      θ = sSup (hingeComparisonAngle k a b '' (Ioc 0 s ×ˢ Ioc 0 t)) ∧
      hingeComparisonAngle k a b (s, t) ≤ θ := by
  dsimp only
  let f := hingeComparisonAngle k a b
  let S := Ioc 0 s ×ˢ Ioc 0 t
  have hst : (s, t) ∈ S := ⟨⟨ha.1.1, le_rfl⟩, ⟨hb.1.1, le_rfl⟩⟩
  have hmem : S ∈ positiveArclengthPairs :=
    prod_mem_prod (Ioc_mem_nhdsGT ha.1.1) (Ioc_mem_nhdsGT hb.1.1)
  have hadm (r : ℝ × ℝ) (hr : r ∈ S) :
      AngleDefined k r.1 r.2 (dist (a.point r.1) (b.point r.2)) :=
    (shorten hU a b ha hb h hr.1.1 hr.1.2 hr.2.1 hr.2.2).1
  have hbound (r : ℝ × ℝ) (hr : r ∈ S) : f r ∈ Icc 0 Real.pi :=
    KAngles.comparisonAngleMem (hadm r hr)
  have hbdd : BddAbove (f '' S) :=
    ⟨Real.pi, by rintro _ ⟨r, hr, rfl⟩; exact (hbound r hr).2⟩
  have hlim : HasHingeAngle k a b (sSup (f '' S)) := by
    apply tendsto_sSup_image ⟨(s, t), hst⟩ hbdd hmem
    intro r hr
    have hnear : Ioc 0 r.1 ×ˢ Ioc 0 r.2 ∈ positiveArclengthPairs :=
      prod_mem_prod (Ioc_mem_nhdsGT hr.1.1) (Ioc_mem_nhdsGT hr.2.1)
    filter_upwards [hnear] with q hq
    exact (shorten hU a b (staysThrough_of_le ha hr.1.1 hr.1.2)
      (staysThrough_of_le hb hr.2.1 hr.2.2) (hadm r hr) hq.1.1 hq.1.2 hq.2.1 hq.2.2).2
  have heq : germAngle k a.toGerm b.toGerm = sSup (f '' S) :=
    germAngle_eq ((hasGermAngle_toGerm_iff k a b _).2 hlim)
  have hle := le_csSup hbdd (mem_image_of_mem f hst)
  refine ⟨heq ▸ hlim, ?_, heq, heq ▸ hle⟩
  rw [heq]
  exact ⟨(hbound _ hst).1.trans hle,
    csSup_le (⟨_, mem_image_of_mem f hst⟩) (by rintro _ ⟨r, hr, rfl⟩; exact (hbound r hr).2)⟩

theorem jointLimit (hU : LowerSideComparisonOn k U) (a b : GermRepresentative p)
    (ha : ∃ s, staysThrough U a s) (hb : ∃ t, staysThrough U b t) :
    HasHingeAngle k a b (germAngle k a.toGerm b.toGerm) ∧
      HasGermAngle k a.toGerm b.toGerm (germAngle k a.toGerm b.toGerm) := by
  obtain ⟨s, hs⟩ := ha
  obtain ⟨t, ht⟩ := hb
  let : NeBot positiveArclengthPairs := by
    unfold positiveArclengthPairs GermSpec.positiveArclengthPairs
    infer_instance
  have hrect : Ioc 0 s ×ˢ Ioc 0 t ∈ positiveArclengthPairs :=
    prod_mem_prod (Ioc_mem_nhdsGT hs.1.1) (Ioc_mem_nhdsGT ht.1.1)
  have hnear : ∀ᶠ r in positiveArclengthPairs, r ∈ Ioc 0 s ×ˢ Ioc 0 t := hrect
  obtain ⟨r, hr, _, _, hadm⟩ := (hnear.and (eventually_admissible_hingeComparisonAngle k a b)).exists
  have hlim := (jointLimitOn hU a b (staysThrough_of_le hs hr.1.1 hr.1.2)
    (staysThrough_of_le ht hr.2.1 hr.2.2) hadm).1
  exact ⟨hlim, (hasGermAngle_toGerm_iff k a b _).2 hlim⟩

private theorem oneLegLimit {f : ℝ → ℝ} {R θ : ℝ} (hR : 0 < R)
    (hupper : ∀ r ∈ Ioc 0 R, f r ≤ θ)
    (hmono : ∀ r ∈ Ioc 0 R, ∀ q ∈ Ioc 0 r, f r ≤ f q) :
    Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (sSup (f '' Ioc 0 R))) ∧ sSup (f '' Ioc 0 R) ≤ θ := by
  have hRmem : R ∈ Ioc 0 R := ⟨hR, le_rfl⟩
  have hub : θ ∈ upperBounds (f '' Ioc 0 R) := by
    rintro _ ⟨r, hr, rfl⟩
    exact hupper r hr
  refine ⟨tendsto_sSup_image ⟨R, hRmem⟩ ⟨θ, hub⟩ (Ioc_mem_nhdsGT hR) ?_,
    csSup_le ⟨f R, mem_image_of_mem f hRmem⟩ hub⟩
  intro r hr
  filter_upwards [Ioc_mem_nhdsGT hr.1] with q hq using hmono r hr q hq

theorem oneLegLimits (hU : LowerSideComparisonOn k U) (a b : GermRepresentative p)
    {s t : ℝ}
    (ha : staysThrough U a s) (hb : staysThrough U b t)
    (h : AngleDefined k s t (dist (a.point s) (b.point t))) :
    let f := fun r => hingeComparisonAngle k a b (r, t)
    let g := fun r => hingeComparisonAngle k a b (s, r)
    let θ := germAngle k a.toGerm b.toGerm
    (Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (sSup (f '' Ioc 0 s))) ∧ sSup (f '' Ioc 0 s) ≤ θ) ∧
    (Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (sSup (g '' Ioc 0 t))) ∧ sSup (g '' Ioc 0 t) ≤ θ) := by
  dsimp only
  constructor
  · refine oneLegLimit ha.1.1 (fun r hr => ?_) (fun r hr q hq => ?_)
    · have h' := (shorten_first hU ha hb h hr.1 hr.2).1
      exact (jointLimitOn hU a b (staysThrough_of_le ha hr.1 hr.2) hb h').2.2.2
    · have h' := (shorten_first hU ha hb h hr.1 hr.2).1
      exact (shorten_first hU (staysThrough_of_le ha hr.1 hr.2) hb h' hq.1 hq.2).2
  · refine oneLegLimit hb.1.1 (fun r hr => ?_) (fun r hr q hq => ?_)
    · have h' := (shorten hU a b ha hb h ha.1.1 le_rfl hr.1 hr.2).1
      exact (jointLimitOn hU a b ha (staysThrough_of_le hb hr.1 hr.2) h').2.2.2
    · have h' := (shorten hU a b ha hb h ha.1.1 le_rfl hr.1 hr.2).1
      exact (shorten hU a b ha (staysThrough_of_le hb hr.1 hr.2) h' ha.1.1 le_rfl hq.1 hq.2).2

end Geo05.HingeMono
