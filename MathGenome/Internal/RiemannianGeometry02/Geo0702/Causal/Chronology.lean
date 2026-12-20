import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.Chronology
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.Relations
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.LocalReach
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.NormalNeighborhoods
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace Geo0702.Causal.Chronology

open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.MapData
open SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open SmoothManifolds.PathIntegrationData (Subdivision SmoothOnInterval sideAt)
open P202.ConnectionData P202.GeodesicData P202.MetricData P202.ExponentialData
open _root_.Geo0701.PseudoMetricData.Specs (IsLeviCivita)
open Specs.Geo0702.Causal.Chronology Specs.Geo0702.Causal.NormalData
open Set Filter
open scoped Topology

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
  {g : LorentzMetric S} {o : TimeOrientation g} {X : Spacetime S}
  {C : Connection (tangentBundle S)} {F : CurveFamily (Phase S)} {U : Set M}
  {a b : ℝ} {c : ℝ → M} {p q : M}

open private locallyLipschitz_const timelike_congr from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.ArcRules
open private future_isTimelike from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.RadialInequality
open private future_closed future_of_closed_energy_neg geodesic_velocity geodesic_closed
  geodesic_sq segment_in_interval past_centers from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.LocalReach

private theorem chronological_iff_arc :
    Chronological X p q ↔
      ∃ (a b : ℝ) (c : ℝ → M), IsFutureTimelikeOn X.timeOrientation c a b ∧
        c a = p ∧ c b = q := by
  constructor
  · rintro ⟨a, b, γ, hγ⟩
    refine ⟨a, b, IccExtend γ.val.ordered γ.val.toFun, hγ, ?_, ?_⟩
    · rw [IccExtend_of_mem _ _ (left_mem_Icc.mpr γ.val.ordered)]
      exact γ.property.1
    · rw [IccExtend_of_mem _ _ (right_mem_Icc.mpr γ.val.ordered)]
      exact γ.property.2
  · rintro ⟨a, b, c, hc, ha, hb⟩
    let d := IccExtend hc.1.le (fun t : Icc a b => c t.val)
    have he : EqOn d c (Icc a b) := fun t ht => IccExtend_of_mem _ _ ht
    have hd := timelike_congr hc he
    have hs : SmoothManifolds.PathIntegrationData.PiecewiseSmoothOn S d a b := by
      obtain ⟨hab, hcont, s, hs⟩ := hd
      exact ⟨hab.le, hcont, s, fun i hi => (hs i hi).1⟩
    exact ⟨a, b, ⟨⟨hc.1.le, fun t => c t.val, hs⟩, ha, hb⟩, hd⟩

private theorem TimelikeReachableIn.chronological
    (h : TimelikeReachableIn X.timeOrientation U p q) : Chronological X p q := by
  obtain ⟨a, b, c, hc, _, ha, hb⟩ := h
  exact chronological_iff_arc.mpr ⟨a, b, c, hc, ha, hb⟩

theorem causal_reflexive : CausalReflexiveType.{u} := by
  intro n M inst S X p
  refine ⟨0, 0, fun _ => p, ⟨le_rfl, locallyLipschitz_const p _, ?_⟩, rfl, rfl⟩
  simp

theorem causal_transitive : CausalTransitiveType.{u} := by
  intro n M inst S X p q r
  rintro ⟨a, b, c, hc, ha, hb⟩ ⟨l, u, d, hd, hl, hu⟩
  let z := b + (u - l)
  have hbz : b ≤ z := by dsimp [z]; linarith [hd.1]
  have h₁ : (1 : ℝ) * b + (l - b) = l := by ring
  have h₂ : 1 * z + (l - b) = u := by dsimp [z]; ring
  have hd' := (causal_affine (l := b) (r := z) (m := 1) (k := l - b)
    hbz one_pos (by rwa [h₁, h₂])).1
  have hmatch : c b = d (1 * b + (l - b)) := by rw [h₁, hb, hl]
  refine ⟨a, z, Specs.Geo0702.Causal.ArcRules.join c (fun t => d (1 * t + (l - b))) b,
    causal_join hc hd' hmatch, ?_, ?_⟩
  · simpa [Specs.Geo0702.Causal.ArcRules.join, hc.1] using ha
  · by_cases h : z ≤ b
    · have he := le_antisymm h hbz
      have hlu : l = u := by linarith [show z = b + (u - l) from rfl]
      rw [Specs.Geo0702.Causal.ArcRules.join, ite_eq_left h, he, hmatch, h₁, hlu, hu]
    · rw [Specs.Geo0702.Causal.ArcRules.join, ite_eq_right h, h₂, hu]

theorem chronological_transitive : ChronologicalTransitiveType.{u} := by
  intro n M inst S X p q r h₁ h₂
  obtain ⟨a, b, c, hc, ha, hb⟩ := chronological_iff_arc.mp h₁
  obtain ⟨l, u, d, hd, hl, hu⟩ := chronological_iff_arc.mp h₂
  let z := b + (u - l)
  have hbz : b < z := by dsimp [z]; linarith [hd.1]
  have he₁ : (1 : ℝ) * b + (l - b) = l := by ring
  have he₂ : 1 * z + (l - b) = u := by dsimp [z]; ring
  have hd' := timelike_affine (l := b) (r := z) (m := 1) (k := l - b)
    hbz one_pos (by rwa [he₁, he₂])
  have hmatch : c b = d (1 * b + (l - b)) := by rw [he₁, hb, hl]
  apply chronological_iff_arc.mpr
  refine ⟨a, z, Specs.Geo0702.Causal.ArcRules.join c (fun t => d (1 * t + (l - b))) b,
    timelike_join hc hd' hmatch, ?_, ?_⟩
  · simpa [Specs.Geo0702.Causal.ArcRules.join, hc.1.le] using ha
  · rw [Specs.Geo0702.Causal.ArcRules.join, ite_eq_right hbz.not_ge, he₂, hu]

theorem chronological_causal : ChronologicalCausalType.{u} := by
  intro n M inst S X p q h
  obtain ⟨a, b, c, hc, ha, hb⟩ := chronological_iff_arc.mp h
  exact ⟨a, b, c, (timelike_positive_length hc).1, ha, hb⟩

private theorem future_log_of_local_chronology (N : ConvexNormalNeighborhood C F U)
    (hC : IsLeviCivita g.toPseudoMetric C) (p q : U)
    (h : TimelikeReachableIn o U p q) : N.log p q ∈ o.future p := by
  obtain ⟨a, b, c, hc, hm, ha, hb⟩ := h
  obtain ⟨hcausal, hpos⟩ := timelike_positive_length hc
  obtain ⟨hcone, hlen⟩ := LocalReach.causal_comparison N o hC c a b hcausal hm
  have hcone' := hcone b (right_mem_Icc.mpr hcausal.1)
  rw [ha, hb] at hcone' hlen
  exact future_of_closed_energy_neg o hcone' (neg_pos.mp (Real.sqrt_pos.mp (hpos.trans_le hlen)))

/-- A smoothly defined arc with ordinary intrinsic velocity has the same
velocity when tested from either side at an endpoint. -/
private theorem represents_velocity {t : ℝ} {v : TangentSpace S (c t)}
    (hs : CurveSmoothAt S (c t) .twoSided (fun h => c (t + h)))
    (hv : P202.CurveData.HasVelocityAt S c t v) (side : CurveSide) :
    CurveRepresentsDerivation S (c t) side (fun h => c (t + h)) v := by
  obtain ⟨D, hD⟩ := (SmoothManifolds.smooth_curve_defines_derivation
    S (c t) .twoSided (fun h => c (t + h)) hs).exists
  have hvel : P202.CurveData.HasVelocityAt S c t D := by
    obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 (c t)
    refine ⟨hv.1, e, he, hp, hasDerivAt_pi.mpr fun i => ?_⟩
    obtain ⟨xs, hxs, hx⟩ := (tangentStructure S).fiberCoordinates.isCoordinates e he (c t) hp
    rw [hx]
    exact SmoothManifolds.PathIntegration.represented_hasDerivAt S c t D hD
      (xs i) _ (hxs i).symm
  have heq := (P202.Geometry.PiecewiseCurves.velocity_eq hv).symm.trans
    (P202.Geometry.PiecewiseCurves.velocity_eq hvel)
  subst D
  have hfilter : 𝓝[curveParameterSet side] (0 : ℝ) ≤ 𝓝[curveParameterSet .twoSided] 0 := by
    apply nhdsWithin_mono
    exact subset_univ _
  refine ⟨⟨hs.1, hs.2.1.mono (subset_univ _), fun e he hp => ?_⟩, fun k f hf => ?_⟩
  · obtain ⟨W, hW, h0, H, hH, heq⟩ := hs.2.2 e he hp
    exact ⟨W, hW, h0, H, hH, heq.filter_mono hfilter⟩
  · have hd := hD.2 k f hf
    change HasDerivWithinAt _ _ univ 0 at hd
    exact hd.mono (subset_univ _)

private theorem geodesic_timelike (N : ConvexNormalNeighborhood C F U)
    (hC : IsLeviCivita g.toPseudoMetric C) {w : Phase S}
    (hw : w.2 ∈ o.future w.1) {a b : ℝ} (hab : a < b)
    (hI : Icc a b ⊆ (F.interval w).carrier) :
    IsFutureTimelikeOn o (fun t => (F.curve w t).1) a b := by
  let c : ℝ → M := fun t => (F.curve w t).1
  have hv (t : ℝ) (ht : t ∈ Icc a b) :
      P202.CurveData.HasVelocityAt S c t (F.curve w t).2 :=
    geodesic_velocity (N.maximalFamily w).2.2.1 (hI ht)
  have hcont : ContinuousOn c (Icc a b) :=
    fun t ht => (hv t ht).1.continuousWithinAt
  have hs (t : ℝ) (ht : t ∈ Icc a b) :
      CurveSmoothAt S (c t) .twoSided (fun h => c (t + h)) := by
    have hpos : PositionSmoothAt S F (t, w) :=
      ((Geo0701.C0105.domain_open_smooth S C F N.maximalFamily).2 (t, w) (hI ht)).2
    have hparam : Continuous (fun h : ℝ => t + h) := continuous_const.add continuous_id
    have htend : Tendsto (fun h : ℝ => t + h) (𝓝 0) (𝓝 t) := by
      have hh := hparam.continuousAt (x := 0)
      change Tendsto (fun h : ℝ => t + h) (𝓝 0) (𝓝 (t + 0)) at hh
      simpa only [add_zero] using hh
    have hcs : ContinuousAt (fun h => c (t + h)) 0 := by
      change Tendsto (fun h => c (t + h)) (𝓝 0) (𝓝 (c (t + 0)))
      rw [add_zero]
      exact (hv t ht).1.tendsto.comp htend
    refine ⟨by simp, hcs.continuousWithinAt, fun d hd hp => ?_⟩
    obtain ⟨e, he, hw⟩ := (phaseManifold S).smoothStructure.property.1.1 w
    obtain ⟨W, hW, htw, H, hH, heq⟩ := hpos.2 e he d hd hw hp
    let f : ℝ → ℝ × Euclidean (n + n) := fun h => (t + h, (e w).val)
    have hf : ContDiff ℝ (⊤ : ℕ∞) f :=
      (contDiff_const.add contDiff_id).prodMk contDiff_const
    have hpre : IsOpen (f ⁻¹' W) := hW.preimage hf.continuous
    have hmem : 0 ∈ f ⁻¹' W := by simpa [f] using htw
    refine ⟨f ⁻¹' W, hpre, hmem, H ∘ f, hH.comp hf.contDiffOn (fun _ h => h), ?_⟩
    change _ =ᶠ[𝓝[univ] (0 : ℝ)] _
    rw [nhdsWithin_univ]
    have hpair : Tendsto (fun h : ℝ => (t + h, w)) (𝓝 0) (𝓝 (t, w)) :=
      htend.prodMk_nhds tendsto_const_nhds
    exact (heq.comp_tendsto hpair).symm
  let s : Subdivision a b :=
    ⟨1, fun i => if i = 0 then a else b, by simp, by simp, by
      intro i hi j hj hij
      have hi' : i = 0 := by have := hj.2; omega
      have hj' : j = 1 := by have := hj.2; omega
      simpa [hi', hj'] using hab⟩
  refine ⟨hab, hcont, s, fun i hi => ?_⟩
  have hi' : i = 0 := by change i < 1 at hi; omega
  subst i
  change SmoothOnInterval S c a b ∧ _
  refine ⟨⟨hab.le, hcont, fun t ht _ => (represents_velocity (hs t ht) (hv t ht) _).1⟩,
    fun t ht => ⟨(F.curve w t).2, ?_, represents_velocity (hs t ht) (hv t ht) _⟩⟩
  apply future_of_closed_energy_neg o (geodesic_closed N o (future_closed o hw) hC (hI ht))
  have hwneg := (future_isTimelike o hw).2
  exact (geodesic_sq N hC (hI ht)).trans_lt hwneg

theorem local_chronology : LocalChronologyType.{u} := by
  intro n M inst S g C F U N o hC p q
  refine ⟨future_log_of_local_chronology N hC p q, fun hv => ?_⟩
  have hseg := N.segment p p.property q q.property
  exact ⟨0, 1, _, geodesic_timelike N hC hv zero_lt_one (segment_in_interval N p q),
    hseg.2.2.1, hseg.1, hseg.2.1⟩

theorem nearby_timelike : NearbyTimelikeType.{u} := by
  intro n M inst S X p
  obtain ⟨h, C, F, hC, hF, hN⟩ := NormalNeighborhoods.exists_normal_neighborhoods X
  obtain ⟨U, N, hp, _, _, hinv, _⟩ := hN p univ isOpen_univ (mem_univ _)
  let o := X.timeOrientation
  have hzero : N.log p p = 0 := by
    have hz := (hinv ⟨p, hp⟩).2.2 (N.fiberZero p hp)
    change N.log p (fiberExponential F p 0) = 0 at hz
    rwa [(P202.Geometry.ExponentialNormalCoordinates.zero_section S C F hF p).2] at hz
  have hloop : N.log p p ∉ o.future p := by
    intro hv
    exact (future_isTimelike o hv).1 hzero
  refine ⟨?_, ?_⟩
  · apply closure_mono _ (past_centers N o hC ⟨p, hp⟩)
    intro x hx
    refine ⟨TimelikeReachableIn.chronological
      ((local_chronology N o hC ⟨x, hx.1⟩ ⟨p, hp⟩).mpr hx.2), ?_⟩
    rintro rfl
    exact hloop hx.2
  · obtain ⟨v, hv, he⟩ := o.component p
    have hvf : v ∈ o.future p := by
      rw [he]
      exact @mem_connectedComponentIn _ (Specs.Geo0702.Causal.Conventions.fiberTopology S p) v _ hv
    let w : Phase S := ⟨p, v⟩
    let c : ℝ → M := fun t => (F.curve w t).1
    have hmax := hF w
    have hc0 : c 0 = p := congrArg (fun z : Phase S => z.1) hmax.2.1
    have hcont : ContinuousAt c 0 := (geodesic_velocity hmax.2.2.1 hmax.1).1
    have hnear : (F.interval w).carrier ∩ c ⁻¹' U ∈ 𝓝[≥] (0 : ℝ) :=
      nhdsWithin_le_nhds (inter_mem ((F.interval w).isOpen.mem_nhds hmax.1)
        (hcont (N.isOpen.mem_nhds (hc0 ▸ hp))))
    obtain ⟨r, hr, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp hnear
    have hlim : Tendsto c (𝓝[>] (0 : ℝ)) (𝓝 p) :=
      hc0 ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds
    apply mem_closure_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsGT hr] with t ht
    have hsmall : Icc (0 : ℝ) t ⊆ (F.interval w).carrier ∩ c ⁻¹' U :=
      (Icc_subset_Icc_right ht.2.le).trans hsub
    have hreach : TimelikeReachableIn o U p (c t) :=
      ⟨0, t, c, geodesic_timelike N hC hvf ht.1 (fun _ hu => (hsmall hu).1),
        fun _ hu => (hsmall hu).2, hc0, rfl⟩
    refine ⟨TimelikeReachableIn.chronological hreach, fun he => hloop ?_⟩
    have hct : c t ∈ U := (hsmall (right_mem_Icc.mpr ht.1.le)).2
    have hlog := (local_chronology N o hC ⟨p, hp⟩ ⟨c t, hct⟩).mp hreach
    change N.log p (c t) ∈ o.future p at hlog
    simpa only [show c t = p from he] using hlog

private theorem local_chronology_open (N : ConvexNormalNeighborhood C F U)
    (hC : IsLeviCivita g.toPseudoMetric C) :
    IsOpen {z : M × M | TimelikeReachableIn o U z.1 z.2} := by
  let L : M × M → Phase S := fun z => ⟨z.1, N.log z.1 z.2⟩
  have hL : ContinuousOn L (U ×ˢ U) :=
    fun z hz => (N.logSmooth z hz).1.continuousWithinAt
  have he : {z : M × M | TimelikeReachableIn o U z.1 z.2} =
      (U ×ˢ U) ∩ L ⁻¹' {v : Phase S | v.2 ∈ o.future v.1} := by
    ext z
    constructor
    · intro hz
      have hm : z.1 ∈ U ∧ z.2 ∈ U := by
        obtain ⟨a, b, c, hc, hcU, ha, hb⟩ := hz
        exact ⟨ha ▸ hcU (left_mem_Icc.mpr hc.1.le), hb ▸ hcU (right_mem_Icc.mpr hc.1.le)⟩
      exact ⟨hm, (local_chronology N o hC ⟨z.1, hm.1⟩ ⟨z.2, hm.2⟩).mp hz⟩
    · rintro ⟨hz, hv⟩
      exact (local_chronology N o hC ⟨z.1, hz.1⟩ ⟨z.2, hz.2⟩).mpr hv
  rw [he]
  exact hL.isOpen_inter_preimage (N.isOpen.prod N.isOpen) o.open_future

theorem chronological_open : ChronologicalOpenType.{u} := by
  intro n M inst S X
  obtain ⟨h, C, F, hC, _, hN⟩ := NormalNeighborhoods.exists_normal_neighborhoods X
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨p, q⟩ hpq
  obtain ⟨a, b, c, hc, ha, hb⟩ := chronological_iff_arc.mp hpq
  obtain ⟨U, N, hp, _, _, _, _⟩ := hN p univ isOpen_univ (mem_univ _)
  obtain ⟨V, K, hq, _, _, _, _⟩ := hN q univ isOpen_univ (mem_univ _)
  have hab := hc.1
  have hneara : c ⁻¹' U ∈ 𝓝[Icc a b] a :=
    hc.2.1 a (left_mem_Icc.mpr hab.le) (N.isOpen.mem_nhds (ha ▸ hp))
  have hnearb : c ⁻¹' V ∈ 𝓝[Icc a b] b :=
    hc.2.1 b (right_mem_Icc.mpr hab.le) (K.isOpen.mem_nhds (hb ▸ hq))
  obtain ⟨A, hA, hAsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hneara
  obtain ⟨B, hB, hBsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hnearb
  obtain ⟨al, ar, harange, har⟩ := mem_nhds_iff_exists_Ioo_subset.mp hA
  obtain ⟨bl, br, hbrange, hbl⟩ := mem_nhds_iff_exists_Ioo_subset.mp hB
  obtain ⟨r, hral, hrar⟩ : ∃ r, a < r ∧ r < min ar ((a + b) / 2) :=
    exists_between (lt_min harange.2 (by linarith))
  obtain ⟨s, hsbl, hsbr⟩ : ∃ s, max bl ((a + b) / 2) < s ∧ s < b :=
    exists_between (max_lt hbrange.1 (by linarith))
  have hrs : r < s := ((lt_min_iff.mp hrar).2).trans ((max_lt_iff.mp hsbl).2)
  have hfirst : TimelikeReachableIn X.timeOrientation U p (c r) := by
    refine ⟨a, r, c, timelike_restrict hc le_rfl hral (hrs.trans hsbr).le,
      fun t ht => hAsub ⟨har ⟨harange.1.trans_le ht.1,
        ht.2.trans_lt (lt_min_iff.mp hrar).1⟩, ht.1, ht.2.trans (hrs.trans hsbr).le⟩, ha, rfl⟩
  have hlast : TimelikeReachableIn X.timeOrientation V (c s) q := by
    refine ⟨s, b, c, timelike_restrict hc (hral.trans hrs).le hsbr le_rfl,
      fun t ht => hBsub ⟨hbl ⟨((max_lt_iff.mp hsbl).1).trans_le ht.1,
        ht.2.trans_lt hbrange.2⟩, (hral.trans hrs).le.trans ht.1, ht.2⟩, rfl, hb⟩
  have hmiddle : Chronological X (c r) (c s) :=
    chronological_iff_arc.mpr
      ⟨r, s, c, timelike_restrict hc hral.le hrs hsbr.le, rfl, rfl⟩
  let P : Set M := {x | TimelikeReachableIn X.timeOrientation U x (c r)}
  let Q : Set M := {y | TimelikeReachableIn X.timeOrientation V (c s) y}
  have hP : IsOpen P := (local_chronology_open (o := X.timeOrientation) N hC).preimage
    (continuous_id.prodMk continuous_const)
  have hQ : IsOpen Q := (local_chronology_open (o := X.timeOrientation) K hC).preimage
    (continuous_const.prodMk continuous_id)
  apply mem_of_superset ((hP.prod hQ).mem_nhds (show (p, q) ∈ P ×ˢ Q from ⟨hfirst, hlast⟩))
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  exact chronological_transitive X
    (chronological_transitive X (TimelikeReachableIn.chronological hx) hmiddle)
    (TimelikeReachableIn.chronological hy)

end Geo0702.Causal.Chronology
