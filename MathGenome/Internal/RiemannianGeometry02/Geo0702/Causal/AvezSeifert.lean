import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.AvezSeifert
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.Attainment
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.AffineGluing
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace Geo0702.Causal

open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.TangentData
  SmoothManifolds.TangentBundleData SmoothManifolds.PathIntegrationData
  SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.CurveData P202.GeodesicData P202.MetricData
  P202.SecondVariationData
open Geo0701.PseudoMetricData.Specs (IsLeviCivita)
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.Relations
  Specs.Geo0702.Causal.GlobalHyperbolicity Specs.Geo0702.Causal.FiniteSeparation
  Specs.Geo0702.Causal.ArcRules Specs.Geo0702.Causal.ArcLength
  Specs.Geo0702.Causal.NormalData Specs.Geo0702.Causal.AffineGluing
  Specs.Geo0702.Causal.AvezSeifert
open Set MeasureTheory
open Filter hiding join
open scoped Topology

open private join_left join_right integral_congr_Ioo lorentzianSpeed_congr
  timelike_congr from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.ArcRules
open private length_nonneg closed_energy_nonpos future_of_closed_energy_neg
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.LocalReach
open private singleSubdivision from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Base

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
  {X : Spacetime S} {h : RiemannianMetric S} {C : Connection (tangentBundle S)}

private theorem length_congr_on {c d : ℝ → M} {a b : ℝ}
    (hc : IsFutureCausalOn X.timeOrientation c a b) (he : EqOn c d (Icc a b)) :
    lorentzianLength X.metric.toPseudoMetric c a b =
      lorentzianLength X.metric.toPseudoMetric d a b := by
  apply integral_congr_Ioo hc.1
  filter_upwards [hc.2.2, ae_restrict_mem measurableSet_Ioo] with t hv ht
  exact lorentzianSpeed_congr hv.1
    (mem_of_superset (Icc_mem_nhds ht.1 ht.2) (fun _ hs => he hs))

private theorem length_split {c : ℝ → M} {a b z : ℝ}
    (hc : IsFutureCausalOn X.timeOrientation c a z) (hab : a ≤ b) (hbz : b ≤ z) :
    lorentzianLength X.metric.toPseudoMetric c a z =
      lorentzianLength X.metric.toPseudoMetric c a b +
        lorentzianLength X.metric.toPseudoMetric c b z := by
  have hi := (speeds_intervalIntegrable hc.1 hc.2.1).2 X.metric
  have hi₁ := hi.mono_set (by rw [uIcc_of_le hab, uIcc_of_le hc.1]; exact Icc_subset_Icc_right hbz)
  have hi₂ := hi.mono_set (by rw [uIcc_of_le hbz, uIcc_of_le hc.1]; exact Icc_subset_Icc_left hab)
  exact (intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂).symm

private theorem length_joined {c d : ℝ → M} {a b z : ℝ}
    (hc : IsFutureCausalOn X.timeOrientation c a b)
    (hd : IsFutureCausalOn X.timeOrientation d b z) (he : c b = d b) :
    lorentzianLength X.metric.toPseudoMetric (join c d b) a z =
      lorentzianLength X.metric.toPseudoMetric c a b +
        lorentzianLength X.metric.toPseudoMetric d b z := by
  have hj := causal_join hc hd he
  rw [length_split hj hc.1 hd.1,
    length_congr_on (causal_restrict hj le_rfl hc.1 hd.1) join_left,
    length_congr_on (causal_restrict hj hc.1 hd.1 le_rfl) (join_right he)]

/-- Splicing in the radial connector preserves the endpoints and the lengths
of the prefix and suffix. Global maximality therefore forces radial equality. -/
private theorem locally_maximal_of_maximal {d : ℝ → M} {L : ℝ} (hL : 0 < L)
    (hd : IsFutureCausalOn X.timeOrientation d 0 L)
    (hC : IsLeviCivita X.metric.toPseudoMetric C)
    (hmax : ∀ (e : ℝ → M), IsFutureCausalOn X.timeOrientation e 0 L →
      e 0 = d 0 → e L = d L →
      lorentzianLength X.metric.toPseudoMetric e 0 L ≤
        lorentzianLength X.metric.toPseudoMetric d 0 L)
    {F : CurveFamily (Phase S)}
    (hnormal : ∀ x : M, ∃ (U : Set M) (_N : ConvexNormalNeighborhood C F U),
      x ∈ U ∧ IsInTimeChart X.timeOrientation h U) :
    LocallyMaximizesRadialLength X h C d L := by
  intro t ht
  obtain ⟨U, N, htU, hchart⟩ := hnormal (d t)
  have hneigh : d ⁻¹' U ∈ 𝓝[Icc 0 L] t :=
    hd.2.1.1 t ht (N.isOpen.mem_nhds htU)
  obtain ⟨W, hWt, hW⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hneigh
  obtain ⟨x, y, _, hxy, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds hWt
  let l := max x 0
  let r := min y L
  have hl : 0 ≤ l := le_max_right _ _
  have hr : r ≤ L := min_le_right _ _
  have hlr : l < r := by
    obtain ⟨hxt, hty⟩ := Icc_mem_nhds_iff.mp hxy
    have hxy' := hxt.trans hty
    exact max_lt (lt_min hxy' (hxt.trans_le ht.2)) (lt_min (ht.1.trans_lt hty) hL)
  have hinterval : Icc l r = Icc x y ∩ Icc 0 L := Icc_inter_Icc.symm
  have hmap : MapsTo d (Icc l r) U := by
    rw [hinterval]
    exact fun _ hs => hW ⟨hsub hs.1, hs.2⟩
  refine ⟨l, r, hl, hlr, hr, ?_, U, F, N, hchart, hmap, ?_⟩
  · rw [hinterval]
    exact inter_mem (nhdsWithin_le_nhds hxy) self_mem_nhdsWithin
  have hmid := causal_restrict hd hl hlr.le hr
  obtain ⟨hlog, hle⟩ := LocalReach.causal_comparison N X.timeOrientation hC d l r hmid hmap
  let p : U := ⟨d l, hmap (left_mem_Icc.mpr hlr.le)⟩
  let q : U := ⟨d r, hmap (right_mem_Icc.mpr hlr.le)⟩
  obtain ⟨hg, _, hg₀, hg₁, hgl⟩ := LocalReach.radial_connector N X.timeOrientation hC p q
    (hlog r (right_mem_Icc.mpr hlr.le))
  let g : ℝ → M := fun s => (F.curve ⟨p.val, N.log p q⟩ s).1
  change IsFutureCausalOn X.timeOrientation g 0 1 at hg
  let m := (r - l)⁻¹
  let k := -(m * l)
  have hml : m * l + k = 0 := add_neg_cancel _
  have hmr : m * r + k = 1 := by
    change (r - l)⁻¹ * r + -((r - l)⁻¹ * l) = 1
    rw [← sub_eq_add_neg, ← mul_sub, inv_mul_cancel₀ (sub_ne_zero.mpr hlr.ne')]
  have hpos : 0 < m := inv_pos.mpr (sub_pos.mpr hlr)
  have hg' : IsFutureCausalOn X.timeOrientation g (m * l + k) (m * r + k) := by
    rwa [hml, hmr]
  let e : ℝ → M := fun t => g (m * t + k)
  obtain ⟨he, hel, _⟩ := causal_affine hlr.le hpos hg'
  change IsFutureCausalOn X.timeOrientation e l r at he
  rw [hml, hmr] at hel
  change lorentzianLength X.metric.toPseudoMetric e l r =
    lorentzianLength X.metric.toPseudoMetric g 0 1 at hel
  change lorentzianLength X.metric.toPseudoMetric g 0 1 =
    Real.sqrt (-Specs.Geo0702.Causal.NormalData.ConvexNormalNeighborhood.logEnergy N
      X.metric.toPseudoMetric (d l) (d r)) at hgl
  have heₗ : e l = d l := by change g (m * l + k) = d l; rw [hml]; exact hg₀
  have heᵣ : e r = d r := by change g (m * r + k) = d r; rw [hmr]; exact hg₁
  have hpre := causal_restrict hd le_rfl hl (hlr.le.trans hr)
  have hpost := causal_restrict hd (hl.trans hlr.le) hr le_rfl
  let f := join d e l
  have hf := causal_join hpre he heₗ.symm
  have hfr : f r = d r := (join_right heₗ.symm (right_mem_Icc.mpr hlr.le)).trans heᵣ
  have hf₀ : f 0 = d 0 := join_left (left_mem_Icc.mpr hl)
  have hedge := hmax (join f d r) (causal_join hf hpost hfr)
    ((join_left (left_mem_Icc.mpr (hl.trans hlr.le))).trans hf₀)
    (join_right hfr (right_mem_Icc.mpr hr))
  rw [length_joined hf hpost hfr, length_joined hpre he heₗ.symm, hel, hgl,
    length_split hd (hl.trans hlr.le) hr,
    length_split (causal_restrict hd le_rfl (hl.trans hlr.le) hr) hl hlr.le] at hedge
  exact le_antisymm hle (le_of_add_le_add_left (le_of_add_le_add_right hedge))

private theorem separation_lower_bound {c : ℝ → M} {a b : ℝ} {p q : M}
    (hc : IsFutureCausalOn X.timeOrientation c a b) (hp : c a = p) (hq : c b = q) :
    ENNReal.ofReal (lorentzianLength X.metric.toPseudoMetric c a b) ≤ timeSeparation X p q := by
  exact le_sSup ⟨a, b, c, hc, hp, hq, rfl⟩

private theorem separation_positive {p q : M} (hpq : Chronological X p q) :
    0 < timeSeparation X p q := by
  obtain ⟨a, b, c, hc⟩ := hpq
  obtain ⟨hcausal, hlength⟩ := timelike_positive_length hc
  exact (ENNReal.ofReal_pos.mpr hlength).trans_le
    (separation_lower_bound hcausal
      ((IccExtend_val c.val.ordered c.val.toFun ⟨a, left_mem_Icc.mpr c.val.ordered⟩).trans c.property.1)
      ((IccExtend_val c.val.ordered c.val.toFun ⟨b, right_mem_Icc.mpr c.val.ordered⟩).trans c.property.2))

open SmoothManifolds.PathIntegration
  (add_tendsto_interval velocity_coordinates_within velocity_spec smoothOnInterval_congr
    piecewiseSmoothOn_of_smoothPieces)
open P202.Geometry.PiecewiseCurves (hasVelocityWithinAt_coordinates)
open P202.Geometry.FirstVariation (segmentVelocity_spec segmentVelocity_eq_velocity)

/-- The open phase extension gives smooth ambient chart representatives,
which also serve as the one-sided representatives at the closed endpoints. -/
private theorem affine_smooth_on {T : ℝ} {γ : ℝ → M} (hT : 0 < T)
    (hγ : IsAffineGeodesicSegment C γ 0 T) : SmoothOnInterval S γ 0 T := by
  obtain ⟨I, z, hsub, hz, he⟩ := (Geo0701.GeodesicSegments.affine_iff_extension C γ hT).mp hγ
  let c : ℝ → M := fun t => (z t).1
  have he' : EqOn γ c (Icc 0 T) := fun t ht => (congrArg Sigma.fst (he ht)).symm
  apply smoothOnInterval_congr S c γ _ he'
  obtain ⟨G, _, hbridge⟩ := P202.Geometry.GeodesicIVP.spray_exists S C
  have hz' := (hbridge I z).mpr hz
  have hc : ContinuousOn c I.carrier := fun t ht => (hz t ht).1.1.mono (subset_univ _)
  refine ⟨hT.le, hc.mono hsub, fun t ht _ => ?_⟩
  have htrans := add_tendsto_interval hT ht
  refine ⟨by simp, ?_, ?_⟩
  · have hc' : Tendsto c (𝓝[Icc 0 T] t) (𝓝 (c t)) := hc.mono hsub t ht
    have hh := Tendsto.comp hc' htrans
    simpa only [ContinuousWithinAt, Function.comp_def, add_zero] using hh
  ·
    intro e he hp
    let V := I.carrier ∩ c ⁻¹' e.source
    have hV : IsOpen V := hc.isOpen_inter_preimage I.isOpen e.open_source
    have htV : t ∈ V := ⟨hsub ht, hp⟩
    have hcd : ContDiffOn ℝ (⊤ : ℕ∞) (fun s => (e (c s)).val) V := by
      intro s hs
      have hsI : s ∈ I.carrier := hs.1
      have hse : (z s).1 ∈ e.source := hs.2
      let d := (tangentStructure S).chart e he
      have hd := SmoothManifolds.TangentBundle.chart_mem S (tangentStructure S) e he
      have hds : z s ∈ d.source := by
        simpa only [d, (tangentStructure S).chart_source, projection, mem_preimage] using hse
      let L := (tangentStructure S).productCoordinates.linearEquiv.toContinuousLinearEquiv
      have hcoord : ContDiffAt ℝ (⊤ : ℕ∞) (fun r => (L.symm (d (z r)).val).1) s :=
        (L.symm.contDiff.contDiffAt.comp s (hz'.2 s hsI d hd hds).1).fst
      apply ContDiffAt.contDiffWithinAt
      apply hcoord.congr_of_eventuallyEq
      filter_upwards [hV.mem_nhds hs] with r hr
      have hre : (z r).1 ∈ e.source := hr.2
      change (e (z r).1).val = (L.symm (d (z r)).val).1
      rw [(tangentStructure S).chart_apply e he _ hre]
      simp [L]
    let shift := fun v : ℝ => t + v
    have hshift : ContDiff ℝ (⊤ : ℕ∞) shift := contDiff_const.add contDiff_id
    refine ⟨shift ⁻¹' V, hV.preimage hshift.continuous, ?_,
      fun v => (e (c (shift v))).val,
      hcd.comp hshift.contDiffOn (fun _ hv => hv), Filter.EventuallyEq.rfl⟩
    simpa [shift] using htV

private theorem affine_chronological {T : ℝ} {γ : ℝ → M} {p q : M}
    (hT : 0 < T) (hγ : IsAffineGeodesicSegment C γ 0 T) (hp : γ 0 = p) (hq : γ T = q)
    (hf : ∀ t ∈ Icc 0 T, segmentTangent S γ 0 T t ∈ X.timeOrientation.future (γ t)) :
    Chronological X p q := by
  have hs := affine_smooth_on hT hγ
  have hrep (t : ℝ) (ht : t ∈ Icc 0 T) :
      CurveRepresentsDerivation S (γ t) (sideAt 0 T t)
        (fun v => γ (t + v)) (segmentTangent S γ 0 T t) := by
    let v := SmoothManifolds.PathIntegrationData.velocity S γ (sideAt 0 T t) t
    have hv := velocity_spec S γ (sideAt 0 T t) t (hs.2.2 t ht hT)
    have hw := segmentVelocity_spec hγ.1 zero_lt_one ht
    obtain ⟨e, he, hpt⟩ := S.smoothStructure.property.1.1 (γ t)
    let D := (tangentStructure S).fiberCoordinates.equiv e he (γ t) hpt
    have hcoords := hasVelocityWithinAt_coordinates hw ht e he hpt
    have heq : v = segmentTangent S γ 0 T t := by
      apply D.injective
      ext j
      change D v j = D (segmentTangent S γ 0 T t) j
      rw [velocity_coordinates_within S γ hT hs ht (tangentStructure S).fiberCoordinates e he hpt j]
      exact (((hasDerivWithinAt_pi.mp hcoords) j).derivWithin (uniqueDiffOn_Icc hT t ht))
    exact heq ▸ hv
  let s := singleSubdivision hT
  have hone (i : ℕ) (hi : i < s.count) : i = 0 := by
    change i < 1 at hi
    omega
  have hpiece : ∀ i < s.count, SmoothOnInterval S γ (s.point i) (s.point (i + 1)) := by
    intro i hi
    simpa [s, singleSubdivision, hone i hi] using hs
  have htimelike : IsFutureTimelikeOn X.timeOrientation γ 0 T := by
    refine ⟨hT, hs.2.1, s, fun i hi => ⟨hpiece i hi, ?_⟩⟩
    have h0 : s.point i = 0 := by simp [s, singleSubdivision, hone i hi]
    have h1 : s.point (i + 1) = T := by simp [s, singleSubdivision, hone i hi]
    rw [h0, h1]
    exact fun t ht => ⟨segmentTangent S γ 0 T t, hf t ht, hrep t ht⟩
  let f : Icc (0 : ℝ) T → M := fun t => γ t
  have he : EqOn (IccExtend hT.le f) γ (Icc 0 T) :=
    fun t ht => IccExtend_val hT.le f ⟨t, ht⟩
  let path : Geo0702.PiecewiseSmoothPath S 0 T :=
    ⟨hT.le, f, Geo0702.piecewiseSmoothOn_congr (piecewiseSmoothOn_of_smoothPieces S γ s hpiece) he⟩
  let based : Geo0702.BasedPath S 0 T p q := ⟨path, hp, hq⟩
  exact ⟨0, T, based, timelike_congr htimelike he⟩


private theorem maximizing_segment_type {T : ℝ} {γ : ℝ → M} {p q : M}
    (hC : IsLeviCivita X.metric.toPseudoMetric C) (hT : 0 < T)
    (hγ : IsAffineGeodesicSegment C γ 0 T) (hp : γ 0 = p) (hq : γ T = q)
    (hf : ∀ t ∈ Icc 0 T, segmentTangent S γ 0 T t ∈ X.timeOrientation.futureCausal (γ t))
    (hlen : ENNReal.ofReal (lorentzianLength X.metric.toPseudoMetric γ 0 T) = timeSeparation X p q) :
    (Chronological X p q → ∀ t ∈ Icc 0 T,
      IsTimelike X.metric.toPseudoMetric (segmentTangent S γ 0 T t)) ∧
    (¬ Chronological X p q → ∀ t ∈ Icc 0 T,
      IsNull X.metric.toPseudoMetric (segmentTangent S γ 0 T t)) := by
  let g := X.metric.toPseudoMetric
  let v := segmentTangent S γ 0 T
  let E (t : ℝ) := g.form (γ t) (v t) (v t)
  obtain ⟨I, z, hsub, hz, he⟩ := (Geo0701.GeodesicSegments.affine_iff_extension C γ hT).mp hγ
  have hE (s t : ℝ) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) : E s = E t := by
    have hc := PairingAlongMaps.constant_pairing g C hC I z hz s (hsub hs) t (hsub ht)
    let energy (q : Phase S) := g.form q.1 q.2 q.2
    change energy (z s) = energy (z t) at hc
    rw [he hs, he ht] at hc
    exact hc
  have hnonpos (t : ℝ) (ht : t ∈ Icc 0 T) : E t ≤ 0 :=
    closed_energy_nonpos X.timeOrientation (hf t ht).1
  have hnonzero (t : ℝ) (ht : t ∈ Icc 0 T) : v t ≠ 0 := by
    simpa only [mem_singleton_iff] using (hf t ht).2
  constructor
  · intro hchron t ht
    refine ⟨hnonzero t ht, lt_of_le_of_ne (hnonpos t ht) ?_⟩
    intro hzero
    have hzeroLength : lorentzianLength g γ 0 T = 0 := by
      calc
        lorentzianLength g γ 0 T = ∫ _ : ℝ in (0 : ℝ)..T, (0 : ℝ) := ?_
        _ = 0 := intervalIntegral.integral_zero
      apply intervalIntegral.integral_congr_Ioo_of_le hT.le
      intro s hs
      have hv : v s = P202.CurveData.velocity S γ s :=
        segmentVelocity_eq_velocity hγ.1 zero_lt_one hs
      change Real.sqrt (-g.form (γ s) (P202.CurveData.velocity S γ s)
        (P202.CurveData.velocity S γ s)) = 0
      rw [← hv]
      change Real.sqrt (-E s) = 0
      rw [(hE s t (Ioo_subset_Icc_self hs) ht).trans hzero]
      simp
    have hpositive := separation_positive hchron
    rw [← hlen, hzeroLength, ENNReal.ofReal_zero] at hpositive
    exact (lt_irrefl _ hpositive)
  · intro hchron t ht
    refine ⟨hnonzero t ht, le_antisymm (hnonpos t ht) (le_of_not_gt ?_)⟩
    intro hneg
    apply hchron (affine_chronological hT hγ hp hq ?_)
    exact fun s hs => future_of_closed_energy_neg X.timeOrientation (hf s hs).1
      (show E s < 0 from (hE s t hs ht).trans_lt hneg)

theorem avez_seifert : AvezSeifertType.{u} := by
  intro n M _ S X hX
  refine ⟨timeSeparation_lt_top X hX, timeSeparation_self X hX.1, ?_⟩
  intro p q hne hpq
  obtain ⟨c, hc, hp, hq, hlen⟩ := timeSeparation_attained X hX p q hpq
  have hnc : ¬ EqOn c (fun _ => c 0) (Icc 0 1) := fun he =>
    hne (hp.symm.trans ((he (by norm_num : (1 : ℝ) ∈ Icc 0 1)).symm.trans hq))
  obtain ⟨h, C, F, hC, _, hnorm⟩ := NormalNeighborhoods.exists_normal_neighborhoods X
  let L := accumulatedLength h c 0 1
  obtain ⟨d, hfactor, hd, htransfer, hL, _⟩ := ArcLength.arc_length_reparametrization X h c 0 1 hc
  have hLpos : 0 < L := hL hnc
  have hstart : accumulatedLength h c 0 0 = 0 := intervalIntegral.integral_same
  have hd₀ : d 0 = p := by
    rw [← hstart]
    exact (hfactor.2.2.2.1 (left_mem_Icc.mpr hc.1)).symm.trans hp
  have hd₁ : d L = q := (hfactor.2.2.2.1 (right_mem_Icc.mpr hc.1)).symm.trans hq
  have hlength := (htransfer 0 (left_mem_Icc.mpr hc.1) 1 (right_mem_Icc.mpr hc.1) hc.1).1
  rw [hstart] at hlength
  obtain ⟨hbounded, hsup, _⟩ := timeSeparation_eq_realSup X hX p q
  have hdmax : lorentzianLength X.metric.toPseudoMetric d 0 L =
      sSup (realCausalLengths X p q) := by
    have hle := le_csSup hbounded
      (show lorentzianLength X.metric.toPseudoMetric d 0 L ∈ realCausalLengths X p q from
        ⟨0, L, d, hd, hd₀, hd₁, rfl⟩)
    have hE := (congrArg ENNReal.ofReal hlength).trans (hlen.trans hsup)
    exact le_antisymm hle ((ENNReal.ofReal_le_ofReal_iff (length_nonneg hd.1)).mp hE.ge)
  have hlocal : LocallyMaximizesRadialLength X h C d L := by
    apply locally_maximal_of_maximal (F := F) hLpos hd hC
    · intro e he he₀ he₁
      rw [hdmax]
      exact le_csSup hbounded ⟨0, L, e, he, he₀.trans hd₀, he₁.trans hd₁, rfl⟩
    · intro x
      obtain ⟨U, N, hx, _, hchart, _, _⟩ := hnorm x univ isOpen_univ (mem_univ x)
      exact ⟨U, N, hx, hchart⟩
  obtain ⟨T, γ, ρ, hT, hgeo, hfuture, hvel, _, _, hρ₀, hρ₁, he, hlenγ⟩ :=
    AffineGluing.affine_gluing X h C hC c 0 1 hc hnc ⟨d, hfactor, hlocal⟩
  have hγ₀ : γ 0 = p := by
    simpa only [Function.comp_apply, hρ₀] using (he (left_mem_Icc.mpr hc.1)).symm.trans hp
  have hγ₁ : γ T = q := by
    simpa only [Function.comp_apply, hρ₁] using (he (right_mem_Icc.mpr hc.1)).symm.trans hq
  have hsep := (congrArg ENNReal.ofReal hlenγ).trans hlen
  obtain ⟨htimelike, hnull⟩ := maximizing_segment_type hC hT hgeo hγ₀ hγ₁ hvel hsep
  exact ⟨C, T, γ, hC, hT, hgeo, hfuture, hγ₀, hγ₁, hvel, hsep, htimelike, hnull⟩

end Geo0702.Causal
