import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PrecutSphere
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0105
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.CompleteExponentialMinimizers
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ConvexNormalNeighborhoods

set_option autoImplicit false

namespace Geo0701.PrecutSphere

open SmoothManifolds.AtlasData SmoothManifolds.MaximalFlowData
  P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
  P202.CurveData P202.ConvexNormalData P202.CompleteExponentialData
open P202.Geometry P202.Geometry.CompleteExponentialMinimizers
open _root_.D13Unified (OpenTimeInterval)
open Set Filter
open scoped Topology

universe u
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
  {S : SmoothManifold n .euclidean M}

private theorem subsegment_distance (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (I : OpenTimeInterval) (q : ℝ → Phase S) {s : ℝ}
    (hdom : Icc 0 s ⊆ I.carrier) (hq : IsGeodesicOn S C I.carrier q)
    (hunit : ∀ r ∈ Icc 0 s, tangentNorm g (q r).1 (q r).2 = 1)
    (hmin : lengthDistance g (q 0).1 (q s).1 = s) :
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ s →
      lengthDistance g (q a).1 (q b).1 = b - a := by
  have bound (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ s) :
      lengthDistance g (q a).1 (q b).1 ≤ b - a := by
    rcases hab.eq_or_lt with rfl | hab
    · rw [lengthDistance_self, sub_self]
    have hsub : Icc a b ⊆ I.carrier := (Icc_subset_Icc ha hb).trans hdom
    let c := geodesicRepresentative C I q hq hab.le hsub
    have hlen : length g c = b - a := by
      change (∫ t in a..b, speed g c t) = b - a
      rw [GeodesicCriticalityCorners.geodesic_piece_length_of_eqOn g C hC I q hq
        hab hsub c (fun _ _ => rfl), hunit a ⟨ha, hab.le.trans hb⟩, one_mul]
    have h := lengthDistance_le_length g c
    change lengthDistance g (q a).1 (q b).1 ≤ length g c at h
    exact h.trans_eq hlen
  intro a b ha hab hb
  have hstart := bound 0 a le_rfl ha (hab.trans hb)
  have hend := bound b s (ha.trans hab) hb le_rfl
  have h₁ := lengthDistance_triangle g (q 0).1 (q a).1 (q s).1
  have h₂ := lengthDistance_triangle g (q a).1 (q b).1 (q s).1
  rw [hmin] at h₁
  exact le_antisymm (bound a b ha hab hb) (by linarith)

private theorem competitor_crosses_sphere (g : RiemannianMetric S)
    (y : M) {δ a b : ℝ} (c : PiecewiseC1Curve S a b)
    (hstart : δ ≤ lengthDistance g y (c a)) (hend : lengthDistance g y (c b) ≤ δ) :
    ∃ w : M, lengthDistance g y w = δ ∧
      lengthDistance g (c a) w + lengthDistance g w (c b) ≤ length g c := by
  have hc : ContinuousOn (fun t => lengthDistance g y (c t)) (Icc a b) :=
    (lengthDistance_continuous g).comp_continuousOn (continuousOn_const.prodMk c.continuousOn)
  obtain ⟨t, ht, hcross⟩ := intermediate_value_Icc' c.ordered hc ⟨hend, hstart⟩
  let cp := PiecewiseCurves.restrict c a t le_rfl ht.1 ht.2
  let cs := PiecewiseCurves.restrict c t b ht.1 ht.2 le_rfl
  have hp := lengthDistance_le_length g cp
  have hs := lengthDistance_le_length g cs
  change lengthDistance g (c a) (c t) ≤ ∫ u in a..t, speed g c u at hp
  change lengthDistance g (c t) (c b) ≤ ∫ u in t..b, speed g c u at hs
  have hi := PiecewiseCurves.speed_integrable g c
  have hsum := intervalIntegral.integral_add_adjacent_intervals
    (hi.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le c.ordered]
                     exact Icc_subset_Icc_right ht.2))
    (hi.mono_set (by rw [uIcc_of_le ht.2, uIcc_of_le c.ordered]
                     exact Icc_subset_Icc_left ht.1))
  refine ⟨c t, hcross, ?_⟩
  change _ ≤ ∫ u in a..b, speed g c u
  exact (add_le_add hp hs).trans_eq hsum

private theorem sphere_minimum (g : RiemannianMetric S) {p y z : M} {δ : ℝ}
    (hcompact : IsCompact {w : M | lengthDistance g y w = δ})
    (hne : {w : M | lengthDistance g y w = δ}.Nonempty)
    (hp : δ ≤ lengthDistance g y p) (hz : lengthDistance g y z ≤ δ) :
    ∃ w ∈ {w : M | lengthDistance g y w = δ},
      lengthDistance g p z = lengthDistance g p w + lengthDistance g w z ∧
      IsMinOn (fun v => lengthDistance g p v + lengthDistance g v z)
        {w : M | lengthDistance g y w = δ} w := by
  have hcont : Continuous (fun v => lengthDistance g p v + lengthDistance g v z) :=
    ((lengthDistance_continuous g).comp (continuous_const.prodMk continuous_id)).add
      ((lengthDistance_continuous g).comp (continuous_id.prodMk continuous_const))
  obtain ⟨w, hw, hbest⟩ := hcompact.exists_isMinOn hne hcont.continuousOn
  refine ⟨w, hw, le_antisymm (lengthDistance_triangle g p w z) ?_, hbest⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨a, b, c, h₀, h₁, hlen⟩ := short_competitor g p z (lt_add_of_pos_right _ hε)
  obtain ⟨v, hv, hbound⟩ := competitor_crosses_sphere g y c (h₀ ▸ hp) (h₁ ▸ hz)
  rw [h₀, h₁] at hbound
  exact ((isMinOn_iff.mp hbest v hv).trans hbound).trans hlen.le

private theorem sphere_minimizers_near (g : RiemannianMetric S) {p y w₀ : M} {K : Set M}
    (hK : IsCompact K) (hw₀ : w₀ ∈ K)
    (hunique : ∀ w ∈ K,
      IsMinOn (fun v => lengthDistance g p v + lengthDistance g v y) K w ↔ w = w₀)
    {V : Set M} (hV : V ∈ 𝓝 w₀) :
    ∀ᶠ z in 𝓝 y, ∀ w ∈ K,
      IsMinOn (fun v => lengthDistance g p v + lengthDistance g v z) K w → w ∈ V := by
  obtain ⟨O, hOV, hO, hwO⟩ := mem_nhds_iff.mp hV
  let f : M → M → ℝ := fun z v => lengthDistance g p v + lengthDistance g v z
  have hf : Continuous (f y) :=
    ((lengthDistance_continuous g).comp (continuous_const.prodMk continuous_id)).add
      ((lengthDistance_continuous g).comp (continuous_id.prodMk continuous_const))
  have hbest := (hunique w₀ hw₀).mpr rfl
  have hstrict (w : M) (hw : w ∈ K) (hwO' : w ∉ O) : f y w₀ < f y w := by
    apply lt_of_le_of_ne (isMinOn_iff.mp hbest w hw)
    intro heq
    have hmin : IsMinOn (f y) K w := isMinOn_iff.mpr fun v hv => by
      change f y w₀ = f y w at heq
      rw [← heq]
      exact isMinOn_iff.mp hbest v hv
    exact hwO' ((hunique w hw).mp hmin ▸ hwO)
  -- The compact set outside the requested neighborhood has a positive cost gap.
  by_cases hne : (K \ O).Nonempty
  · obtain ⟨v, hv, hvmin⟩ := (hK.diff hO).exists_isMinOn hne hf.continuousOn
    have hgap := hstrict v hv.1 hv.2
    have htend : ContinuousAt (fun z => lengthDistance g y z) y :=
      ((lengthDistance_continuous g).comp (continuous_const.prodMk continuous_id)).continuousAt
    have hnear : ∀ᶠ z in 𝓝 y, lengthDistance g y z < (f y v - f y w₀) / 2 := by
      apply htend.eventually_lt continuousAt_const
      rw [lengthDistance_self]
      linarith
    filter_upwards [hnear] with z hz w hw hwmin
    apply hOV
    by_contra hwo
    have h₁ : f y v ≤ f y w := isMinOn_iff.mp hvmin w ⟨hw, hwo⟩
    have h₂ : f z w ≤ f z w₀ := isMinOn_iff.mp hwmin w₀ hw₀
    have h₃ : f y w ≤ f z w + lengthDistance g y z := by
      have htri := lengthDistance_triangle g w z y
      rw [lengthDistance_comm g z y] at htri
      dsimp [f]
      linarith
    have h₄ : f z w₀ ≤ f y w₀ + lengthDistance g y z := by
      have htri := lengthDistance_triangle g w₀ y z
      dsimp [f]
      linarith
    linarith
  · exact Eventually.of_forall fun z w hw _ =>
      hOV (by by_contra hwo; exact hne ⟨w, hw, hwo⟩)

private theorem backward_intersection_unique (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (I : OpenTimeInterval) (q : ℝ → Phase S) (hq : IsGeodesicOn S C I.carrier q)
    {s t δ : ℝ} (hdom : Icc 0 s ⊆ I.carrier)
    (hunit : ∀ r ∈ Icc 0 s, tangentNorm g (q r).1 (q r).2 = 1)
    (hdist : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ s →
      lengthDistance g (q a).1 (q b).1 = b - a)
    (hδ : 0 < δ) (hleft : δ < t) (hright : t + δ ≤ s)
    (F : CurveFamily (Phase S)) (hF : IsMaximalFamily S C F)
    (w : M) (v : SmoothManifolds.TangentData.TangentSpace S (q t).1)
    (hv : P202.ExponentialData.fiberExponential F (q t).1 v = w)
    (hn : tangentNorm g (q t).1 v = δ)
    (hvdom : (⟨(q t).1, v⟩ : Phase S) ∈ P202.ExponentialData.exponentialDomain F)
    (hwy : lengthDistance g (q t).1 w = δ)
    (hw : lengthDistance g (q 0).1 w = t - δ) :
    w = (q (t - δ)).1 := by
  -- Reverse the reference arc so that time zero is at the forward sphere point.
  let J := GeodesicIVP.affineInterval I (-1) (t + δ) (by norm_num)
  let r := affineCurve S q (-1) (t + δ)
  have hr : IsGeodesicOn S C J.carrier r :=
    GeodesicIVP.geodesic_affine C (-1) (t + δ) hq
  have hJ : Icc 0 (δ + δ) ⊆ J.carrier := by
    intro u hu
    change -1 * u + (t + δ) ∈ I.carrier
    apply hdom
    exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hr₀ : (r 0).1 = (q (t + δ)).1 := by simp [r, affineCurve]
  have hrδ : (r δ).1 = (q t).1 := by
    change (q (-1 * δ + (t + δ))).1 = _
    rw [show -1 * δ + (t + δ) = t by ring]
  have hrend : (r (δ + δ)).1 = (q (t - δ)).1 := by
    change (q (-1 * (δ + δ) + (t + δ))).1 = _
    rw [show -1 * (δ + δ) + (t + δ) = t - δ by ring]
  have hrun : tangentNorm g (r δ).1 (r δ).2 = 1 := by
    change tangentNorm g (q (-1 * δ + (t + δ))).1
      ((-1 : ℝ) • (q (-1 * δ + (t + δ))).2) = 1
    rw [show -1 * δ + (t + δ) = t by ring, SmoothMetrics.tangentNorm_smul,
      hunit t ⟨by linarith, by linarith⟩]
    norm_num
  obtain ⟨L, k, _, hk, hL, hk₀, hkend, hkun, _, _⟩ :=
    shifted_unit_segment g C hC F hF (q t).1 v δ δ hδ hn hvdom
  have hkδ : (k δ).1 = (q t).1 := by
    exact congrArg (fun z : Phase S => z.1) (a₂ := ⟨(q t).1, δ⁻¹ • v⟩) hk₀
  have hkend' : (k (δ + δ)).1 = w := hkend.trans hv
  have hfirst : lengthDistance g (r 0).1 (r δ).1 = δ := by
    rw [hr₀, hrδ, lengthDistance_comm g (q (t + δ)).1 (q t).1,
      hdist t (t + δ) (by linarith) (by linarith) hright]
    ring
  have htotal : lengthDistance g (r 0).1 (k (δ + δ)).1 = δ + δ := by
    rw [hr₀, hkend']
    have hlower := lengthDistance_triangle g (q 0).1 w (q (t + δ)).1
    rw [hdist 0 (t + δ) le_rfl (by linarith) hright, hw,
      lengthDistance_comm g w (q (t + δ)).1] at hlower
    have hupper := lengthDistance_triangle g (q (t + δ)).1 (q t).1 w
    have hfirst' := hfirst
    rw [hr₀, hrδ] at hfirst'
    rw [hfirst', hwy] at hupper
    linarith
  have hj : δ ∈ J.carrier := hJ ⟨hδ.le, by linarith⟩
  have hl : δ ∈ L.carrier := hL ⟨le_rfl, by linarith⟩
  have heq := minimizing_two_geodesics_phase_match g C hC J L r k hr hk hδ hδ
    ((Icc_subset_Icc_right (by linarith : δ ≤ δ + δ)).trans hJ)
    hL (hrδ.trans hkδ.symm) hrun (hkun δ hl) hfirst htotal
  have hend := GeodesicIVP.overlap_unique S C J L r k hr hk δ ⟨hj, hl⟩ heq
    (show δ + δ ∈ J.carrier ∩ L.carrier from
      ⟨hJ ⟨by linarith, le_rfl⟩, hL ⟨by linarith, le_rfl⟩⟩)
  exact (hkend'.symm.trans (congrArg Sigma.fst hend).symm).trans hrend


theorem precut_sphere : Specs.Geo0701.PrecutSphere.precut_sphereType.{u} := by
  intro n M _ _ S g C hC I q s t ht hts hdom hq hunit hmin
  let p := (q 0).1
  let y := (q t).1
  have hdist := subsegment_distance g C hC I q hdom hq hunit hmin
  obtain ⟨F, hF⟩ := Geo0701.C0105.family_exists S C
  obtain ⟨U, _, hU⟩ := ConvexNormalNeighborhoods.convex_neighborhoods
    S g C hC y univ isOpen_univ (mem_univ y)
  obtain ⟨rU, hrU, hball⟩ := (lengthDistance_isOpen_iff g U).mp hU.1 y hU.2.1
  obtain ⟨rK, hrK, hcompact⟩ := compact_small_distance_spheres g C hC F hF y
  obtain ⟨rL, hrL, hlocal⟩ := local_attaining_vector g C hC F hF y
  refine ⟨U, min (min rU (min rK rL)) (min t (s - t)), hU,
    lt_min (lt_min hrU (lt_min hrK hrL)) (lt_min ht (sub_pos.mpr hts)),
    min_le_right _ _, ?_⟩
  intro δ hδ
  have hsmall := lt_min_iff.mp hδ.2
  have hlocalBounds := lt_min_iff.mp hsmall.1
  have hkr := lt_min_iff.mp hlocalBounds.2
  have htime := lt_min_iff.mp hsmall.2
  let K := {w : M | lengthDistance g y w = δ}
  let w₀ := (q (t - δ)).1
  have hK : IsCompact K := hcompact δ hδ.1.le hkr.1
  have hKU : K ⊆ U := fun w hw => hball w ((show lengthDistance g y w = δ from hw) ▸ hlocalBounds.1)
  have hwy : lengthDistance g w₀ y = δ := by
    change lengthDistance g (q (t - δ)).1 (q t).1 = δ
    rw [hdist (t - δ) t (by linarith [htime.1]) (by linarith [hδ.1]) hts.le]
    ring
  have hw₀ : w₀ ∈ K := (lengthDistance_comm g y w₀).trans hwy
  have hpy : lengthDistance g p y = t := by
    change lengthDistance g (q 0).1 (q t).1 = t
    rw [hdist 0 t le_rfl ht.le hts.le, sub_zero]
  have hpK : δ ≤ lengthDistance g y p := by rw [lengthDistance_comm g y p, hpy]; exact htime.1.le
  have hcost : lengthDistance g p w₀ + lengthDistance g w₀ y = t := by
    rw [hwy]
    change lengthDistance g (q 0).1 (q (t - δ)).1 + δ = t
    rw [hdist 0 (t - δ) le_rfl (by linarith [htime.1]) (by linarith [hδ.1])]
    ring
  have hbest : IsMinOn (fun w => lengthDistance g p w + lengthDistance g w y) K w₀ :=
    isMinOn_iff.mpr fun w _ => hcost.trans_le (hpy ▸ lengthDistance_triangle g p w y)
  have hunique (w : M) (hw : w ∈ K)
      (hminw : IsMinOn (fun w => lengthDistance g p w + lengthDistance g w y) K w) :
      w = w₀ := by
    have hwcost := isMinOn_iff.mp hminw w₀ hw₀
    have hlower := lengthDistance_triangle g p w y
    have hyw : lengthDistance g y w = δ := hw
    rw [hcost, lengthDistance_comm g w y, hyw] at hwcost
    rw [hpy, lengthDistance_comm g w y, hyw] at hlower
    obtain ⟨v, hv, hn, hvdom⟩ := hlocal w (hyw ▸ hkr.2)
    exact backward_intersection_unique g C hC I q hq hdom hunit hdist
      hδ.1 htime.1 (by linarith [htime.2]) F hF w v hv (hn.trans hyw) hvdom
      hyw (by linarith)
  refine ⟨hK, hKU, hw₀, fun z hz => sphere_minimum g hK ⟨w₀, hw₀⟩ hpK hz.le, hunique, ?_⟩
  intro V hV
  exact sphere_minimizers_near g hK hw₀
    (fun w hw => ⟨hunique w hw, fun heq => heq.symm ▸ hbest⟩) hV

end Geo0701.PrecutSphere
