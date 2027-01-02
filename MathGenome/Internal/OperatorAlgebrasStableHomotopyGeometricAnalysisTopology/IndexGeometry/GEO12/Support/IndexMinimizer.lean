import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.IndexMinimizer
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Geodesics
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.MyersDiameterCompact

noncomputable section
open Set SmoothManifolds.AtlasData SmoothManifolds.MaximalFlowData
open SmoothManifolds.TangentData SmoothManifolds.ModelData
open P202.GeodesicData P202.CurveData P202.ConnectionData P202.LeviCivitaData
open P202.SecondVariationData P202.MinimizingIndexData P202.MetricData
open P202.ExponentialData P202.CompleteExponentialData P202.FirstVariationData
open P202.Geometry P202.Geometry.CompleteExponentialMinimizers
namespace IndexGeometry.GEO12.Support.IndexMinimizer
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X]
  {S : SmoothManifold n .euclidean X}
  (g : P202.MetricData.RiemannianMetric S) (C : Connection (tangentBundle S))
  (hC : IsLeviCivita g C) (F : CurveFamily (Phase S))
  (hF : IsMaximalFamily S C F)

-- Minimize the remaining distance on a compact sphere in the component.
-- Near-minimizing competitors cross it by continuity.
private theorem splitDistance (o : X) (p q : connectedComponent o)
    (r : ℝ) (hr : 0 < r) (hle : r < lengthDistance g p.val q.val) :
    ∃ y : connectedComponent o, lengthDistance g p.val y.val = r ∧
      lengthDistance g p.val q.val = r + lengthDistance g y.val q.val := by
  obtain ⟨m,ht,hd⟩ := LengthDistance.component_metric g o
  let := m.replaceTopology ht.symm
  have D (u v : connectedComponent o) : dist u v = lengthDistance g u.val v.val := hd u v
  have : CompactSpace (connectedComponent o) :=
    isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
  have cross : ∀ ε : ℝ, 0 < ε → ∃ y ∈ Metric.sphere p r,
      r + dist y q ≤ dist p q + ε := by
    intro ε hε
    obtain ⟨a,b,c,ha,hb,hL⟩ := (LengthDistance.componentDistance_lt_iff g o p q _).mp
      (lt_add_of_pos_right _ hε)
    have hm : MapsTo c (Icc a b) (connectedComponent o) := by
      have h := (isPreconnected_Icc.image c c.continuousOn).subset_connectedComponent
        (mem_image_of_mem c ⟨le_rfl,c.ordered⟩)
      rw [ha, ← connectedComponent_eq p.property] at h
      exact fun _ hu => h (mem_image_of_mem _ hu)
    have hc : ContinuousOn (fun t => lengthDistance g p.val (c t)) (Icc a b) := by
      have h : ContinuousOn (lengthDistance g p.val) (connectedComponent o) := by
        apply continuousOn_iff_continuous_domRestrict.mpr
        exact (continuous_const.dist continuous_id : Continuous (fun y => dist p y)).congr
          (fun y => D p y)
      exact h.comp c.continuousOn hm
    obtain ⟨t,ht',he⟩ := intermediate_value_Icc c.ordered hc
      (show r ∈ Icc (lengthDistance g p.val (c a)) (lengthDistance g p.val (c b)) by
        rw [ha,hb,lengthDistance_self]; exact ⟨hr.le,hle.le⟩)
    change lengthDistance g p.val (c t) = r at he
    refine ⟨⟨c t,hm ht'⟩,Metric.mem_sphere.mpr (by rw [dist_comm,D]; exact he),?_⟩
    rw [D,D]
    have left := lengthDistance_le_length g (PiecewiseCurves.restrict c a t le_rfl ht'.1 ht'.2)
    have right := lengthDistance_le_length g (PiecewiseCurves.restrict c t b ht'.1 ht'.2 le_rfl)
    change lengthDistance g (c a) (c t) ≤ ∫ s in a..t, speed g c s at left
    change lengthDistance g (c t) (c b) ≤ ∫ s in t..b, speed g c s at right
    rw [ha,he] at left
    rw [hb] at right
    have hi := PiecewiseCurves.speed_integrable g c
    have add := intervalIntegral.integral_add_adjacent_intervals
      (hi.mono_set (by rw [uIcc_of_le ht'.1,uIcc_of_le c.ordered]; exact Icc_subset_Icc_right ht'.2))
      (hi.mono_set (by rw [uIcc_of_le ht'.2,uIcc_of_le c.ordered]; exact Icc_subset_Icc_left ht'.1))
    exact (add_le_add left right).trans (add.le.trans hL.le)
  obtain ⟨z,hz,_⟩ := cross 1 one_pos
  obtain ⟨y,hy,he⟩ := distance_sphere_split (q := q) (Metric.isClosed_sphere.isCompact)
    ⟨z,hz⟩ cross
  rw [D,D] at he
  exact ⟨y,by rw [← D,dist_comm]; exact Metric.mem_sphere.mp hy,he⟩

private def Arc (x y : X) (a b : ℝ) : Prop :=
  ∃ (I : D13Unified.OpenTimeInterval) (q : ℝ → Phase S),
    IsGeodesicOn S C I.carrier q ∧ Icc a b ⊆ I.carrier ∧
    (q a).1 = x ∧ (q b).1 = y ∧ tangentNorm g (q a).1 (q a).2 = 1

include hC hF in
-- Uniform normal charts trap short competitors and identify the radial length.
private theorem shortArcs :
    ∃ R > (0 : ℝ), ∀ (o : X) (p q : connectedComponent o),
      0 < lengthDistance g p.val q.val → lengthDistance g p.val q.val < R →
      ∀ a : ℝ, Arc g C p.val q.val a (a + lengthDistance g p.val q.val) := by
  obtain ⟨R,hR,H⟩ := Geodesics.uniformRadius S g C F hC hF
  refine ⟨R/2,half_pos hR,?_⟩
  intro o p q hpos hlt a
  obtain ⟨h,hdom,heq,_,hi,hball⟩ := H p.val
  obtain ⟨E,hE⟩ := ExponentialNormalCoordinates.orthonormal_coordinates_exist g p.val
  obtain ⟨d,hd⟩ := ConvexNormalNeighborhoods.normal_chart_of_fiber_ball
    C F hF g h hdom heq hi p.val E hE R hR hball
  obtain ⟨l,u,c,hl,hu,hL⟩ := (LengthDistance.componentDistance_lt_iff g o p q (R/2)).mp hlt
  have stay := NormalMinimality.normal_chart_short_curve_stays g C hC F hF p.val E
    (R/2) R d hd (half_pos hR) (half_lt_self hR) c hl hL
  obtain ⟨hv,he⟩ := NormalMinimality.normal_chart_inverse g F p.val E R d hd q.val
    (hu ▸ stay u ⟨c.ordered,le_rfl⟩)
  let v := E.symm (d q.val).val
  have hv' : tangentNorm g p.val v < R/2 :=
    (NormalMinimality.normal_chart_comparison g C hC F hF p.val E R d hd v hv c hl
      (hu.trans he.symm) stay).trans_lt hL
  obtain ⟨γ,h0,h1,_,_,_,hlen⟩ :=
    NormalMinimality.radial_segment_exists S g C hC F hF p.val E R d hd v hv
  have hn : tangentNorm g p.val v = lengthDistance g p.val q.val := by
    apply le_antisymm
    · apply le_csInf (LengthDistance.component_finite g o p q).1
      rintro L ⟨s,t,σ,hs,ht,rfl⟩
      exact (NormalMinimality.global_comparison S g C hC F hF p.val E (R/2) R d
        (half_pos hR) (half_lt_self hR) hd v hv' σ hs (ht.trans he.symm)).1
    · have hh := lengthDistance_le_length g γ
      rw [h0,h1,hlen] at hh
      exact (show fiberExponential F p.val v = q.val from he) ▸ hh
  obtain ⟨J,z,_,hz,hJ,hstart,hend,hunit,_⟩ := shifted_unit_segment g C hC F hF p.val v
    _ a hpos hn (hdom (hball v hv.le))
  exact ⟨J,z,hz,hJ,congrArg Sigma.fst hstart,hend.trans he,
    hunit a (hJ ⟨le_rfl,le_add_of_nonneg_right hpos.le⟩)⟩

open GeodesicCriticalityCorners

include hC in
-- Both speeds are one, so gluing by arc length preserves the original times.
private theorem joinArcs {x y z : X} {t u : ℝ} (ht : 0 < t) (hu : t < u)
    (hxy : x ≠ y) (hyz : y ≠ z) (hd : lengthDistance g x z = u)
    (first : Arc g C x y 0 t) (second : Arc g C y z t u) : Arc g C x z 0 u := by
  obtain ⟨I,q,hq,hI,hx,hy,vq⟩ := first
  obtain ⟨J,r,hr,hJ,hy',hz,vr⟩ := second
  let c := geodesicRepresentative C I q hq ht.le hI
  let d := geodesicRepresentative C J r hr hu.le hJ
  obtain ⟨γ,hc,hd',hL⟩ := LengthLaws.concatenation_length g c d (hy.trans hy'.symm)
  have h0 : γ 0 = x := (hc (left_mem_Icc.mpr ht.le)).trans hx
  have h1 : γ u = z := (hd' (right_mem_Icc.mpr hu.le)).trans hz
  have hmin : (∫ s in (0:ℝ)..u, speed g γ s) =
      P202.CriticalityData.endpointDistance g (γ 0) (γ u) := by
    change P202.CurveData.length g γ = _
    rw [hL,endpointDistance_eq_lengthDistance,h0,h1,hd]
    unfold P202.CurveData.length
    rw [geodesic_piece_length_of_eqOn g C hC I q hq ht hI c (fun _ _ => rfl),
        geodesic_piece_length_of_eqOn g C hC J r hr hu hJ d (fun _ _ => rfl),vq,vr]
    ring
  let N : Fin 3 → ℝ := ![0,t,u]
  let A : Fin 2 → D13Unified.OpenTimeInterval := ![I,J]
  let B : Fin 2 → ℝ → Phase S := ![q,r]
  have mono : StrictMono N := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact ht
    · exact hu
  have H := minimizing_broken_geodesic_global_gluing g C hC γ (k := 1) N mono A B
    (by intro i; fin_cases i; exact hq; exact hr)
    (by intro i; fin_cases i; exact hI; exact hJ)
    (by intro i; fin_cases i; exact hc; exact hd')
    (by
      intro i
      fin_cases i
      · refine ⟨0,⟨le_rfl,ht.le⟩,t,⟨ht.le,le_rfl⟩,?_⟩
        exact fun he => hxy (hx.symm.trans (he.trans hy))
      · refine ⟨t,⟨le_rfl,hu.le⟩,u,⟨hu.le,le_rfl⟩,?_⟩
        exact fun he => hyz (hy'.symm.trans (he.trans hz))) hmin
  obtain ⟨K,w,_,hw,matchArc,hunit,_⟩ := H
  let v := fun i : Fin 2 => tangentNorm g (B i (N i.castSucc)).1 (B i (N i.castSucc)).2
  let s := Fin.partialSum (fun i : Fin 2 => v i * (N i.succ - N i.castSucc))
  have hs : s 0 = 0 := Fin.partialSum_zero _
  have hs' : s 1 = t := by
    have e : s 1 = s 0 + v 0 * (t - 0) := Fin.partialSum_succ _ (0 : Fin 2)
    rw [e,hs,show v 0 = 1 from vq]; ring
  have ends (i : Fin 2) (a : ℝ) (ha : a ∈ (A i).carrier)
      (hv : v i = 1) (hsum : s i.castSucc = N i.castSucc) :
      a ∈ K.carrier ∧ (w a).1 = (B i a).1 := by
    have hm := matchArc i
    change affineDomain (A i).carrier (v i)⁻¹ (N i.castSucc - (v i)⁻¹ * s i.castSucc) ⊆
      K.carrier ∧ EqOn w (affineCurve S (B i) (v i)⁻¹ (N i.castSucc - (v i)⁻¹ * s i.castSucc))
        (affineDomain (A i).carrier (v i)⁻¹ (N i.castSucc - (v i)⁻¹ * s i.castSucc)) at hm
    rw [hv,hsum,inv_one,one_mul,sub_self] at hm
    have ha' : a ∈ affineDomain (A i).carrier 1 0 := by simpa [affineDomain]
    refine ⟨hm.1 ha',?_⟩
    rw [hm.2 ha']
    simp [affineCurve]
  obtain ⟨ha,hwa⟩ := ends 0 0 (hI ⟨le_rfl,ht.le⟩) vq hs
  obtain ⟨hb,hwb⟩ := ends 1 u (hJ ⟨hu.le,le_rfl⟩) vr hs'
  exact ⟨K,w,hw,K.ordConnected.out ha hb,hwa.trans hx,hwb.trans hz,hunit 0 ha⟩

include hC hF in
-- Remove a final piece of length R/2 until the entire remaining arc is short.
private theorem minimizingArc (o : X) (p q : connectedComponent o)
    (hpq : p.val ≠ q.val) :
    0 < lengthDistance g p.val q.val ∧
    Arc g C p.val q.val 0 (lengthDistance g p.val q.val) := by
  obtain ⟨m,_,hd⟩ := LengthDistance.component_metric g o
  have hpos : 0 < lengthDistance g p.val q.val := by
    let := m
    change 0 < LengthDistance.componentDistance g o p q
    rw [← hd]
    exact dist_pos.mpr (fun h => hpq (congrArg Subtype.val h))
  obtain ⟨R,hR,localArc⟩ := shortArcs g C hC F hF
  obtain ⟨k,hk⟩ := exists_nat_gt (lengthDistance g p.val q.val / (R/2))
  have bound := (div_lt_iff₀ (half_pos hR)).mp hk
  clear hk
  refine ⟨hpos,?_⟩
  induction k generalizing q with
  | zero =>
    simp only [Nat.cast_zero,zero_mul] at bound
    exact (hpos.not_gt bound).elim
  | succ k ih =>
    by_cases small : lengthDistance g p.val q.val < R
    · simpa only [zero_add] using localArc o p q hpos small 0
    let t := lengthDistance g p.val q.val - R/2
    have ht : 0 < t := by unfold t; linarith
    have hu : t < lengthDistance g p.val q.val := sub_lt_self _ (half_pos hR)
    obtain ⟨y,hy,he⟩ := splitDistance g o p q t ht hu
    have hpy : p.val ≠ y.val := by
      intro eq
      rw [← eq,lengthDistance_self] at hy
      exact ht.ne hy
    have hyq : y.val ≠ q.val := by
      intro eq
      rw [eq,lengthDistance_self,add_zero] at he
      exact hu.ne he.symm
    apply joinArcs g C hC ht hu hpy hyq rfl
    · rw [← hy]
      apply ih y hpy (hy.symm ▸ ht)
      rw [Nat.cast_succ] at bound
      rw [hy]
      unfold t
      linarith
    · have H := localArc o y q (by linarith) (by unfold t at he; linarith) t
      rwa [← he] at H

/-- An affine absolute minimizer within the given component, with fixed parameter interval. -/
theorem segment : Specs.IndexGeometry.GEO12.IndexMinimizer.segment := by
  intro n X _ _ S m C F hC hF p x hx hne
  obtain ⟨hD,I,q,hq,hI,h0,h1,hunit⟩ :=
    minimizingArc m C hC F hF p ⟨p,mem_connectedComponent⟩ ⟨x,hx⟩ hne
  let D := lengthDistance m p x
  let J := GeodesicIVP.affineInterval I D 0 hD.ne'
  let r := affineCurve S q D 0
  have hr : IsGeodesicOn S C J.carrier r := GeodesicIVP.geodesic_affine C D 0 hq
  have hJ : Icc (0 : ℝ) 1 ⊆ J.carrier := by
    intro s hs
    change D * s + 0 ∈ I.carrier
    rw [add_zero]
    exact hI ⟨mul_nonneg hD.le hs.1,mul_le_of_le_one_right hD.le hs.2⟩
  let c := geodesicRepresentative C J r hr zero_le_one hJ
  have hc : c 0 = p := by
    change (q (D * 0 + 0)).1 = p
    rw [mul_zero,add_zero]; exact h0
  have hc' : c 1 = x := by
    change (q (D * 1 + 0)).1 = x
    rw [mul_one,add_zero]; exact h1
  refine ⟨c,hc,hc',MyersDiameterCompact.affineSegment_of_geodesic C J r hr zero_lt_one hJ,?_⟩
  have len : P202.CurveData.length m c = D := by
    unfold P202.CurveData.length
    rw [geodesic_piece_length_of_eqOn m C hC J r hr zero_lt_one hJ c (fun _ _ => rfl)]
    change tangentNorm m (q (D * 0 + 0)).1 (D • (q (D * 0 + 0)).2) * (1 - 0) = D
    rw [mul_zero,add_zero,SmoothMetrics.tangentNorm_smul,abs_of_pos hD,hunit]
    ring
  intro a b σ ha hb
  have h := lengthDistance_le_length m σ
  rw [ha,hb,hc,hc'] at h
  exact len.le.trans h

end IndexGeometry.GEO12.Support.IndexMinimizer
