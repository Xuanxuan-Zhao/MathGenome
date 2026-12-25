import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_SignQuotient
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_SignCover
import MathGenome.Internal.ODEDynamics.Specs.D13Unified.Ch01.Autonomization
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.CompleteLocalIsometry

set_option autoImplicit false

noncomputable section

namespace JointGeometry.SignQuotient

open Set Filter
open scoped Topology
open JointGeometry.SpaceFormSpecs JointGeometry.SignCoverSpecs
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.TangentData
open P202.SpaceFormData (EuclideanModel SphericalModel)
open P202.ConnectionData P202.MetricData P202.CurveData
open P202.GeodesicData P202.LeviCivitaData
open P202.Geometry

variable {n : ℕ} {A : EuclideanModel (n + 1)} {B : SphericalModel n 1 A}
  {Q : SmoothManifold n .euclidean (SphereSignQuotient n)} {g : RiemannianMetric Q}

private theorem coveringMap (cover : IsSignCover B Q g) :
    IsCoveringMap (@sphereSignProjection n) :=
  ((P202.Topology.coveringBridge (Sphere n) (SphereSignQuotient n)
    sphereSignProjection).mp cover.covering.1).1

theorem lift_path : SignQuotientSpecs.Expected.lift_pathType := by
  intro n A B Q g cover a b hab c p hp
  let base : C(ℝ, SphereSignQuotient n) :=
    ⟨IccExtend hab c, continuous_IccExtend_iff.mpr c.continuous⟩
  have ha := left_mem_Icc.mpr hab
  obtain ⟨L, hL, _⟩ := (coveringMap cover).existsUnique_continuousMap_lifts base a p
    (by simpa only [base, ContinuousMap.coe_mk, IccExtend_of_mem hab c ha] using hp)
  let d : C(Icc a b, Sphere n) := L.comp ⟨Subtype.val, continuous_subtype_val⟩
  have hd : sphereSignProjection ∘ d = c := by
    funext t
    exact (congrFun hL.2 t.val).trans (IccExtend_of_mem hab c t.property)
  refine ⟨d, ⟨hL.1, hd⟩, ?_⟩
  intro k hk
  let : PreconnectedSpace (Icc a b) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  apply DFunLike.ext'
  exact (coveringMap cover).eq_of_comp_eq k.continuous d.continuous
    (hk.2.trans hd.symm) ⟨a, ha⟩ (hk.1.trans hL.1.symm)

private theorem lift_regular (cover : IsSignCover B Q g)
    {c : ℝ → SphereSignQuotient n} {d : ℝ → Sphere n} {J : Set ℝ}
    (hc : ContinuousOn c J) (hd : ContinuousOn d J)
    (hproj : EqOn (sphereSignProjection ∘ d) c J)
    (hreg : CoordinateC1On Q c J) : CoordinateC1On B.manifold d J := by
  intro t ht
  obtain ⟨e, he, hpe, x, hx, hxt, heq⟩ := hreg t ht
  obtain ⟨f, hf, hfp, hleft, _⟩ := cover.covering.2.2 (d t)
  have hnear : (f ∘ c) =ᶠ[𝓝[J] t] d := by
    filter_upwards [hleft.comp_tendsto (hd t ht), self_mem_nhdsWithin] with s hs hsJ
    simpa only [Function.comp_apply, ← hproj hsJ, id_eq] using hs
  have hpt : f (c t) = d t := by rw [← hproj ht]; exact hfp
  rw [show sphereSignProjection (d t) = c t from hproj ht] at hf
  obtain ⟨chart, hchart, hpchart⟩ := B.manifold.smoothStructure.property.1.1 (d t)
  obtain ⟨U, hU, hpU, F, hF, hrep⟩ := hf.2 e he chart hchart hpe (hpt.symm ▸ hpchart)
  have hF1 : ContDiffAt ℝ 1 F (x t) :=
    (hF.contDiffAt (hU.mem_nhds (hxt.symm ▸ hpU))).of_le (by simp)
  refine ⟨chart, hchart, hpchart, F ∘ x, hF1.comp t hx, ?_, ?_⟩
  · exact (congrArg F hxt).trans (by simpa only [hpt] using hrep.eq_of_nhds)
  · filter_upwards [heq, hrep.comp_tendsto (hc t ht), hnear] with s hs hsF hsnear
    change (chart (d s)).val = F (x s)
    rw [← hs, ← hsnear]
    exact hsF.symm

theorem lift_piecewise :
    SignQuotientSpecs.Expected.lift_piecewiseType := by
  intro n A B Q g cover a b c p hp
  let base : C(Icc a b, SphereSignQuotient n) := ⟨compactCurve c, c.continuousOn.domRestrict⟩
  obtain ⟨d, ⟨hd, hproj⟩, _⟩ := lift_path cover c.ordered base p hp
  let f := IccExtend c.ordered d
  have hf : Continuous f := continuous_IccExtend_iff.mpr d.continuous
  have hp' : EqOn (sphereSignProjection ∘ f) c (Icc a b) := by
    intro t ht
    exact (congrArg sphereSignProjection (IccExtend_of_mem c.ordered d ht)).trans
      (congrFun hproj ⟨t, ht⟩)
  let L : PiecewiseC1Curve B.manifold a b :=
    { ordered := c.ordered
      toFun := f
      continuousOn := hf.continuousOn
      pieces := c.pieces
      node := c.node
      monotone_node := c.monotone_node
      first_node := c.first_node
      last_node := c.last_node
      regular := fun i =>
        have hsub : Icc (c.node i.castSucc) (c.node i.succ) ⊆ Icc a b :=
          fun _ ht => ⟨(PiecewiseCurves.node_mem c i.castSucc).1.trans ht.1,
            ht.2.trans (PiecewiseCurves.node_mem c i.succ).2⟩
        lift_regular cover (c.continuousOn.mono hsub) hf.continuousOn
          (hp'.mono hsub) (c.regular i) }
  refine ⟨L, (IccExtend_of_mem c.ordered d (left_mem_Icc.mpr c.ordered)).trans hd, hp', ?_⟩
  exact (LengthLaws.localIsometry_length (sphereMetric B) g sphereSignProjection
    cover.isometry L c hp'.symm).symm

theorem projection_length :
    SignQuotientSpecs.Expected.projection_lengthType := by
  intro n A B Q g cover a b d
  exact LengthLaws.localIsometry_length_exists (sphereMetric B) g sphereSignProjection cover.isometry d

theorem distance_min :
    SignQuotientSpecs.Expected.distance_minType := by
  intro n A B Q g hn cover p q
  have hs : IsPathConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    isPathConnected_sphere
      (Module.one_lt_rank_of_one_lt_finrank (by simpa using (show 1 < n + 1 by omega)))
      0 zero_le_one
  let : PathConnectedSpace (Sphere n) := isPathConnected_iff_pathConnectedSpace.mp hs
  let π := @sphereSignProjection n
  let h := sphereMetric B
  have hnonempty (r : Sphere n) : (P202.DistanceData.pathLengths h p r).Nonempty :=
    (LengthDistance.pathLengths_nonempty_iff h p r).mpr ((LengthDistance.path_exists B.manifold p r).mpr (by simp [PreconnectedSpace.connectedComponent_eq_univ]))
  have hproject (r : Sphere n) : lengthDistance g (π p) (π r) ≤ lengthDistance h p r := by
    apply le_csInf (hnonempty r)
    rintro L ⟨a, b, d, hstart, hend, rfl⟩
    obtain ⟨c, hc, hlen⟩ := projection_length cover d
    rw [← hlen]
    exact csInf_le (LengthDistance.pathLengths_bddBelow g (π p) (π r))
      ⟨a, b, c, (hc a).trans (congrArg π hstart), (hc b).trans (congrArg π hend), rfl⟩
  have hsign : π (-q) = π q :=
    (JointGeometry.SpaceForms.sphereSignProjection_eq_iff (-q) q).mpr (Or.inr rfl)
  have hprojectNeg : lengthDistance g (π p) (π q) ≤ lengthDistance h p (-q) := by
    rw [← hsign]
    exact hproject (-q)
  refine le_antisymm (le_min (hproject q) hprojectNeg) ?_
  have hbase : (P202.DistanceData.pathLengths g (π p) (π q)).Nonempty := by
    obtain ⟨L, a, b, d, hstart, hend, rfl⟩ := hnonempty q
    obtain ⟨c, hc, _⟩ := projection_length cover d
    exact ⟨length g c, a, b, c, (hc a).trans (congrArg π hstart),
      (hc b).trans (congrArg π hend), rfl⟩
  apply le_csInf hbase
  rintro L ⟨a, b, c, hstart, hend, rfl⟩
  obtain ⟨d, hd, hp', hlen⟩ := lift_piecewise cover c p hstart.symm
  have hlast : π (d b) = π q := (hp' (right_mem_Icc.mpr c.ordered)).trans hend
  have hbound : lengthDistance h p (d b) ≤ length g c := hlen ▸
    csInf_le (LengthDistance.pathLengths_bddBelow h p (d b)) ⟨a, b, d, hd, rfl, rfl⟩
  rcases (JointGeometry.SpaceForms.sphereSignProjection_eq_iff (d b) q).mp hlast with he | he
  · exact (min_le_left _ _).trans (he ▸ hbound)
  · exact (min_le_right _ _).trans (he ▸ hbound)


private def projectPhase (cover : IsSignCover B Q g) (w : Phase B.manifold) : Phase Q :=
  ⟨sphereSignProjection w.1, SmoothManifolds.differential B.manifold Q
    sphereSignProjection cover.covering.2.1 w.1 w.2⟩

private theorem projectPhase_eq (cover : IsSignCover B Q g) {u v : Phase B.manifold}
    (hpoint : u.1 = v.1) (hphase : projectPhase cover u = projectPhase cover v) : u = v := by
  rcases u with ⟨x, u⟩
  rcases v with ⟨y, v⟩
  change x = y at hpoint
  subst y
  apply congrArg (Sigma.mk x)
  apply (cover.tangent x).1.1
  exact eq_of_heq (Sigma.mk.inj hphase).2

private theorem geodesic_project (cover : IsSignCover B Q g)
    (K : Connection (tangentBundle Q)) (hK : IsLeviCivita g K)
    {J : Set ℝ} {d : ℝ → Phase B.manifold}
    (hd : IsGeodesicOn B.manifold B.connection J d) :
    IsGeodesicOn Q K J (projectPhase cover ∘ d) :=
  CompleteLocalIsometry.localIsometry_geodesic (sphereMetric B) g sphereSignProjection
    cover.isometry B.connection K B.leviCivita hK hd

theorem geodesic_iff :
    SignQuotientSpecs.Expected.geodesic_iffType := by
  intro n A B Q g cover K hK J d hcont
  change IsGeodesicOn B.manifold B.connection J.carrier d ↔
    IsGeodesicOn Q K J.carrier (projectPhase cover ∘ d)
  refine ⟨geodesic_project cover K hK, ?_⟩
  intro hc t ht
  obtain ⟨F, hF⟩ := ExponentialNormalCoordinates.family_exists B.manifold B.connection
  let I := (F.interval (d t)).elapsed (-t)
  let r := affineCurve B.manifold (F.curve (d t)) 1 (-t)
  have hI : t ∈ I.carrier := by
    change -t + t ∈ (F.interval (d t)).carrier
    simpa only [neg_add_cancel] using (hF (d t)).1
  have hr : IsGeodesicOn B.manifold B.connection I.carrier r := by
    have hgeo := GeodesicIVP.geodesic_affine B.connection 1 (-t) (hF (d t)).2.2.1
    intro s hs
    apply hgeo s
    change 1 * s + -t ∈ (F.interval (d t)).carrier
    change -t + s ∈ (F.interval (d t)).carrier at hs
    simpa only [one_mul, add_comm s] using hs
  have hrt : r t = d t := by
    simpa only [r, affineCurve, one_mul, add_neg_cancel, one_smul, Sigma.eta] using (hF (d t)).2.1
  have hproj := GeodesicIVP.overlap_unique Q K I J (projectPhase cover ∘ r)
    (projectPhase cover ∘ d) (geodesic_project cover K hK hr) hc t ⟨hI, ht⟩
    (congrArg (projectPhase cover) hrt)
  have hrg : ContinuousAt (fun s => (r s).1) t :=
    (continuousWithinAt_univ _ _).mp (hr t hI).1.1
  have hdg : ContinuousAt (fun s => (d s).1) t :=
    (hcont t ht).continuousAt (J.isOpen.mem_nhds ht)
  obtain ⟨inv, _, _, hleft, _⟩ := cover.covering.2.2 (d t).1
  have hleftR : ∀ᶠ s in 𝓝 t, inv (sphereSignProjection (r s).1) = (r s).1 := by
    rw [← hrt] at hleft
    exact hleft.comp_tendsto hrg
  have hleftD : ∀ᶠ s in 𝓝 t, inv (sphereSignProjection (d s).1) = (d s).1 :=
    hleft.comp_tendsto hdg
  have heq : r =ᶠ[𝓝 t] d := by
    filter_upwards [(I.isOpen.inter J.isOpen).mem_nhds ⟨hI, ht⟩, hleftR, hleftD] with s hs hsr hsd
    have hm := hproj hs
    have hp := congrArg Sigma.fst hm
    exact projectPhase_eq cover (hsr.symm.trans ((congrArg inv hp).trans hsd)) hm
  exact GaussLemma.geodesicAt_congr B.connection heq (hr t hI)

private theorem projectPhase_preimage (cover : IsSignCover B Q g) (x : Sphere n)
    (v : Phase Q) (hx : sphereSignProjection x = v.1) :
    ∃ w : TangentSpace B.manifold x, projectPhase cover ⟨x, w⟩ = v := by
  rcases v with ⟨y, v⟩
  change sphereSignProjection x = y at hx
  subst y
  obtain ⟨w, hw⟩ := (cover.tangent x).1.2 v
  exact ⟨w, congrArg (Sigma.mk (sphereSignProjection x)) hw⟩

private theorem projectPhase_pairing (cover : IsSignCover B Q g) (w : Phase B.manifold) :
    pairing g (projectPhase cover w).1 (projectPhase cover w).2 (projectPhase cover w).2 =
      pairing (sphereMetric B) w.1 w.2 w.2 :=
  ((cover.tangent w.1).2 w.2 w.2).trans
    (JointGeometry.SpaceForms.sphereMetric_pairing B w.1 w.2 w.2).symm

theorem lift_complete :
    SignQuotientSpecs.Expected.lift_completeType := by
  intro n A B Q g cover K c p hK hc hp
  let base : C(ℝ, SphereSignQuotient n) :=
    ⟨fun t => (c t).1, continuous_iff_continuousAt.mpr fun t =>
      (continuousWithinAt_univ _ _).mp (hc t (mem_univ t)).1.1⟩
  obtain ⟨l, hl, _⟩ := (coveringMap cover).existsUnique_continuousMap_lifts base 0 p hp
  choose v hv using fun t => projectPhase_preimage cover (l t) (c t) (congrFun hl.2 t)
  let d : ℝ → Phase B.manifold := fun t => ⟨l t, v t⟩
  have hcproj : IsGeodesicOn Q K univ (projectPhase cover ∘ d) := by
    rw [show projectPhase cover ∘ d = c from funext hv]
    exact hc
  exact ⟨d, hl.1,
    (geodesic_iff cover K hK D13Unified.OpenTimeInterval.whole d
      l.continuous.continuousOn).mpr hcproj, hv⟩

theorem lift_geodesic :
    SignQuotientSpecs.Expected.lift_geodesicType := by
  intro n A B Q g cover K c p hc hp
  obtain ⟨d, hd, hgeo, hv⟩ := lift_complete cover K c p hc.1 hc.2.1 hp
  refine ⟨d, hd, ⟨B.leviCivita, hgeo, ?_⟩, hv⟩
  intro t ht
  rw [← projectPhase_pairing cover (d t), show projectPhase cover (d t) = c t from hv t]
  exact hc.2.2 t ht

end JointGeometry.SignQuotient
