import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Surface.C0512
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Surface.SurfaceGeometry
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.PlanarRegionEuler
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.LocalGaussBonnet
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.GlobalGaussBonnetLocalization

set_option autoImplicit false
noncomputable section

namespace Geo0702.Surface.C0512

open Set Filter Topology MeasureTheory
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.TangentData
open P202.MetricData P202.ConnectionData P202.CurvatureData P202.LeviCivitaData
open P202Specs.PlanarRegionTopology P202Specs.PlaneTurning
open P202Specs.ChartRegionStokes (PositiveChart chartTarget)
open Specs.Geo0702.Surface.C0512
open Specs.Geo0702.Surface.SurfaceGeometry

universe u

private theorem chartGaussBonnet
    {M : Type u} [TopologicalSpace M] (S : SmoothManifold 2 .euclidean M)
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (T : CurvatureTensor S) (hT : RepresentsCurvature C T)
    (o : SmoothManifolds.OrientationData.Orientation S)
    (c : ModelChart 2 .euclidean M) (hc : c ∈ S.smoothStructure.val)
    (ho : PositiveChart (P202.VolumeData.cotangentBundle S) o c hc)
    (R : PlanarRegion) (hR : R.carrier ⊆ chartTarget c) :
    ∃ h : P202Specs.EulerPoincare.HomologyFiniteType ℚ R.carrier,
      (∃ s, IsInducedBoundaryOrientation R s) ∧
      Nonempty (∀ i, ArcPresentation (R.curve i)) ∧
      ∀ (A : ∀ i, ArcPresentation (R.curve i)) (s : Fin R.boundaryCount → ℝ),
        IsInducedBoundaryOrientation R s →
        ChartIntegrableCorners g C T o c hc R A s ∧
        chartSum g C T o c hc R A s =
          2 * Real.pi * (P202Specs.EulerPoincare.topologicalEuler R.carrier h : ℝ) ∧
        (R.boundaryCount = 1 → chartSum g C T o c hc R A s = 2 * Real.pi) := by
  obtain ⟨h, _, B, hB⟩ := P202.PlanarRegionEuler.planarRegionEuler R
  obtain ⟨hA, hformula⟩ :=
    P202.LocalGaussBonnet.localGaussBonnet S g C hC T hT o c hc ho R hR
  refine ⟨h, hB.1, hA, fun A s hs => ?_⟩
  obtain ⟨hcurv, hgeo, hbounds, hsector, ⟨_, heuler⟩, hdisk⟩ := hformula A s hs
  refine ⟨⟨hcurv, hgeo, ?_⟩, heuler, hdisk⟩
  intro i j
  refine ⟨hsector i j, hbounds i j, sub_neg, ?_, ?_⟩
  · intro hRay
    have hz := P202.GlobalGaussBonnet.metricCornerAngle_eq_zero_of_sameRay g o c hc (A i) j hRay
    simp [chartExteriorAngleValue, P202Specs.LocalGaussBonnet.interiorAngle, hz]
  · intro hdiff
    have hπ := P202.GlobalGaussBonnet.interiorAngle_eq_pi_at_smooth_join
      g o c hc (A i) (s i) j hdiff
    simp [chartExteriorAngleValue, hπ]

theorem localGaussBonnet : LocalGaussBonnet.{u} := by
  intro M _ S g C hC T hT o c hc ho R hR
  obtain ⟨h, hs, hA, hformula⟩ := chartGaussBonnet S g C hC T hT o c hc ho R hR
  exact ⟨h, hs, hA, fun A s hs => ⟨(hformula A s hs).1, (hformula A s hs).2.1⟩⟩

/-- The curve's bicollar gives arbitrarily small connected half-neighborhoods
on both sides, including at its noncuspidal joins. -/
private theorem oneSided_of_jordanFrontier {U : Set Plane} (q : RegularJordanCurve)
    (hU : IsOpen U) (hfront : frontier U = q.trace)
    (hout : q.trace ⊆ closure (closure U)ᶜ) : LocallyOneSided U := by
  intro p hp O hO hpO
  obtain ⟨q₀, rfl⟩ := mem_range.mp (hfront ▸ hp)
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective q₀
  let Q : ℝ → ParameterCircle := fun x => (x : ParameterCircle)
  have hQ : Continuous Q := continuous_quotient_mk'
  obtain ⟨W, a, e, ha, heSource, he, _⟩ := P202.PlanarRegionTopology.curve_bicollar q
  have hzero (z : ParameterCircle) : e (z, 0) = q.parametrization z := by simp [he]
  have hcenter (z : ParameterCircle) : (z, 0) ∈ e.source := by
    rw [heSource]
    exact ⟨mem_univ _, by constructor <;> linarith⟩
  have hpre : e ⁻¹' O ∩ e.source ∈ 𝓝 (Q t, (0 : ℝ)) := by
    refine inter_mem ((e.continuousAt (hcenter (Q t))).preimage_mem_nhds ?_)
      (e.open_source.mem_nhds (hcenter (Q t)))
    exact hO.mem_nhds (by simpa [hzero, Q] using hpO)
  obtain ⟨L, hL, V, hV, hprod⟩ := mem_nhds_prod_iff.mp hpre
  obtain ⟨r, hr, hrL⟩ := Metric.mem_nhds_iff.mp (hQ.continuousAt.preimage_mem_nhds hL)
  obtain ⟨b, hb, hbV⟩ := Metric.mem_nhds_iff.mp hV
  let I : Set ParameterCircle := Q '' Metric.ball t r
  let J : Set ℝ := Ioo (-b) b
  have hI : IsOpen I := QuotientAddGroup.isOpenMap_coe _ Metric.isOpen_ball
  have htI : Q t ∈ I := mem_image_of_mem Q (Metric.mem_ball_self hr)
  have hIconn : IsConnected I := by
    apply IsConnected.image _ Q hQ.continuousOn
    rw [Real.ball_eq_Ioo]
    exact isConnected_Ioo (by linarith)
  have hbox : I ×ˢ J ⊆ e ⁻¹' O ∩ e.source := by
    rintro ⟨z, v⟩ ⟨⟨x, hx, rfl⟩, hv⟩
    apply hprod
    refine ⟨hrL hx, hbV ?_⟩
    simpa only [Real.ball_eq_Ioo, zero_sub, zero_add] using hv
  let N := e '' (I ×ˢ J)
  let A := e '' (I ×ˢ Ioo (-b) 0)
  let B := e '' (I ×ˢ Ioo (0 : ℝ) b)
  have hAbox : I ×ˢ Ioo (-b) 0 ⊆ I ×ˢ J :=
    fun _ hz => ⟨hz.1, hz.2.1, hz.2.2.trans hb⟩
  have hBbox : I ×ˢ Ioo (0 : ℝ) b ⊆ I ×ˢ J :=
    fun _ hz => ⟨hz.1, (neg_neg_of_pos hb).trans hz.2.1, hz.2.2⟩
  have hsource : I ×ˢ J ⊆ e.source := fun _ hz => (hbox hz).2
  have hNO : N ⊆ O := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hbox hz).1
  have hN : IsOpen N := (e.isOpen_image_iff_of_subset_source hsource).2
    (hI.prod isOpen_Ioo)
  have hpN : q.parametrization (Q t) ∈ N :=
    ⟨(Q t, 0), ⟨htI, ⟨neg_neg_of_pos hb, hb⟩⟩, hzero _⟩
  have hA : IsConnected A := (hIconn.prod (isConnected_Ioo (neg_neg_of_pos hb))).image e
    (e.continuousOn.mono (hAbox.trans hsource))
  have hB : IsConnected B := (hIconn.prod (isConnected_Ioo hb)).image e
    (e.continuousOn.mono (hBbox.trans hsource))
  have hoff (z : ParameterCircle × ℝ) (hz : z ∈ I ×ˢ J) :
      e z ∈ q.trace ↔ z.2 = 0 := by
    constructor
    · rintro ⟨w, hw⟩
      have heq : e (w, 0) = e z := (hzero w).trans hw
      exact (congrArg Prod.snd (e.injOn (hcenter w) (hsource hz) heq)).symm
    · intro hz0
      exact ⟨z.1, by rw [← hzero]; congr 1; exact Prod.ext rfl hz0.symm⟩
  have hparts : N \ frontier U = A ∪ B := by
    rw [hfront]
    ext x
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hnot⟩
      rcases lt_or_gt_of_ne (fun h => hnot ((hoff z hz).2 h)) with h | h
      · exact Or.inl ⟨z, ⟨hz.1, hz.2.1, h⟩, rfl⟩
      · exact Or.inr ⟨z, ⟨hz.1, h, hz.2.2⟩, rfl⟩
    · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
      · exact ⟨⟨z, hAbox hz, rfl⟩, fun h => hz.2.2.ne ((hoff z (hAbox hz)).1 h)⟩
      · exact ⟨⟨z, hBbox hz, rfl⟩, fun h => hz.2.1.ne' ((hoff z (hBbox hz)).1 h)⟩
  have side_of (X : Set Plane) (hX : IsConnected X) (hsub : X ⊆ A ∪ B) :
      X ⊆ U ∨ X ⊆ (closure U)ᶜ := by
    apply P202.PlanarRegionTopology.connected_frontier_dichotomy hU hX.isPreconnected
    exact disjoint_left.mpr (fun x hx hxf => ((hparts ▸ hsub hx).2 hxf))
  have hinN : (N ∩ U).Nonempty := mem_closure_iff.mp (frontier_subset_closure hp) N hN hpN
  have houtN : (N \ closure U).Nonempty :=
    mem_closure_iff.mp (hout (hfront ▸ hp)) N hN hpN
  obtain ⟨x, hxN, hxU⟩ := hinN
  obtain ⟨y, hyN, hyU⟩ := houtN
  have hx : x ∈ A ∪ B := hparts ▸ ⟨hxN, fun h => (hU.frontier_eq ▸ h).2 hxU⟩
  have hy : y ∈ A ∪ B := hparts ▸ ⟨hyN, fun h => hyU (frontier_subset_closure h)⟩
  have identify {X Y : Set Plane} (hXY : N \ frontier U = X ∪ Y)
      (hXi : X ⊆ U) (hYo : Y ⊆ (closure U)ᶜ) :
      N ∩ U = X ∧ N \ closure U = Y := by
    constructor
    · apply Subset.antisymm
      · intro z hz
        have h : z ∈ X ∪ Y := hXY ▸
          ⟨hz.1, fun hzF => (hU.frontier_eq ▸ hzF).2 hz.2⟩
        exact h.elim id (fun hzY => (hYo hzY (subset_closure hz.2)).elim)
      · intro z hz
        have hm : z ∈ N \ frontier U := hXY.symm ▸ (Set.mem_union_left Y hz)
        exact ⟨hm.1, hXi hz⟩
    · apply Subset.antisymm
      · intro z hz
        have h : z ∈ X ∪ Y := hXY ▸ ⟨hz.1, fun hzF => hz.2 (frontier_subset_closure hzF)⟩
        exact h.elim (fun hzX => (hz.2 (subset_closure (hXi hzX))).elim) id
      · intro z hz
        have hm : z ∈ N \ frontier U := hXY.symm ▸ (Set.mem_union_right X hz)
        exact ⟨hm.1, hYo hz⟩
  refine ⟨N, hN, hpN, hNO, ?_⟩
  rcases side_of A hA subset_union_left with hAi | hAo <;>
    rcases side_of B hB subset_union_right with hBi | hBo
  · exact (hyU (subset_closure (hy.elim (fun h => hAi h) (fun h => hBi h)))).elim
  · obtain ⟨hi, ho⟩ := identify hparts hAi hBo
    exact ⟨hi.symm ▸ hA, ho.symm ▸ hB⟩
  · obtain ⟨hi, ho⟩ := identify (hparts.trans (union_comm A B)) hBi hAo
    exact ⟨hi.symm ▸ hB, ho.symm ▸ hA⟩
  · exact (hx.elim (fun h => hAo h) (fun h => hBo h) (subset_closure hxU)).elim

private theorem disk_interior_nonempty {D : Set Plane}
    (e : Metric.closedBall (0 : Plane) 1 ≃ₜ D) : (interior D).Nonempty := by
  let f : Metric.ball (0 : Plane) 1 → Plane := fun x =>
    (e ⟨x.val, Metric.ball_subset_closedBall x.property⟩).val
  have hf : Continuous f := continuous_subtype_val.comp
    (e.continuous.comp (continuous_subtype_val.subtype_mk _))
  have hfi : Function.Injective f := by
    intro x y heq
    apply Subtype.ext
    exact congrArg (fun z : Metric.closedBall (0 : Plane) 1 => z.val)
      (e.injective (Subtype.ext heq))
  obtain ⟨_, hopen, _⟩ := P202.InvarianceDomain.invarianceDomain
    2 (by decide) _ Metric.isOpen_ball f hf hfi
  let z : Metric.ball (0 : Plane) 1 := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  exact ⟨f z, interior_maximal (range_subset_iff.mpr (fun x => (e _).property))
    hopen (mem_range_self z)⟩

private theorem isCompact_of_disk {X : Type*} [TopologicalSpace X] {D : Set X}
    (e : Metric.closedBall (0 : Plane) 1 ≃ₜ D) : IsCompact D := by
  have : CompactSpace (Metric.closedBall (0 : Plane) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact isCompact_iff_compactSpace.mpr e.compactSpace

theorem diskIsPlanarRegion : DiskIsPlanarRegion := by
  intro D q hDisk hfront
  obtain ⟨e⟩ := hDisk
  have hD := isCompact_of_disk e
  have hDc := hD.isClosed
  obtain ⟨A, B, hA, hB, hAc, hBc, _, hBu, hAB, hcover, hfA, hfB⟩ :=
    P202.PlanarRegionComponents.planarJordanSeparation q
  have sides (X : Set Plane) (hc : IsConnected X) (hsub : X ⊆ A ∪ B) :
      X ⊆ interior D ∨ X ⊆ Dᶜ := by
    apply hc.isPreconnected.subset_or_subset isOpen_interior hDc.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset)
    intro x hx
    have h : x ∉ frontier D := by
      rw [hfront]
      change x ∈ q.traceᶜ
      rw [← hcover]
      exact hsub hx
    by_cases hxD : x ∈ D
    · exact Or.inl (by simpa [hDc.frontier_eq, hxD] using h)
    · exact Or.inr hxD
  have hBout : B ⊆ Dᶜ := (sides B hBc subset_union_right).resolve_left
    (fun h => hBu (hD.isBounded.subset (h.trans interior_subset)))
  have hAi : A ⊆ interior D := by
    refine (sides A hAc subset_union_left).resolve_right ?_
    intro hAo
    obtain ⟨x, hx⟩ := disk_interior_nonempty e
    have hxF : x ∈ q.traceᶜ := by
      rw [← hfront, hDc.frontier_eq]
      exact fun h => h.2 hx
    have hxAB : x ∈ A ∪ B := hcover.symm ▸ hxF
    exact hxAB.elim (fun h => hAo h (interior_subset hx))
      (fun h => hBout h (interior_subset hx))
  have hi : interior D = A := by
    refine Subset.antisymm (fun x hx => ?_) hAi
    have hxF : x ∈ q.traceᶜ := by
      rw [← hfront, hDc.frontier_eq]
      exact fun h => h.2 hx
    exact (hcover.symm ▸ hxF : x ∈ A ∪ B).resolve_right (fun h => hBout h (interior_subset hx))
  have hclosure : closure A = D := by
    rw [closure_eq_interior_union_frontier A, hA.interior_eq, hfA, ← hfront, ← hi,
      ← closure_eq_interior_union_frontier D, hDc.closure_eq]
  have hout : q.trace ⊆ closure (closure A)ᶜ := by
    rw [hclosure, ← hfB]
    exact frontier_subset_closure.trans (closure_mono hBout)
  let R : PlanarRegion :=
    { domain := A
      open_domain := hA
      connected_domain := hAc
      compact_closure := hclosure.symm ▸ hD
      boundaryCount := 1
      boundaryCount_pos := le_rfl
      curve := fun _ => q
      disjoint_curves := fun i j hij => (hij (Subsingleton.elim i j)).elim
      boundary_eq := by rw [iUnion_const]; exact hfA
      one_sided := oneSided_of_jordanFrontier q hA hfA hout }
  exact ⟨R, hclosure, hi.symm, rfl, fun _ => rfl⟩

theorem diskGaussBonnet : DiskGaussBonnet.{u} := by
  intro M _ S g C hC T hT o c hc ho D hD q hdisk hboundary
  obtain ⟨R, hR⟩ := diskIsPlanarRegion D q hdisk hboundary
  obtain ⟨_, hs, hA, hformula⟩ :=
    chartGaussBonnet S g C hC T hT o c hc ho R (hR.1.symm ▸ hD)
  exact ⟨R, hR, hs, hA, fun A s hs => ⟨(hformula A s hs).1, (hformula A s hs).2.2 hR.2.2.1⟩⟩


theorem surfaceDiskGaussBonnet : SurfaceDiskGaussBonnet.{u} := by
  intro M _ S g C hC T hT o c hc ho D hD q hDisk hboundary
  have : T2Space M := S.topologicalManifold.hausdorff
  obtain ⟨d⟩ := hDisk
  let e := planarChart c
  let D' := e '' D
  have hDsource : D ⊆ e.source := hD
  have hDtarget : D' ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hDsource hx)
  have hDclosed := (isCompact_of_disk d).isClosed
  have hD'closed := ((isCompact_of_disk d).image_of_continuousOn
    (e.continuousOn.mono hDsource)).isClosed
  have hFsource : frontier D ⊆ e.source :=
    frontier_subset_closure.trans (hDclosed.closure_eq.symm ▸ hDsource)
  have hFtarget : frontier D' ⊆ e.target :=
    frontier_subset_closure.trans (hD'closed.closure_eq.symm ▸ hDtarget)
  have hImage : e.IsImage D D' := OpenPartialHomeomorph.IsImage.of_image_eq (by
    rw [inter_eq_right.mpr hDsource, inter_eq_right.mpr hDtarget])
  have hF : frontier D' = q.trace := by
    have heq := hImage.frontier.image_eq
    rw [inter_eq_right.mpr hFsource, inter_eq_right.mpr hFtarget, hboundary] at heq
    exact heq.symm
  have hDisk' : Nonempty (Metric.closedBall (0 : Plane) 1 ≃ₜ D') :=
    ⟨d.trans (e.homeomorphOfImageSubsetSource hDsource rfl)⟩
  obtain ⟨R, hR, hs, hA, hformula⟩ :=
    diskGaussBonnet S g C hC T hT o c hc ho D' hDtarget q hDisk' hF
  have hback : P202Specs.LocalGaussBonnet.chartPoint c '' R.carrier = D := by
    change e.symm '' R.carrier = D
    rw [hR.1]
    have heq := hImage.symm_image_eq
    rw [inter_eq_right.mpr hDtarget, inter_eq_right.mpr hDsource] at heq
    exact heq
  exact ⟨R, hR, hback, hs, hA, hformula⟩

end Geo0702.Surface.C0512
