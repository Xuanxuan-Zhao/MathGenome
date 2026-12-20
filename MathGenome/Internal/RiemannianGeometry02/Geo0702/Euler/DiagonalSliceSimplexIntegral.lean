import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.DiagonalSliceSimplexIntegral
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Geodesics
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ConvexNormalNeighborhoods
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.FormSupport
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.FiberStokesLocalTransport
import Mathlib.MeasureTheory.Function.Jacobian
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

noncomputable section

namespace Geo0702.Euler.DiagonalSliceSimplexIntegral

open Set Bundle TopologicalSpace
open SmoothManifolds (ModelKind)
open SmoothManifolds.BundleOperationsData SmoothManifolds.FormPullbackData
  SmoothManifolds.ExteriorData
open P202.ConnectionData
open _root_.Specs.Geo06.FormPullback (smoothPullbackValue)
open _root_.Specs.Geo06.TangentDifferential (differentialValue)
open private smooth_comp smooth_into_open from MathGenome.Internal.SmoothManifoldCalculus.Geo06.SubmersionCoordinateTransport
open private product_projections_smooth from MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.Differential
open private smoothPullback_comp smoothPullback_congr from MathGenome.Internal.SmoothManifoldCalculus.Geo06.FiberStokesLocalTransport
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData
open SmoothManifolds.LocalIntegrationData (coordinateCoefficient)
open SmoothManifolds.OrientationData SmoothManifolds.OrientationResults
open SmoothManifolds.CornerData (simplexBarycentric simplexSet)
open SmoothManifolds.SmoothSingularData (SingularSimplex)
open SmoothManifolds.IntegrationCochainData
open P202.MetricData P202.GeodesicData P202.ConvexNormalData P202.ExponentialData
  P202.LeviCivitaData
open Specs.Geo0702.Core.Geodesics
open Specs.Geo0702.Euler.ExteriorCalculus Specs.Geo0702.Euler.Pfaffian
open Specs.Geo0702.Euler.DiagonalTubeTransfer

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}
  {P : SmoothManifold (n+n) .euclidean (M × M)}

private theorem slice_support_in_tube {k : ℕ}
    {h : OpenPartialHomeomorph (Phase S) (M × M)}
    (x : M) (U : smoothFormValue P k)
    (hf : IsSmoothMap S P (fun y => (x,y))) (hU : sectionSupport U.val ⊆ h.target) :
    sectionSupport ((pullbackValue (S := S) (T := P) (fun y => (x,y)) hf k U).val) ⊆
      {y | (x,y) ∈ h.target} := by
  exact (Geo06.FormSupport.support_smooth_pullback S P (fun y => (x,y)) hf k U.val).trans
    (preimage_mono hU)

private theorem slice_support_compact {k : ℕ}
    (hS : _root_.Geo0702.IsClosedManifold S) (x : M)
    (U : smoothFormValue P k) (hf : IsSmoothMap S P (fun y => (x,y))) :
    IsCompact (sectionSupport ((pullbackValue (S := S) (T := P) (fun y => (x,y)) hf k U).val)) := by
  exact hS.1.of_isClosed_subset isClosed_closure (subset_univ _)

/-- The inverse tube map at a point of the slice lies in the fibre over its
fixed first endpoint. -/
private theorem inverse_tube_base {ε : ℝ}
    {h : OpenPartialHomeomorph (Phase S) (M × M)} {g : RiemannianMetric S}
    (ht : IsDiagonalTube g ε h P) {x y : M} (hy : (x,y) ∈ h.target) :
    (h.symm (x,y)).1 = x := by
  have hs := h.map_target hy
  have he := ht.2.2.2.1 hs
  have hb := congrArg Prod.fst ((h.right_inv hy).symm.trans he)
  exact hb.symm

/-- The inverse of the endpoint tube, read in the realized tangent bundle. -/
private theorem inverse_tube_smooth {ε : ℝ}
    {h : OpenPartialHomeomorph (Phase S) (M × M)} {g : RiemannianMetric S}
    (ht : IsDiagonalTube g ε h P) :
    let W := frameDomainValue P h.target h.open_target
    IsSmoothMap W.manifold (tangentBundle S).totalManifold
      (fun z => (⟨(h.symm z.val).1, (h.symm z.val).2⟩ :
        TotalSpace (Euclidean n) (TangentSpace S))) := by
  let W := frameDomainValue P h.target h.open_target
  let A := (phaseManifold S).smoothStructure.val
  have hA : IsContDiffAtlas (⊤ : ℕ∞) A := (phaseManifold S).smoothStructure.property.1
  have hB : IsContDiffAtlas (⊤ : ℕ∞) (endpointAtlas S) :=
    SmoothManifolds.productAtlas_isContDiffAtlas _ _ _ _
      S.smoothStructure.property.1 S.smoothStructure.property.1
  let f : h.target → Phase S := h.symm ∘ Subtype.val
  have hf : IsSmoothMap W.manifold (phaseManifold S) f := by
    change ManifoldContDiff (⊤ : ℕ∞) W.manifold.smoothStructure.val A f
    -- Restriction to an open set commutes with the chart test.
    let C := openSubsetAtlas (endpointAtlas S) h.target h.open_target
    have hfC : ManifoldContDiff (⊤ : ℕ∞) C A f :=
      (SmoothManifolds.manifoldContDiff_restrict_open _ _ _ h.symm _ h.open_target).mp
        ht.2.2.2.2.2.2.2.2
    -- Test in the restricted endpoint charts, which belong to the actual open atlas.
    intro z
    apply (Geo06.ManifoldMaps.manifoldContDiffAt_iff_oneChart _ _ _ W.manifold.smoothStructure.property.1 hA f z).mpr
    obtain ⟨e, he, hze⟩ := hB.1 z.val
    let d := e.subtypeRestr (s := ⟨h.target, h.open_target⟩) ⟨z⟩
    have hd : d ∈ W.manifold.smoothStructure.val := by
      rw [W.induced]
      exact SmoothManifolds.subset_maximalExtension
        (SmoothManifolds.openSubsetAtlas_isContDiffAtlas _ _ P.smoothStructure.property.1 _ _)
        ⟨⟨z⟩, e, ht.2.2.2.2.2.2.1 ▸ SmoothManifolds.subset_maximalExtension hB he, rfl⟩
    obtain ⟨j, hj, hzj⟩ := hA.1 (f z)
    have hzd : z ∈ d.source := by simpa [d] using hze
    exact ⟨(hfC z).1, d, hd, j, hj, hzd, hzj,
      (hfC z).2 d ⟨⟨z⟩, e, he, rfl⟩ j hj hzd hzj⟩
  exact smooth_comp hf (tangentRealization S).smooth_from_original

private theorem smooth_pullback_zero_at
    {d k : ℕ} {a b : ModelKind} {N : Type u} [TopologicalSpace N]
    {A : SmoothManifold n a M} {B : SmoothManifold d b N}
    {f : M → N} (hf : IsSmoothMap A B f)
    (ω : Field B k) (p : M) (hω : ω (f p) = 0) :
    smoothPullbackValue A B f hf ω p = 0 := by
  let L := fiberPullback (V := TangentSpace A p) (W := TangentSpace B (f p))
    k (differentialValue A B f hf p)
  exact (congrArg L hω).trans L.map_zero

private theorem vanishes_of_open_pullback_zero
    {a : ModelKind} {V : Set M} {hV : IsOpen V} {A : SmoothManifold n a M}
    {R : SmoothManifold n a V} (hi : IsSmoothMap R A Subtype.val)
    (hR : R.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
      (openSubsetAtlas A.smoothStructure.val V hV))
    {k : ℕ} (ω : Field A k) (z : V)
    (hz : smoothPullbackValue R A Subtype.val hi ω z = 0) : ω z.val = 0 := by
  obtain ⟨L, hL⟩ := Geo06.FormSupport.open_tangent (U := ⟨V, hV⟩) hi hR
  let E : TangentSpace R z ≃ₗ[ℝ] TangentSpace A z.val := L z
  let F := fiberPullback (V := TangentSpace R z) (W := TangentSpace A z.val)
    k E.toLinearMap
  have hF : Function.Injective F := by
    change Function.Injective (exteriorPower.map k E.toLinearMap.dualMap)
    exact exteriorPower.map_injective_field (n := k) E.dualMap.injective
  have hh : F (ω z.val) = smoothPullbackValue R A Subtype.val hi ω z :=
    congrArg (fun d : TangentSpace R z →ₗ[ℝ] TangentSpace A z.val =>
      fiberPullback (V := TangentSpace R z) (W := TangentSpace A z.val) k d (ω z.val)) (hL z)
  exact hF ((hh.trans hz).trans F.map_zero.symm)

private theorem pullback_zero_along_right_inverse
    {d l k : ℕ} {a b c : ModelKind} {N X : Type u}
    [TopologicalSpace N] [TopologicalSpace X]
    {A : SmoothManifold n a M} {B : SmoothManifold d b N} {C : SmoothManifold l c X}
    {f : N → X} {G : M → N} {i : M → X}
    (hf : IsSmoothMap B C f) (hG : IsSmoothMap A B G)
    (hi : IsSmoothMap A C i) (hfg : f ∘ G = i)
    (ω : Field C k) (z : M) (hz : smoothPullbackValue B C f hf ω (G z) = 0) :
    smoothPullbackValue A C i hi ω z = 0 := by
  have hcomp := (smoothPullback_congr hfg (smooth_comp hG hf) hi ω).symm.trans
    (smoothPullback_comp hG hf ω)
  exact (congrFun hcomp z).trans
    (smooth_pullback_zero_at hG (smoothPullbackValue B C f hf ω) z hz)

set_option maxHeartbeats 4500000 in
/-- Equality on the tube forces pointwise vanishing wherever the tangent form
vanishes, by the smooth inverse and injectivity for an open inclusion. -/
private theorem tube_transfer_zero {ε : ℝ}
    {h : OpenPartialHomeomorph (Phase S) (M × M)} {g : RiemannianMetric S}
    {θ : smoothFormValue (tangentBundle S).totalManifold n}
    {e : smoothFormValue S n} {U : smoothFormValue P n}
    (ht : IsDiagonalTubeTransfer g ε h P θ e U)
    (z : h.target)
    (hzero : θ.val ⟨(h.symm z.val).1, (h.symm z.val).2⟩ = 0) :
    U.val z.val = 0 := by
  let T := (tangentBundle S).totalManifold
  let W := frameDomainValue P h.target h.open_target
  obtain ⟨hD, hf, heq⟩ := ht.2.2.2.1
  let D := frameDomainValue T _ hD
  let f : {w | radius g w < ε} → M × M := tubeMap h ∘ Subtype.val
  let G : h.target → {w | radius g w < ε} := fun a =>
    ⟨⟨(h.symm a.val).1, (h.symm a.val).2⟩,
      by
        have ha := h.map_target a.property
        rw [ht.1.2.1] at ha
        exact ha⟩
  have hG : IsSmoothMap W.manifold D.manifold G :=
    smooth_into_open D.induced G (inverse_tube_smooth ht.1)
  have hfg : f ∘ G = (Subtype.val : h.target → M × M) :=
    funext fun a => h.right_inv a.property
  have hfields : smoothPullbackValue D.manifold P f hf U.val =
      smoothPullbackValue D.manifold T Subtype.val D.smooth_inclusion θ.val :=
    congrArg (fun ω : smoothFormValue D.manifold n => ω.val) heq
  have hv : smoothPullbackValue D.manifold P f hf U.val (G z) = 0 :=
    (congrFun hfields (G z)).trans (smooth_pullback_zero_at D.smooth_inclusion θ.val (G z) hzero)
  exact vanishes_of_open_pullback_zero W.smooth_inclusion W.induced U.val z
    (pullback_zero_along_right_inverse hf hG W.smooth_inclusion hfg U.val z hv)


/-- A smaller normal ball yields an actual chart in the slice manifold. -/
private theorem slice_normal_chart {ε R : ℝ}
    {h : OpenPartialHomeomorph (Phase S) (M × M)} {g : RiemannianMetric S}
    (ht : IsDiagonalTube g ε h P) (hR : 0 < R) (hRε : R < ε)
    (x : M) (E : TangentSpace S x ≃ₗ[ℝ] Euclidean n)
    (hE : IsOrthonormalCoordinates g x E) :
    ∃ c : ModelChart n .euclidean M,
      IsNormalChart g (riemannianGeodesicFamilyValue g) x E R c ∧
      c.source = {y | (x,y) ∈ h.target ∧
        P202.MetricData.tangentNorm g (h.symm (x,y)).1 (h.symm (x,y)).2 < R} := by
  obtain ⟨c, hc⟩ := P202.Geometry.ConvexNormalNeighborhoods.normal_chart_of_fiber_ball
    (leviCivitaConnectionValue g) (riemannianGeodesicFamilyValue g)
    (_root_.Geo0702.riemannianGeodesicFamily_spec g) g h ht.2.2.1 ht.2.2.2.1
      ht.2.2.2.2.2.2.2.2 x E hE R hR
        (fun v hv => ht.2.1 ▸ hv.trans_lt hRε)
  refine ⟨c, hc, ?_⟩
  ext y
  change y ∈ c.source ↔ (x,y) ∈ h.target ∧
    P202.MetricData.tangentNorm g (h.symm (x,y)).1 (h.symm (x,y)).2 < R
  constructor
  · intro hy
    have hcy := c.map_source hy
    rw [hc.2.2.2.2.1] at hcy
    let z : Phase S := ⟨x, E.symm (c y).val⟩
    have hz : z ∈ h.source := ht.2.1 ▸ hcy.trans hRε
    have he : h z = (x, y) := by
      rw [ht.2.2.2.1 hz]
      change (x, fiberExponential (riemannianGeodesicFamilyValue g) x (E.symm (c y).val)) =
        (x, y)
      rw [(hc.2.2.2.2.2 _ hcy).2, c.left_inv hy]
    rw [← he, h.left_inv hz]
    exact ⟨h.map_source hz, hcy⟩
  · rintro ⟨hy, hyR⟩
    have hb := inverse_tube_base ht hy
    let v : TangentSpace S x := hb ▸ (h.symm (x,y)).2
    have hz : (⟨x,v⟩ : Phase S) = h.symm (x,y) := by
      apply Sigma.ext hb.symm
      exact eqRec_heq hb _
    have hv : P202.MetricData.tangentNorm g x v < R := by
      change P202.MetricData.tangentNorm g (⟨x,v⟩ : Phase S).1 (⟨x,v⟩ : Phase S).2 < R
      rwa [hz]
    let a : ModelSpace n .euclidean := ⟨E v, mem_univ _⟩
    have ha : P202.MetricData.tangentNorm g x (E.symm a.val) < R := by simpa [a] using hv
    have hac : a ∈ c.target := hc.2.2.2.2.1 ▸ ha
    have he : (x, c.symm a) = (x,y) := by
      calc
        _ = endpointMap S (riemannianGeodesicFamilyValue g) (⟨x,v⟩ : Phase S) := by
          change (x, c.symm a) = (x, fiberExponential (riemannianGeodesicFamilyValue g) x v)
          simpa [a] using congrArg (Prod.mk x) (hc.2.2.2.2.2 a ha).2.symm
        _ = _ := by rw [← ht.2.2.2.1 (hz ▸ h.map_target hy), hz, h.right_inv hy]
    have hyc : c.symm a = y := congrArg Prod.snd he
    rw [← hyc]
    exact c.map_target hac

private theorem normal_chart_source_preconnected
    {g : RiemannianMetric S} {x : M} {E : TangentSpace S x ≃ₗ[ℝ] Euclidean n}
    {R : ℝ} {c : ModelChart n .euclidean M}
    (hc : IsNormalChart g (riemannianGeodesicFamilyValue g) x E R c) :
    IsPreconnected c.source := by
  let B : Set (Euclidean n) := {a | P202.MetricData.tangentNorm g x (E.symm a) < R}
  have h0 : (0 : Euclidean n) ∈ B := by
    simpa only [B, mem_ofPred_eq, map_zero, P202.Geometry.SmoothMetrics.tangentNorm_zero] using hc.1
  have hstar : StarConvex ℝ 0 B := by
    intro a ha α t _ ht hsum
    change P202.MetricData.tangentNorm g x (E.symm (α • 0 + t • a)) < R
    rw [smul_zero, zero_add, map_smul, P202.Geometry.SmoothMetrics.tangentNorm_smul, abs_of_nonneg ht]
    have ha' : P202.MetricData.tangentNorm g x (E.symm a) < R := ha
    have ht₁ : t ≤ 1 := by linarith
    exact (mul_le_of_le_one_left (P202.Geometry.SmoothMetrics.tangentNorm_nonneg g _ _) ht₁).trans_lt ha'
  let f : Euclidean n → ModelSpace n .euclidean := fun a => ⟨a, mem_univ _⟩
  have hB : f '' B = c.target := by
    rw [hc.2.2.2.2.1]
    ext a
    exact ⟨by rintro ⟨b, hb, rfl⟩; exact hb, fun ha => ⟨a.val, ha, Subtype.eta a _⟩⟩
  have htar : IsPreconnected c.target := hB ▸ (IsPathConnected.isConnected (hstar.isPathConnected h0)).isPreconnected.image f
    (continuous_id.subtype_mk (fun a => mem_univ a)).continuousOn
  have hsrc : c.symm '' c.target = c.source := c.symm.image_source_eq_target
  exact hsrc ▸ htar.image c.symm c.symm.continuousOn

/-- The vertical differential of the endpoint shear is the identity in the
second factor. Thus the chart has the sign of the chosen frame at its center
and has that sign throughout the normal ball. -/
private theorem normal_chart_sign
    {g : RiemannianMetric S} {x : M} {E : TangentSpace S x ≃ₗ[ℝ] Euclidean n}
    {R : ℝ} {c : ModelChart n .euclidean M}
    (hc : IsNormalChart g (riemannianGeodesicFamilyValue g) x E R c)
    (o : Orientation S)
    (hpos : IsPositive (o.val x)
      (exteriorPower.ιMulti ℝ n (fun i => E.symm (Pi.basisFun ℝ (Fin n) i)))) :
    ∀ y : c.source, chartSign (tangentStructure S).fiberCoordinates o.val c hc.2.1 y = true := by
  let x₀ : c.source := ⟨x, hc.2.2.1⟩
  let K := (tangentStructure S).fiberCoordinates
  have hcoord : K.equiv c hc.2.1 x hc.2.2.1 = E := by
    apply LinearEquiv.ext
    intro v
    exact P202.Geometry.ExponentialNormalCoordinates.normal_chart_coordinates
      (leviCivitaConnectionValue g) (riemannianGeodesicFamilyValue g)
      (_root_.Geo0702.riemannianGeodesicFamily_spec g) g x E R c hc v
  have hvec : coordinateVector K c hc.2.1 x₀ =
      exteriorPower.ιMulti ℝ n (fun i => E.symm (Pi.basisFun ℝ (Fin n) i)) := by
    change exteriorPower.ιMulti ℝ n (fun i => (K.equiv c hc.2.1 x hc.2.2.1).symm
      (Pi.basisFun ℝ (Fin n) i)) = _
    rw [hcoord]
  have hx : chartSign K o.val c hc.2.1 x₀ = true := by
    apply (coordinateRayEquiv K c hc.2.1 x₀).injective
    change (coordinateRayEquiv K c hc.2.1 x₀) ((coordinateRayEquiv K c hc.2.1 x₀).symm
      (o.val x)) = _
    rw [Equiv.apply_symm_apply, coordinateRayEquiv_apply]
    have hpx : IsPositive (o.val x) (signValue true • coordinateVector K c hc.2.1 x₀) := by
      simpa [signValue, hvec] using hpos
    obtain ⟨_, hray⟩ := hpx
    exact hray.symm
  let : PreconnectedSpace c.source :=
    isPreconnected_iff_preconnectedSpace.mp (normal_chart_source_preconnected hc)
  intro y
  exact ((chartSign_locallyConstant K o.val o.property c hc.2.1).apply_eq_of_preconnectedSpace y x₀).trans hx

/-- The ordinary oriented integral reduces to the unsigned coefficient of a
positive chart that contains the closed support. -/
private theorem integrate_in_positive_chart (o : Orientation S)
    (β : smoothFormValue S n) (hβ : IsCompact (sectionSupport β.val))
    (c : ModelChart n .euclidean M) (hc : c ∈ S.smoothStructure.val)
    (hsub : sectionSupport β.val ⊆ c.source)
    (hsign : ∀ y, chartSign (tangentStructure S).fiberCoordinates o.val c hc y = true) :
    integrateValue o β hβ =
      ∫ z : Euclidean n, coordinateCoefficient (tangentStructure S).fiberCoordinates c hc β.val z := by
  obtain ⟨s, hs, _⟩ := (signed_charts_equivalence S o.val).mp o.property
  let K := (tangentStructure S).fiberCoordinates
  have hsign' (y : c.source) : s.sign c hc y = true := by
    have hp := hs K c hc y
    obtain ⟨_, he⟩ := hp
    have h := congrArg (coordinateRayEquiv K c hc y).symm
      ((coordinateRayEquiv_apply K c hc y (s.sign c hc y)).trans he)
    have heq : s.sign c hc y = chartSign K o.val c hc y := by
      change s.sign c hc y = (coordinateRayEquiv K c hc y).symm (o.val y.val)
      exact (Equiv.symm_apply_apply _ _).symm.trans h
    exact heq.trans (hsign y)
  have hcoord := Geo06.OrientedIntegration.coordinate_formula S s K c hc β.val true hsign'
  unfold integrateValue
  rw [(Geo06.OrientedIntegration.integral_spec o).2.2 s hs K c hc _ hsub]
  simpa only [signValue, ite_true, one_mul] using hcoord

/-- The closed support of the slice fits in a chart of any radius strictly
between the support radius and the tube radius. -/
private theorem slice_support_in_normal_chart {ε r R : ℝ}
    {h : OpenPartialHomeomorph (Phase S) (M × M)} {g : RiemannianMetric S}
    {θ : smoothFormValue (tangentBundle S).totalManifold n}
    {e : smoothFormValue S n} {U : smoothFormValue P n}
    (ht : IsDiagonalTubeTransfer g ε h P θ e U) (hrR : r < R)
    (hθ : ∀ w, r ≤ radius g w → θ.val w = 0)
    (x : M) (hf : IsSmoothMap S P (fun y => (x,y)))
    {c : ModelChart n .euclidean M}
    (hc : c.source = {y | (x,y) ∈ h.target ∧
      P202.MetricData.tangentNorm g (h.symm (x,y)).1 (h.symm (x,y)).2 < R}) :
    sectionSupport ((pullbackValue (S := S) (T := P) (fun y => (x,y)) hf n U).val) ⊆ c.source := by
  let β := (pullbackValue (S := S) (T := P) (fun y => (x,y)) hf n U).val
  intro y hy
  have hyt : (x,y) ∈ h.target := slice_support_in_tube x U hf ht.2.1 hy
  rw [hc]
  refine ⟨hyt, ?_⟩
  by_contra! hyR
  let V : Set (M × M) := h.target ∩
    (fun a => P202.MetricData.tangentNorm g (h.symm a).1 (h.symm a).2) ⁻¹' Ioi r
  have hV : IsOpen V := by
    exact ((P202.Geometry.ConvexNormalNeighborhoods.phaseNorm_continuous g).continuousOn.comp
      h.symm.continuousOn (fun _ _ => mem_univ _)).isOpen_inter_preimage
        h.open_target isOpen_Ioi
  have hyV : y ∈ (fun t => (x,t)) ⁻¹' V := ⟨hyt, hrR.trans_le hyR⟩
  obtain ⟨t, htV, htβ⟩ :=
    (mem_closure_iff.mp hy) _ (hV.preimage (continuous_const.prodMk continuous_id)) hyV
  have hUt : U.val (x,t) = 0 :=
    tube_transfer_zero ht ⟨(x,t), htV.1⟩ (hθ _ (le_of_lt htV.2))
  exact htβ (smooth_pullback_zero_at hf U.val t hUt)

/-- A positive orthonormal frame at the centre gives a normal chart that
computes the ordinary integral of the slice pullback. -/
private theorem slice_integral_in_normal_chart {ε r R : ℝ}
    {h : OpenPartialHomeomorph (Phase S) (M × M)} {g : RiemannianMetric S}
    {θ : smoothFormValue (tangentBundle S).totalManifold n}
    {e : smoothFormValue S n} {U : smoothFormValue P n}
    (ht : IsDiagonalTubeTransfer g ε h P θ e U) (hS : _root_.Geo0702.IsClosedManifold S)
    (hrR : r < R) (hR : 0 < R) (hRε : R < ε)
    (hθ : ∀ w, r ≤ radius g w → θ.val w = 0)
    (o : Orientation S) (x : M) (q : Module.Basis (Fin n) ℝ (TangentSpace S x))
    (hq : ∀ i j, g.form x (q i) (q j) = if i = j then 1 else 0)
    (hqo : IsPositive (o.val x) (exteriorPower.ιMulti ℝ n q)) :
    ∃ (hf : IsSmoothMap S P (fun y => (x,y))) (c : ModelChart n .euclidean M)
      (hc : IsNormalChart g (riemannianGeodesicFamilyValue g) x q.equivFun R c),
      let β := (pullbackValue (S := S) (T := P) (fun y => (x,y)) hf n U)
      ∃ hβ : IsCompact (sectionSupport β.val),
        sectionSupport β.val ⊆ c.source ∧
        integrateValue o β hβ =
          ∫ z : Euclidean n,
            coordinateCoefficient (tangentStructure S).fiberCoordinates c hc.2.1 β.val z := by
  let hf := ht.2.2.2.2.2 x
  have hE : IsOrthonormalCoordinates g x q.equivFun := by
    intro i j
    simp only [Basis.equivFun_symm_single]
    exact hq i j
  obtain ⟨c, hc, hc_source⟩ := slice_normal_chart ht.1 hR hRε x q.equivFun hE
  have hβ := slice_support_compact hS x U hf
  have hsub := slice_support_in_normal_chart ht hrR hθ x hf hc_source
  have hsign := normal_chart_sign hc o (by
    simpa only [Pi.basisFun_apply, Basis.equivFun_symm_single] using hqo)
  exact ⟨hf, c, hc, hβ, hsub, integrate_in_positive_chart o _ hβ c hc.2.1 hsub hsign⟩

/-- Change variables by the positive affine map on the support of the coefficient. -/
private theorem integral_affine_simplex {d : ℕ}
    (A : Euclidean d ≃ᵃ[ℝ] Euclidean d) (hA : 0 < LinearMap.det A.linear.toLinearMap)
    (F : Euclidean d → ℝ) (hF : ∀ z ∉ A '' simplexSet d, F z = 0) :
    (∫ z : Euclidean d, F z) =
      ∫ y in simplexSet d, LinearMap.det A.linear.toLinearMap * F (A y) := by
  let L := A.linear.toContinuousLinearEquiv.toContinuousLinearMap
  have hfun : (A : Euclidean d → Euclidean d) = fun z => L z + A 0 := by
    funext z
    change A z = A.linear z + A 0
    simpa only [vadd_eq_add, add_zero] using A.map_vadd (0 : Euclidean d) z
  have hDeriv (y : Euclidean d) :
      HasFDerivWithinAt A L (simplexSet d) y := by
    rw [hfun]
    exact (L.hasFDerivAt.add_const (A 0)).hasFDerivWithinAt
  have hset := (SmoothManifolds.SimplexPullbackIntegral.simplex_isCompact d).measurableSet
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hF]
  have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    MeasureTheory.volume hset (fun y _ => hDeriv y) A.injective.injOn F
  change (∫ z in A '' simplexSet d, F z) =
    ∫ y in simplexSet d, |LinearMap.det A.linear.toLinearMap| • F (A y) at hcov
  simpa only [abs_of_pos hA, smul_eq_mul] using hcov


section OpenDomain

variable {a : ModelKind} {B : SmoothManifold n a M}

private abbrev openDomain (W : Opens M) :=
  frameDomainValue B W W.isOpen

private abbrev restrictForm (W : Opens M) {k : ℕ} (α : smoothFormValue B k) :=
  (pullbackValue (S := (openDomain (B := B) W).manifold) (T := B)
    Subtype.val (openDomain (B := B) W).smooth_inclusion k).toFun α

end OpenDomain

open SmoothManifolds.SmoothSingularData (Simplex SimplexSmooth)
open SmoothManifolds.LocalIntegrationData (extendModel modelCoefficient)
open SmoothManifolds.SimplexPullbackIntegral
open scoped Topology

private theorem simplex_into_open {a : ModelKind} {B : SmoothManifold n a M}
    {W : Opens M} {k : ℕ} (σ : SingularSimplex B k) (h : ∀ x, σ.val x ∈ W) :
    SimplexSmooth (openDomain (B := B) W).manifold (fun x => ⟨σ.val x, h x⟩) := by
  let R := openDomain (B := B) W
  let f : Simplex k → W := fun x => ⟨σ.val x, h x⟩
  have hfc : Continuous f := σ.property.1.subtype_mk _
  refine ⟨hfc, ?_⟩
  intro x d hd hx
  obtain ⟨e, he, hxe⟩ := B.smoothStructure.property.1.1 (σ.val x)
  let e' := e.subtypeRestr (s := W) ⟨f x⟩
  have he' : e' ∈ R.manifold.smoothStructure.val := by
    rw [R.induced]
    exact SmoothManifolds.subset_maximalExtension
      (SmoothManifolds.openSubsetAtlas_isContDiffAtlas _ _ B.smoothStructure.property.1 _ _)
      ⟨⟨f x⟩, e, he, rfl⟩
  have hx' : f x ∈ e'.source := by simpa [e', f] using hxe
  have hg := (SmoothManifolds.manifoldContDiff_id _ _ R.manifold.smoothStructure.property.1
    (f x)).2 e' he' d hd hx' hx
  have hp := SmoothManifolds.LocalCoordinateExtension.precomp hg hfc.continuousAt rfl
  exact SmoothManifolds.LocalCoordinateExtension.comp hp (σ.property.2 x e he hxe)

private theorem simplex_integral_pullback {d k : ℕ} {a b : ModelKind} {N : Type u}
    [TopologicalSpace N] {B : SmoothManifold n a M} {C : SmoothManifold d b N}
    {f : M → N} (hf : IsSmoothMap B C f) (σ : SingularSimplex B k) (τ : SingularSimplex C k)
    (hτ : τ.val = f ∘ σ.val) (ω : smoothFormValue C k) :
    simplexIntegral B (cotangentValue B) ((pullbackValue f hf k).toFun ω).val σ =
      simplexIntegral C (cotangentValue C) ω.val τ := by
  have h' : SimplexSmooth C (f ∘ σ.val) := hτ ▸ τ.property
  have he : (⟨f ∘ σ.val, h'⟩ : SingularSimplex C k) = τ := Subtype.ext hτ.symm
  rw [← he]
  exact simplexIntegral_postcompose C (cotangentValue C) σ f hf (differentialValue B C f hf)
    (Geo06.TangentDifferential.differential_spec B C f hf) _ ω.val

/-- Compute the simplex integral when a single chart reads it as an affine map. -/
private theorem simplex_affine_chart_integral (c : ModelChart n .euclidean M)
    (hc : c ∈ S.smoothStructure.val) (β : smoothFormValue S n)
    (A : Euclidean n ≃ᵃ[ℝ] Euclidean n) (hA : 0 < LinearMap.det A.linear.toLinearMap)
    (σ : SingularSimplex S n)
    (hsource : ∀ x, σ.val x ∈ c.source)
    (hchart : ∀ x, (c (σ.val x)).val = A x.val)
    (hout : ∀ z ∉ A '' simplexSet n,
      coordinateCoefficient (tangentStructure S).fiberCoordinates c hc β.val z = 0) :
    simplexIntegral S (cotangentValue S) β.val σ =
      ∫ z, coordinateCoefficient (tangentStructure S).fiberCoordinates c hc β.val z := by
  rw [integral_affine_simplex A hA _ hout]
  unfold simplexIntegral
  simp only [← MeasureTheory.integral_indicator (simplex_isCompact n).measurableSet]
  congr 1
  funext z
  by_cases hz : z ∈ simplexSet n
  · let x : Simplex n := ⟨z,hz⟩
    simp only [ambientPullbackCoefficient, hz, dite_true, Set.indicator_of_mem hz]
    rw [← coordinatePullback_top (C := cotangentValue S) β.val σ x,
      coordinatePullback_chart β.val σ x c hc (hsource x)]
    let L := A.linear.toContinuousLinearEquiv.toContinuousLinearMap
    have ha : HasFDerivAt A L z := by
      have he : (A : Euclidean n → Euclidean n) = fun w => L w + A 0 := by
        funext w
        change A w = A.linear w + A 0
        simpa only [vadd_eq_add, add_zero] using A.map_vadd (0 : Euclidean n) w
      rw [he]
      exact L.hasFDerivAt.add_const (A 0)
    rw [chartExpression_jacobian σ c x A ha.differentiableAt
      (Filter.Eventually.of_forall (fun y => (hchart y).symm)), ha.fderiv]
    let b := Pi.basisFun ℝ (Fin n)
    let K := (cotangentValue S).tangent.fiberCoordinates
    let E := K.equiv c hc (σ.val x) (hsource x)
    let F := (evaluate (TangentSpace S (σ.val x)) n (β.val (σ.val x))).compLinearMap E.symm.toLinearMap
    have htarget : (⟨A z, mem_univ _⟩ : ModelSpace n .euclidean) ∈ c.target := by
      convert c.map_source (hsource x) using 1
      exact Subtype.ext (hchart x).symm
    have hco : coordinateCoefficient (tangentStructure S).fiberCoordinates c hc β.val (A z) = F b := by
      unfold coordinateCoefficient extendModel modelCoefficient
      simp only [show A z ∈ modelSet n .euclidean from mem_univ _, dite_true, htarget]
      have he : (⟨A z, mem_univ _⟩ : ModelSpace n .euclidean) = c (σ.val x) :=
        Subtype.ext (hchart x).symm
      simp only [he, c.left_inv (hsource x)]
      have hE : (tangentStructure S).fiberCoordinates.equiv c hc (σ.val x) (hsource x) = E :=
        SmoothManifolds.TangentBundle.chartCoordinates_unique
          ((tangentStructure S).fiberCoordinates.isCoordinates c hc (σ.val x) (hsource x))
          (K.isCoordinates c hc (σ.val x) (hsource x))
      unfold topCoefficient SmoothManifolds.CovectorData.coordinateVector
      rw [hE]
      change _ = (evaluate (TangentSpace S (σ.val x)) n (β.val (σ.val x)))
        (fun i => E.symm (b i))
      simp only [b, Pi.basisFun_apply]
    rw [hco]
    change (evaluate (TangentSpace S (σ.val x)) n (β.val (σ.val x)))
      (fun i => E.symm (A.linear (Pi.single i 1))) = _
    have hF : F (A.linear.toLinearMap ∘ b) =
      (evaluate (TangentSpace S (σ.val x)) n (β.val (σ.val x)))
        (fun i => E.symm (A.linear (Pi.single i 1))) := by
      change (evaluate (TangentSpace S (σ.val x)) n (β.val (σ.val x)))
        (fun i => E.symm (A.linear (b i))) = _
      simp only [b, Pi.basisFun_apply]
    rw [← hF]
    conv_lhs => rw [F.eq_smul_basis_det b]
    rw [smul_apply, b.det_comp, b.det_self, mul_one, smul_eq_mul, mul_comm]
  · simp [hz]


set_option maxHeartbeats 4500000 in
private theorem simplex_transfer_to_chart {ε R : ℝ}
    {h : OpenPartialHomeomorph (Phase S) (M × M)} {g : RiemannianMetric S}
    {θ : smoothFormValue (tangentBundle S).totalManifold n}
    {e : smoothFormValue S n} {U : smoothFormValue P n}
    (ht : IsDiagonalTubeTransfer g ε h P θ e U) (hRε : R < ε)
    (x : M) (E : TangentSpace S x ≃ₗ[ℝ] Euclidean n)
    {c : ModelChart n .euclidean M}
    (hc : IsNormalChart g (riemannianGeodesicFamilyValue g) x E R c)
    (hf : IsSmoothMap S P (fun y => (x,y)))
    (A : Euclidean n ≃ᵃ[ℝ] Euclidean n)
    (σ : SingularSimplex (tangentBundle S).totalManifold n)
    (hσ : ∀ p : Simplex n, σ.val p =
      (⟨x, E.symm (A p.val)⟩ : TotalSpace (Euclidean n) (TangentSpace S)))
    (hA : ∀ p ∈ simplexSet n, P202.MetricData.tangentNorm g x (E.symm (A p)) < R) :
    ∃ τ : SingularSimplex S n,
      (∀ p : Simplex n, τ.val p ∈ c.source) ∧ (∀ p : Simplex n, (c (τ.val p)).val = A p.val) ∧
      simplexIntegral S (cotangentValue S)
        ((pullbackValue (S := S) (T := P) (fun y => (x,y)) hf n).toFun U).val τ =
      simplexIntegral (tangentBundle S).totalManifold
        (cotangentValue (tangentBundle S).totalManifold) θ.val σ := by
  let T := (tangentBundle S).totalManifold
  rcases ht with ⟨htube, _, _, htransfer, _, _⟩
  obtain ⟨hD, hi, heq⟩ := htransfer
  let D : Opens (TotalSpace (Euclidean n) (TangentSpace S)) := ⟨{w | radius g w < ε}, hD⟩
  let DR := openDomain (B := T) D
  have hmem (p : Simplex n) : σ.val p ∈ D := by
    change radius g (σ.val p) < ε
    rw [hσ]
    exact (hA p.val p.property).trans hRε
  let σD : SingularSimplex DR.manifold n :=
    ⟨fun p => ⟨σ.val p, hmem p⟩, simplex_into_open (W := D) σ hmem⟩
  let f : D → M × M := tubeMap h ∘ Subtype.val
  let j : M → M × M := fun y => (x,y)
  let τf : Simplex n → M := fun p => c.symm ⟨A p.val, mem_univ _⟩
  have htgt (p : Simplex n) : (⟨A p.val,mem_univ _⟩ : ModelSpace n .euclidean) ∈ c.target :=
    (Set.ext_iff.mp hc.2.2.2.2.1 ⟨A p.val,mem_univ _⟩).2 (hA p.val p.property)
  have hs (p : Simplex n) : τf p ∈ c.source := c.map_target (htgt p)
  have hh (p : Simplex n) : f (σD.val p) = j (τf p) := by
    change h ⟨(σ.val p).1,(σ.val p).2⟩ = _
    rw [hσ]
    rw [htube.2.2.2.1 (htube.2.1 ▸ (hA p.val p.property).trans hRε)]
    change (x, fiberExponential (riemannianGeodesicFamilyValue g) x (E.symm (A p.val))) = _
    exact congrArg (Prod.mk x) (hc.2.2.2.2.2 ⟨A p.val, mem_univ _⟩ (hA p.val p.property)).2
  let σP : SingularSimplex P n :=
    ⟨f ∘ σD.val, SmoothManifolds.SmoothSingular.smooth_postcompose hi σD.property⟩
  have hproj : IsSmoothMap P S Prod.snd :=
    (product_projections_smooth S S (tangentStructure S).productCoordinates P
      htube.2.2.2.2.2.2.1).2
  have hτf : Prod.snd ∘ σP.val = τf :=
    funext fun p => congrArg Prod.snd (hh p)
  have hτsmooth : SimplexSmooth S τf :=
    hτf ▸ SmoothManifolds.SmoothSingular.smooth_postcompose hproj σP.property
  let τ : SingularSimplex S n := ⟨τf,hτsmooth⟩
  have hσT : simplexIntegral DR.manifold (cotangentValue DR.manifold)
      (restrictForm D θ).val σD = simplexIntegral T (cotangentValue T) θ.val σ :=
    simplex_integral_pullback (B := DR.manifold) (C := T) DR.smooth_inclusion σD σ rfl θ
  have hσP := simplex_integral_pullback (B := DR.manifold) (C := P) (f := f) hi σD σP rfl U
  have hτP := simplex_integral_pullback (B := S) (C := P) (f := j) hf τ σP (funext hh) U
  refine ⟨τ, hs, fun p => congrArg Subtype.val (c.right_inv (htgt p)), ?_⟩
  exact hτP.trans (hσP.symm.trans ((congrArg
    (fun ω : smoothFormValue DR.manifold n => simplexIntegral DR.manifold
      (cotangentValue DR.manifold) ω.val σD) heq).trans hσT))


private theorem simplex_mem_of_positive {k : ℕ} {p : Euclidean k}
    (h : ∀ j, 0 < simplexBarycentric p j) : p ∈ simplexSet k :=
  ⟨fun i => (h i.succ).le, sub_nonneg.mp (h 0).le⟩

set_option maxHeartbeats 4000000 in
private theorem slice_coefficient_supported {ε r R : ℝ}
    {h : OpenPartialHomeomorph (Phase S) (M × M)} {g : RiemannianMetric S}
    {θ : smoothFormValue (tangentBundle S).totalManifold n}
    {e : smoothFormValue S n} {U : smoothFormValue P n}
    (ht : IsDiagonalTubeTransfer g ε h P θ e U) (hRε : R < ε)
    (hθ : ∀ w, r ≤ radius g w → θ.val w = 0)
    (x : M) (E : TangentSpace S x ≃ₗ[ℝ] Euclidean n) (hE : IsOrthonormalCoordinates g x E)
    (hf : IsSmoothMap S P (fun y => (x,y)))
    {c : ModelChart n .euclidean M}
    (hc : IsNormalChart g (riemannianGeodesicFamilyValue g) x E R c)
    {z : Euclidean n} (hz : r ≤ ‖z‖) :
    coordinateCoefficient (tangentStructure S).fiberCoordinates c hc.2.1
      ((pullbackValue (S := S) (T := P) (fun y => (x,y)) hf n).toFun U).val z = 0 := by
  let z' : ModelSpace n .euclidean := ⟨z,mem_univ _⟩
  unfold coordinateCoefficient extendModel modelCoefficient
  simp only [show z ∈ modelSet n .euclidean from mem_univ _, dite_true]
  split
  next hz' =>
    change z' ∈ c.target at hz'
    have hn : P202.MetricData.tangentNorm g x (E.symm z) < R :=
      (Set.ext_iff.mp hc.2.2.2.2.1 z').1 hz'
    let w : Phase S := ⟨x,E.symm z⟩
    have hw : w ∈ h.source := (Set.ext_iff.mp ht.1.2.1 w).2 (hn.trans hRε)
    have hh : h w = (x,c.symm z') := by
      rw [ht.1.2.2.2.1 hw]
      exact congrArg (Prod.mk x) (hc.2.2.2.2.2 z' hn).2
    have hy : (x,c.symm z') ∈ h.target := hh ▸ h.map_source hw
    have hinv : h.symm (x,c.symm z') = w := hh ▸ h.left_inv hw
    have hzero : θ.val ⟨w.1,w.2⟩ = 0 := hθ ⟨w.1,w.2⟩ (hz.trans
      (P202.Geometry.ExponentialNormalCoordinates.coordinate_norm_le_metric_norm g x E hE z))
    have hzeroInv :
        θ.val ⟨(h.symm (x,c.symm z')).1,(h.symm (x,c.symm z')).2⟩ = 0 :=
      Eq.mpr (congrArg (fun a : Phase S => θ.val ⟨a.1,a.2⟩ = 0) hinv) hzero
    have hu : U.val (x,c.symm z') = 0 :=
      tube_transfer_zero (S := S) (P := P) (h := h) (g := g)
        (θ := θ) (e := e) (U := U) ht ⟨(x,c.symm z'),hy⟩ hzeroInv
    let β := (pullbackValue (S := S) (T := P) (fun y => (x,y)) hf n).toFun U
    let y := c.symm z'
    let v := SmoothManifolds.CovectorData.coordinateVector
      (tangentStructure S).fiberCoordinates c hc.2.1 y (c.map_target hz')
    let L := evaluate (TangentSpace S y) n
    have hβ : β.val y = 0 := smooth_pullback_zero_at (A := S) (B := P) hf U.val y hu
    change L (β.val y) v = 0
    exact (congrArg (fun η : Fiber (TangentSpace S y) n => L η v) hβ).trans
      (congrArg (fun F : (TangentSpace S y) [⋀^Fin n]→ₗ[ℝ] ℝ => F v)
        (LinearMap.map_zero L))
  next => rfl


open Specs.Geo0702.Euler.DiagonalSliceSimplexIntegral

set_option maxHeartbeats 4000000 in
/-- The oriented slice integral equals the integral on the affine fibre simplex. -/
theorem diagonalSliceSimplexIntegral : diagonalSliceSimplexIntegralType.{u} := by
  intro n M _ S hS g o ε r R hr hrR hRε h P T θ e U ht hθ x v hv hvo
  intro A hAdet hAcontain hAnorm σ hσ
  let E := v.equivFun
  have hE : IsOrthonormalCoordinates g x E := by
    intro i j
    simp only [E, Basis.equivFun_symm_single]
    exact hv i j
  obtain ⟨hf, c, hc, hcompact, _, hint⟩ :=
    slice_integral_in_normal_chart ht hS hrR (hr.trans hrR) hRε hθ o x v hv hvo
  obtain ⟨τ, hτsource, hτchart, hτmass⟩ :=
    simplex_transfer_to_chart ht hRε x E hc hf A σ hσ hAnorm
  refine ⟨hf, hcompact, hint.trans ?_⟩
  rw [← simplex_affine_chart_integral c hc.2.1 _ A hAdet τ hτsource hτchart]
  · exact hτmass
  · intro z hz
    apply slice_coefficient_supported ht hRε hθ x E hE hf hc
    by_contra! hzr
    exact hz ⟨A.symm z, simplex_mem_of_positive (hAcontain z hzr.le), A.apply_symm_apply z⟩

end Geo0702.Euler.DiagonalSliceSimplexIntegral
