import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.ParallelCurvatureTransport
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.GenomeCurvature
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.ParallelTransport
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.ParallelCurvature
import Batteries.Tactic.OpenPrivate

open Set
open scoped ContDiff Manifold
open SmoothManifolds.AtlasData SmoothManifolds.ModelData
open P202.ConnectionData P202.MetricData P202.CurvatureData
open Specs.Geo0702.Core.Geodesics Specs.Geo0702.Core.TransportData
open Specs.Geo0702.Holonomy.PartnerData
open Specs.GeoEleven.AffineDefs Specs.GeoEleven.LeviCivitaBasic

namespace GeoEleven.ParallelCurvatureTransport

open Specs.GeoEleven.ParallelCurvatureTransport
open SmoothManifolds.TangentData (TangentSpace)
open private fiberEquiv fiberEquiv_apply fiberCast_trans from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.TransportLaws
open private fiberComparison_unique piecewiseTransport_realizes from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.ParallelTransport

set_option maxHeartbeats 900000

noncomputable section

local notation "LC" => leviCivitaConnectionValue
local notation "Riem" => riemannianCurvatureValue

private theorem contraction_preserved {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    {A : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V} {B : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W}
    (L : V ≃ₗ[ℝ] W) (h : Intertwines A B L) (y z : V) :
    LinearMap.trace ℝ W ((B.flip (L y)).flip (L z)) =
      LinearMap.trace ℝ V ((A.flip y).flip z) := by
  have hconj : L.conj ((A.flip y).flip z) = (B.flip (L y)).flip (L z) := by
    apply LinearMap.ext
    intro x
    change L (A (L.symm x) y z) = B x (L y) (L z)
    rw [h, LinearEquiv.apply_symm_apply]
  rw [← hconj, LinearMap.trace_conj']

variable {n : ℕ} {M : Type*} [TopologicalSpace M] {S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean M}

set_option backward.isDefEq.respectTransparency false in
theorem based : basedType := by
  intro n M _ S g hR a b p q γ
  have hcurv : Intertwines ((Riem g).val p) ((Riem g).val q) (basedTransportValue (LC g) γ) :=
    Geo0702.parallelTransport_preserves_curvature
      (Geo0702.leviCivitaConnection_spec g) (Geo0702.riemannianCurvature_spec g) hR γ
  refine ⟨hcurv, ?_⟩
  let s : Icc a b := ⟨a, left_mem_Icc.mpr γ.val.ordered⟩
  let t : Icc a b := ⟨b, right_mem_Icc.mpr γ.val.ordered⟩
  obtain ⟨L, hL, _⟩ := Geo0702.parallelTransportAt_linearEquiv (LC g) γ.val s t
  let P := ((fiberEquiv (E := TangentSpace S) γ.property.1.symm).trans L).trans
    (fiberEquiv (E := TangentSpace S) γ.property.2)
  have hP (x : TangentSpace S p) : P x = basedTransportValue (LC g) γ x := by
    change fiberEquiv (E := TangentSpace S) γ.property.2
      (L (fiberEquiv (E := TangentSpace S) γ.property.1.symm x)) = _
    rw [fiberEquiv_apply (E := TangentSpace S), fiberEquiv_apply (E := TangentSpace S), hL]
    rfl
  have h : Intertwines ((Riem g).val p) ((Riem g).val q) P := by
    intro x y z
    simpa only [hP] using hcurv x y z
  intro y z
  have htrace := @contraction_preserved (TangentSpace S p) (TangentSpace S q)
    _ _ _ _ ((Riem g).val p) ((Riem g).val q) P h y z
  change P202.RicciData.ricci (Riem g) q (P y) (P z) =
    P202.RicciData.ricci (Riem g) p y z at htrace
  simpa only [hP] using htrace

set_option backward.isDefEq.respectTransparency false in
/-- A C¹ representative with the same trace gives the same marked transport. -/
private theorem basedTransport_of_curve (C : Connection (tangentBundle S))
    {a b : ℝ} {p q : M} (γ : Geo0702.BasedPath S a b p q)
    (c : P202.CurveData.PiecewiseC1Curve S a b)
    (hc : ∀ r : Icc a b, c r = γ.val r)
    (x : TangentSpace S p) :
    let s : Icc a b := ⟨a, left_mem_Icc.mpr c.ordered⟩
    let t : Icc a b := ⟨b, right_mem_Icc.mpr c.ordered⟩
    Geo0702.BasedPath.parallelTransport C γ x =
      Geo0702.fiberCast ((hc t).trans γ.property.2)
        (P202.ParallelData.transport C c s t
          (Geo0702.fiberCast (E := TangentSpace S) ((hc s).trans γ.property.1).symm x)) := by
  let s : Icc a b := ⟨a, left_mem_Icc.mpr c.ordered⟩
  let t : Icc a b := ⟨b, right_mem_Icc.mpr c.ordered⟩
  let d := γ.val.toPiecewiseC1Curve
  have hcd : EqOn c d (Icc a b) := fun r hr =>
    (hc ⟨r, hr⟩).trans (γ.val.toPiecewiseC1Curve_apply ⟨r, hr⟩).symm
  have h := Geo0702.transport_subdivision_independent C (γ := c) (η := d) hcd s t
    (Geo0702.fiberCast (E := TangentSpace S) ((hc s).trans γ.property.1).symm x)
  dsimp only [Geo0702.BasedPath.parallelTransport, Geo0702.parallelTransport,
    Geo0702.parallelTransportAt]
  have h' := congrArg (Geo0702.fiberCast (E := TangentSpace S)
    ((γ.val.toPiecewiseC1Curve_apply t).trans γ.property.2)) h
  simpa only [fiberCast_trans (E := TangentSpace S)] using h'

open Filter SmoothManifolds.PathIntegration SmoothManifolds.MapData
  SmoothManifolds.TangentBundleData P202.GeodesicData P202.Geometry.GeodesicIVP
open scoped Topology

/-- A segment's extension across the endpoints supplies its smooth interval trace. -/
private theorem segment_smoothInterval {C : Connection (tangentBundle S)} {a b : ℝ}
    (γ : Segment C a b) :
    SmoothOnInterval S (fun r => (γ.phaseRepresentative r).1) a b := by
  obtain ⟨I, q, hsub, hq, heq⟩ := γ.extends_geodesic
  obtain ⟨G, _, hbridge⟩ := spray_exists S C
  have hqi := (hbridge I q).mpr hq
  let c := fun r => (q r).1
  have hc : ContinuousOn c I.carrier := fun t ht => (hq t ht).1.1.mono (subset_univ _)
  have hsame : EqOn (fun r => (γ.phaseRepresentative r).1) c (Icc a b) :=
    fun t ht => congrArg Sigma.fst ((Geo0702.GeodesicSegment.phaseRepresentative_on γ ht).trans
      (heq ⟨t, ht⟩).symm)
  apply smoothOnInterval_congr S c _ _ hsame
  refine ⟨γ.ordered.le, hc.mono hsub, ?_⟩
  intro t ht hab
  have hparameter := add_tendsto_interval hab ht
  refine ⟨by simp, ?_, ?_⟩
  · change Tendsto (fun r : ℝ => c (t + r)) _ (𝓝 (c (t + 0)))
    rw [add_zero]
    have hct : Tendsto c (𝓝[Icc a b] t) (𝓝 (c t)) := hc.mono hsub t ht
    exact hct.comp hparameter
  · intro d hd hp
    let U := I.carrier ∩ c ⁻¹' d.source
    have hU : IsOpen U := hc.isOpen_inter_preimage I.isOpen d.open_source
    have htU : t ∈ U := ⟨hsub ht, hp⟩
    have hcoords (r : ℝ) (hr : r ∈ U) :
        ContDiffAt ℝ ∞ (fun z => (d (c z)).val) r := by
      have hπ := SmoothManifolds.TangentBundle.projection_smooth S (tangentStructure S)
      obtain ⟨e, he, heq⟩ := (phaseManifold S).smoothStructure.property.1.1 (q r)
      obtain ⟨V, hV, hpV, f, hf, hrep⟩ := (hπ (q r)).2 e he d hd heq hr.2
      exact (((hf.contDiffAt (hV.mem_nhds hpV)).comp r (hqi.2 r hr.1 e he heq).1).congr_of_eventuallyEq)
          (hrep.comp_tendsto (hqi.1.continuousAt (I.isOpen.mem_nhds hr.1))).symm
    let shift : ℝ → ℝ := fun r => t + r
    refine ⟨shift ⁻¹' U, hU.preimage (by fun_prop), by simpa [shift] using htU,
      fun r => (d (c (shift r))).val, ?_, .rfl⟩
    intro r hr
    exact ((hcoords (shift r) hr).comp r (by fun_prop)).contDiffWithinAt

open private singleSubdivision from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Base

private def segmentBasedPath {C : Connection (tangentBundle S)} {a b : ℝ}
    (γ : Segment C a b) : Geo0702.BasedPath S a b (γ.phase γ.left).1 (γ.phase γ.right).1 := by
  let c : ℝ → M := fun r => (γ.phaseRepresentative r).1
  let f : Icc a b → M := fun r => (γ.phase r).1
  have hc : PiecewiseSmoothOn S c a b := by
    apply piecewiseSmoothOn_of_smoothPieces S c (singleSubdivision γ.ordered)
    intro i hi
    have hzero : i = 0 := by change i < 1 at hi; omega
    simpa [singleSubdivision, hzero, c] using segment_smoothInterval γ
  refine ⟨⟨γ.ordered.le, f, Geo0702.piecewiseSmoothOn_congr hc ?_⟩, rfl, rfl⟩
  intro r hr
  rw [show IccExtend γ.ordered.le f r = f ⟨r, hr⟩ from IccExtend_val _ _ ⟨r, hr⟩]
  exact (segmentCurve_apply γ ⟨r, hr⟩).symm

theorem segment : segmentType := by
  intro n M _ S g hR a b γ X Y Z
  have hmatch (x : TangentSpace S (γ.phase γ.left).1) :
      basedTransportValue (LC g) (segmentBasedPath γ) x =
        (segmentTransportValue g γ γ.left γ.right).val x := by
    rw [Geo0702.GeodesicSegment.parallelTransport_apply]
    exact basedTransport_of_curve (LC g) (segmentBasedPath γ) (segmentCurveValue γ)
      (segmentCurve_apply γ) x
  simpa only [hmatch] using (based g hR (segmentBasedPath γ)).1 X Y Z

private theorem intertwines_reindex
    {m : ℕ} {N : Type*} [TopologicalSpace N] {T : SmoothManifolds.AtlasData.SmoothManifold m .euclidean N}
    {g : P202.MetricData.RiemannianMetric S} {h : P202.MetricData.RiemannianMetric T}
    {p p' : M} {q q' : N} (A : TangentIsometry g h p q) (hp : p = p') (hq : q = q')
    (hA : Intertwines ((Riem g).val p) ((Riem h).val q) A.val) :
    Intertwines ((Riem g).val p') ((Riem h).val q') (A.reindex hp hq).val := by
  subst p'
  subst q'
  exact hA

theorem prefixTransport : prefixType := by
  intro n M _ S g hR γ i
  induction i using Fin.induction with
  | zero => intro X Y Z; rfl
  | succ i ih =>
    let η := γ.segment i
    let P := (prefixTransportValue g γ i.castSucc).val
    let Q := ((segmentTransportValue g η η.left η.right).reindex
      (γ.starts i) (γ.finishes i)).val
    have hQ : Intertwines ((Riem g).val (γ.point i.castSucc))
        ((Riem g).val (γ.point i.succ)) Q :=
      intertwines_reindex _ _ _ (segment g hR η)
    intro X Y Z
    change Q (P ((Riem g).val (γ.point 0) X Y Z)) =
      (Riem g).val (γ.point i.succ) (Q (P X)) (Q (P Y)) (Q (P Z))
    rw [ih X Y Z]
    exact hQ _ _ _

theorem attainable : attainableType := by
  intro n M _ S m N _ T g h p q I hg hh hI
  rintro x y A ⟨γ, δ, hp, rfl, rfl, rfl⟩ X Y Z
  let P := (prefixTransportValue g γ (Fin.last γ.pieces)).val
  let Q := (prefixTransportValue h δ (Fin.last δ.pieces)).val
  let J := (I.reindex hp.source_start.symm hp.target_start.symm).val
  have hJ : Intertwines ((Riem g).val (γ.point 0)) ((Riem h).val (δ.point 0)) J :=
    intertwines_reindex I _ _ hI
  have hP : P ((Riem g).val (γ.point 0) (P.symm X) (P.symm Y) (P.symm Z)) =
      (Riem g).val _ X Y Z := by
    simpa only [P, LinearEquiv.apply_symm_apply] using
      prefixTransport g hg γ (Fin.last γ.pieces) (P.symm X) (P.symm Y) (P.symm Z)
  change Q (J (P.symm ((Riem g).val _ X Y Z))) =
    (Riem h).val _ (Q (J (P.symm X))) (Q (J (P.symm Y))) (Q (J (P.symm Z)))
  rw [← hP, LinearEquiv.symm_apply_apply, hJ]
  exact prefixTransport h hh δ (Fin.last δ.pieces) _ _ _

private theorem intertwines_cast_iff (R : P202.CurvatureData.CurvatureTensor S)
    {p p' q q' : M} (hp : p = p') (hq : q = q')
    (P : TangentSpace S p → TangentSpace S q) :
    Intertwines (R.val p') (R.val q')
      (fun x => Geo0702.fiberCast hq (P (Geo0702.fiberCast hp.symm x))) ↔
    Intertwines (R.val p) (R.val q) P := by
  cases hp
  cases hq
  rfl

open Specs.GeoEleven.CurvatureDefs Specs.GeoEleven.ParallelTransport

theorem intrinsic : intrinsicType := by
  intro E M _ _ _ _ _ _ _ _ n e S hS g C R hC hrep hR a b p q γ
  obtain ⟨L, F, D, m, hL, hF, hD, _, hLC, hcomp⟩ :=
    GenomeCurvature.comparison e S hS
  obtain ⟨R', hR'⟩ := hcomp g C hC
  have hEq := hR'.unique R hrep
  subst R'
  obtain ⟨K, G, A, hK, hG, hA, _, hder, _⟩ := GenomeCurveDerivative.comparison e S hS
  have hKL := fiberComparison_unique K L hK hL
  subst K
  have hGF : G = F := by
    ext X x : 2
    exact (hG X x).trans (hF X x).symm
  subst G
  have hAD : A C = D C := by
    have hc : (A C).cov = (D C).cov := by
      apply LinearMap.ext
      intro X
      apply LinearMap.ext
      intro Y
      obtain ⟨U, rfl⟩ := F.surjective X
      obtain ⟨V, rfl⟩ := F.surjective Y
      exact (hA C U V).symm.trans (hD C U V)
    revert hc
    cases A C
    cases D C
    intro hc
    cases hc
    rfl
  let c := representative γ.val
  let s : Icc a b := ⟨a, left_mem_Icc.mpr c.ordered⟩
  let t : Icc a b := ⟨b, right_mem_Icc.mpr c.ordered⟩
  let B := LC (m g)
  let P := piecewiseTransportValue C c s t
  let Q := P202.ParallelData.transport B c s t
  have htransport (v : _root_.TangentSpace 𝓘(ℝ, E) (c s)) :
      L (c t) (P v) = Q (L (c s) v) := by
    let f := P202.ParallelData.selectedField B c s (L (c s) v)
    have hf := Geo0701.C0104.selectedField_parallel B c s (L (c s) v)
    let V (r : ℝ) := (L (c r)).symm (f r)
    have hV : PiecewiseParallel C c V := by
      intro i hi r hr
      apply (hder C c V _ r 0 hr (uniqueDiffOn_Icc hi r hr)).mpr
      simpa only [hAD, (hLC g C).mp hC, map_zero, V, LinearEquiv.apply_symm_apply]
        using hf.1.2.2 i hi r hr
    have hVs : V s = v := by
      change (L (c s)).symm (f s) = v
      rw [show f s = L (c s) v from hf.2, LinearEquiv.symm_apply_apply]
    rw [← hVs, show P (V s) = V t from piecewiseTransport_realizes hS C c s t V hV]
    simp only [V, LinearEquiv.apply_symm_apply, hVs]
    rfl
  have hparallel := hR'.parallel.mp hR
  let hs : c s = p := (representative_apply γ.val s).trans γ.property.1
  let ht : c t = q := (representative_apply γ.val t).trans γ.property.2
  have hmarked (x : TangentSpace S p) :
      basedTransportValue B γ x =
        Geo0702.fiberCast ht (Q (Geo0702.fiberCast hs.symm x)) :=
    basedTransport_of_curve B γ c (representative_apply γ.val) x
  have hQ := (intertwines_cast_iff (Riem (m g)) hs ht Q).mp
    (by simpa only [← hmarked] using (based (m g) hparallel γ).1)
  have hP : Intertwines (R.val (c s)) (R.val (c t)) P := by
    intro x y z
    apply (L (c t)).injective
    rw [htransport, hR'.curvature, hR'.curvature, htransport, htransport, htransport]
    exact hQ _ _ _
  refine ⟨hP, ?_⟩
  obtain ⟨U, hU, _⟩ := (GeoEleven.ParallelTransport.piecewiseLaws hS C c).1 s t
  have h : Intertwines (R.val (c s)) (R.val (c t)) U := by
    intro x y z
    simpa only [hU] using hP x y z
  intro y z
  simpa only [hU] using (show
    ricciValue R (c t) (U y) (U z) = ricciValue R (c s) y z
    from contraction_preserved U h y z)

end

end GeoEleven.ParallelCurvatureTransport
