import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.GeodesicBasic
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.GenomeCurveDerivative
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0106
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.GenomeTangent
import Batteries.Tactic.OpenPrivate

open Set Filter
open scoped ContDiff Manifold Topology Bundle
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
open SmoothManifolds.MaximalFlowData (CurveFamily flow flowDomain FlowSmoothAt)
open P202.ConnectionData P202.MetricData P202.ExponentialData

namespace GeoEleven.GeodesicBasic

open Specs.GeoEleven.GeodesicBasic Specs.GeoEleven.GeodesicDefs
open Specs.GeoEleven.AffineDefs
open GeoEleven.GenomeAtlas (Matches)
open GeoEleven.GenomeTangent (Evaluates totalEquiv)

noncomputable section

set_option maxHeartbeats 1200000

abbrev IsMaximalThrough := @IsMaximalThroughValue
abbrev IsMaximalFamily := @IsMaximalFamilyValue

theorem maximal_unique : maximal_uniqueType := by
  intro E M _ _ _ _ _ _ C w J K q r hq hr
  have hqr := hq.2.2.2 K r hr.1 hr.2.1 hr.2.2.1
  have hrq := hr.2.2.2 J q hq.1 hq.2.1 hq.2.2.1
  exact ⟨Subset.antisymm hrq.1 hqr.1, hrq.2.symm⟩

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E]
  {n : ℕ} {S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean M}

local notation "IE" => 𝓘(ℝ, E)
local notation "TM" => TangentBundle IE M
local notation "TS" => SmoothManifolds.TangentData.TangentSpace
local notation "Phase" => P202.GeodesicData.Phase


private def transferFamily (L : ∀ p : M, TangentSpace IE p ≃ₗ[ℝ] TS S p) (F : CurveFamily (Phase S)) : CurveFamily TM where
  interval w := F.interval (totalEquiv (E := E) (S := S) L w)
  curve w t := (totalEquiv (E := E) (S := S) L).symm (F.curve (totalEquiv (E := E) (S := S) L w) t)

omit [T2Space M] [SecondCountableTopology M] [FiniteDimensional ℝ E] in
private theorem transfer_maximal (L : ∀ p : M, TangentSpace IE p ≃ₗ[ℝ] TS S p) (C : AffineConnectionValue (M := M) IE)
    (C' : Connection (tangentBundle S))
    (hgeo : ∀ (γ : ℝ → M) (V : (t : ℝ) → TangentSpace IE (γ t)) (s : Set ℝ),
      IsOpen s → (IsGeodesicOnValue C γ V s ↔
        P202.GeodesicData.IsGeodesicOn S C' s (fun t => ⟨γ t, L (γ t) (V t)⟩)))
    (F : CurveFamily (Phase S)) (hF : P202.GeodesicData.IsMaximalFamily S C' F) :
    IsMaximalFamily C (transferFamily L F) := by
  intro w
  let Q := totalEquiv (E := E) (S := S) L
  let J := F.interval (Q w)
  let q := F.curve (Q w)
  have h := hF (Q w)
  have hsol (K : D13Unified.OpenTimeInterval) (r : ℝ → TM) :
      IsGeodesicOnValue C (fun t => (r t).proj) (fun t => (r t).2) K.carrier ↔
        P202.GeodesicData.IsGeodesicOn S C' K.carrier (Q ∘ r) :=
    hgeo _ _ _ K.isOpen
  have heq : Q ∘ (Q.symm ∘ q) = q := funext fun t => Q.apply_symm_apply _
  refine ⟨h.1, Q.symm_apply_eq.mpr h.2.1, (hsol J _).mpr (heq.symm ▸ h.2.2.1), ?_⟩
  intro K r h0 hr hG
  have hinit : (Q ∘ r) 0 = Q w := congrArg Q hr
  obtain ⟨hle, he⟩ := h.2.2.2 K (Q ∘ r) h0 hinit ((hsol K r).mp hG)
  exact ⟨hle, fun t ht => Q.symm_apply_eq.mpr (he ht)⟩

omit [T2Space M] [SecondCountableTopology M] [FiniteDimensional ℝ E] in
private theorem exponential_iff (C : AffineConnectionValue (M := M) IE)
    (F : CurveFamily TM) (hF : IsMaximalFamily C F)
    (p : M) (v : TangentSpace IE p) (q : M) :
    GeodesicExponentialAtValue C p v q ↔
      1 ∈ (F.interval ⟨p, v⟩).carrier ∧ (F.curve ⟨p, v⟩ 1).proj = q := by
  have h := hF ⟨p, v⟩
  constructor
  · rintro ⟨s, γ, V, hs, hc, h0, h1, hg, hi, hq⟩
    let K : D13Unified.OpenTimeInterval := ⟨⟨s, ⟨0, h0⟩, hc⟩, hs⟩
    obtain ⟨hle, he⟩ := h.2.2.2 K (fun t => ⟨γ t, V t⟩) h0 hi hg
    exact ⟨hle h1, (congrArg Bundle.TotalSpace.proj (he h1)).trans hq⟩
  · rintro ⟨h1, hq⟩
    let J := F.interval ⟨p, v⟩
    let r := F.curve ⟨p, v⟩
    exact ⟨J.carrier, (fun t => (r t).proj), (fun t => (r t).2),
      J.isOpen, J.ordConnected, h.1, h1, h.2.2.1, h.2.1, hq⟩

omit [T2Space M] [SecondCountableTopology M] [FiniteDimensional ℝ E] in
private theorem transfer_radial (L : ∀ p : M, TangentSpace IE p ≃ₗ[ℝ] TS S p) (C : AffineConnectionValue (M := M) IE)
    (C' : Connection (tangentBundle S)) (F : CurveFamily (Phase S))
    (hF : P202.GeodesicData.IsMaximalFamily S C' F)
    (hmax : IsMaximalFamily C (transferFamily L F))
    (p : M) (v : TangentSpace IE p) (t : ℝ) :
    (t ∈ ((transferFamily L F).interval ⟨p, v⟩).carrier ↔
      t • v ∈ geodesicExpDomainValue C p) ∧
    ∀ ht : t • v ∈ geodesicExpDomainValue C p,
      geodesicExpValue C p ⟨t • v, ht⟩ = ((transferFamily L F).curve ⟨p, v⟩ t).proj := by
  have htime : t • v ∈ geodesicExpDomainValue C p ↔
      (⟨p, t • L p v⟩ : Phase S) ∈ exponentialDomain F := by
    change (∃ q, GeodesicExponentialAtValue C p (t • v) q) ↔ _
    simp only [exponential_iff C (transferFamily L F) hmax, exists_and_left, exists_eq', and_true,
      exponentialDomain, mem_ofPred_eq]
    change (1 ∈ (F.interval ⟨p, L p (t • v)⟩).carrier) ↔ _
    rw [map_smul]
  have hr := Geo0701.C0106.radial_identity S C' F hF p (L p v) t
  refine ⟨hr.1.trans htime.symm, ?_⟩
  intro ht
  have hend := ((exponential_iff C (transferFamily L F) hmax p (t • v) _).mp
    (Classical.choose_spec ht)).2
  have heq : ((transferFamily L F).curve ⟨p, t • v⟩ 1).proj =
      fiberExponential F p (t • L p v) := by
    change (F.curve ⟨p, L p (t • v)⟩ 1).1 = _
    rw [map_smul]
    rfl
  exact hend.symm.trans (heq.trans (hr.2 (hr.1.mpr (htime.mp ht))))

open private eval_of_coordinates from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.GenomeTangent

omit [T2Space M] [SecondCountableTopology M] [FiniteDimensional ℝ E] in
set_option maxHeartbeats 2000000 in
private theorem transfer_smooth (L : ∀ p : M, TangentSpace IE p ≃ₗ[ℝ] TS S p) {a : E ≃L[ℝ] Euclidean n} (hS : Matches a S)
    (hL : ∀ p, Evaluates (E := E) (S := S) p (L p)) (C' : Connection (tangentBundle S))
    (F : CurveFamily (Phase S)) (hF : P202.GeodesicData.IsMaximalFamily S C' F) :
    IsOpen (flowDomain (transferFamily L F)) ∧
    ContMDiffOn (𝓘(ℝ).prod (IE).tangent) (IE).tangent ∞
      (flow (transferFamily L F)) (flowDomain (transferFamily L F)) := by
  let B := tangentStructure S
  let Q := totalEquiv (E := E) (S := S) L
  let b := (a.prodCongr a).trans B.productCoordinates.linearEquiv
  let c (w : TM) := chartAt E w.proj
  let e (w : TM) := GeoEleven.GenomeAtlas.chart a (c w)
  have he (w : TM) : e w ∈ S.smoothStructure.val := by
    rw [hS]
    exact ⟨_, IsManifold.chart_mem_maximalAtlas w.proj, rfl⟩
  let d (w : TM) := B.chart (e w) (he w)
  have hd (w : TM) : d w ∈ (P202.GeodesicData.phaseManifold S).smoothStructure.val :=
    SmoothManifolds.TangentBundle.chart_mem S B (e w) (he w)
  let j (w : TM) := extChartAt (IE).tangent w
  have hsrc (w v : TM) : Q v ∈ (d w).source ↔ v ∈ (j w).source := by
    change Q v ∈ (B.chart (e w) (he w)).source ↔ _
    rw [B.chart_source, extChartAt_source]
    exact (TangentBundle.mem_chart_source_iff v w).symm
  -- The chart comparison uses the canonical phase atlas and the actual fiber derivative.
  have hcoord (w v : TM) (hv : v ∈ (j w).source) :
      (d w (Q v)).val = b (j w v) := by
    have hv' : v.proj ∈ (c w).source :=
      (TangentBundle.mem_chart_source_iff v w).mp (by simpa only [j, extChartAt_source] using hv)
    change ((B.chart (e w) (he w)) (Q v)).val = _
    rw [B.chart_apply _ _ _ hv']
    let K := B.fiberCoordinates.equiv (e w) (he w) v.proj hv'
    have hK := B.fiberCoordinates.isCoordinates (e w) (he w) v.proj hv'
    have hfiber : K (L v.proj v.2) = a (mfderiv IE IE (c w) v.proj v.2) := by
      rw [← K.apply_symm_apply (a (mfderiv IE IE (c w) v.proj v.2))]
      congr 1
      obtain ⟨xs, hxs, hxsCoord⟩ := hK
      apply Subtype.ext
      apply LinearMap.ext
      intro g
      obtain ⟨r, hr⟩ := Quotient.exists_rep g.val
      exact (hL v.proj v.2 g r hr).trans
        (eval_of_coordinates a S hS (c w) (IsManifold.chart_mem_maximalAtlas w.proj)
          v.proj hv' K ⟨xs, hxs, hxsCoord⟩ v.2 g r hr).symm
    change B.productCoordinates.linearEquiv (a (c w v.proj), K (L v.proj v.2)) = _
    rw [hfiber]
    have ht := congrArg (Bundle.TotalSpace.toProd E E)
      (tangentMap_chart (I := IE) (p := w) (q := v) hv')
    exact congrArg b ht
  have hj (w : TM) : w ∈ (j w).source := mem_extChartAt_source w
  have hQ : Continuous Q := by
    apply continuous_iff_continuousAt.mpr
    intro w
    have hw : Q w ∈ (d w).source := (hsrc w w).mpr (hj w)
    let b' : ModelProd E E ≃ₜ ModelSpace (n+n) .euclidean :=
      GeoEleven.GenomeAtlas.modelHomeomorph b
    have heq : (fun v => (d w).symm (b' (j w v))) =ᶠ[𝓝 w] Q := by
      filter_upwards [extChartAt_source_mem_nhds (I := (IE).tangent) w] with v hv
      have hh : b' (j w v) = d w (Q v) := Subtype.ext (hcoord w v hv).symm
      rw [hh, (d w).left_inv ((hsrc w v).mpr hv)]
    apply ContinuousAt.congr _ heq
    apply ((d w).symm.continuousAt ?_).comp
      (b'.continuous.continuousAt.comp (continuousAt_extChartAt (I := (IE).tangent) w))
    have hh : b' (j w w) = d w (Q w) := Subtype.ext (hcoord w w (hj w)).symm
    change b' (j w w) ∈ (d w).target
    rw [hh]
    exact (d w).map_source hw
  have hQinv : Continuous Q.symm := by
    apply continuous_iff_continuousAt.mpr
    intro y
    let w := Q.symm y
    have hw : y ∈ (d w).source := by
      rw [← Q.apply_symm_apply y]
      exact (hsrc w w).mpr (hj w)
    have heq : (fun v => (j w).symm (b.symm (d w v).val)) =ᶠ[𝓝 y] Q.symm := by
      filter_upwards [(d w).open_source.mem_nhds hw] with v hv
      have hv' : Q.symm v ∈ (j w).source := (hsrc w (Q.symm v)).mp (by simpa using hv)
      have hh := hcoord w (Q.symm v) hv'
      simp only [Equiv.apply_symm_apply] at hh
      rw [hh, ContinuousLinearEquiv.symm_apply_apply, (j w).left_inv hv']
    apply ContinuousAt.congr _ heq
    have hin : b.symm (d w y).val ∈ (j w).target := by
      have hh := hcoord w w (hj w)
      rw [Q.apply_symm_apply] at hh
      rw [hh, ContinuousLinearEquiv.symm_apply_apply]
      exact (j w).map_source (hj w)
    have hdval : ContinuousAt (fun v => (d w v).val) y :=
      continuous_subtype_val.continuousAt.comp ((d w).continuousAt hw)
    have hlin : ContinuousAt (fun v => b.symm (d w v).val) y :=
      b.symm.continuous.continuousAt.comp hdval
    exact ContinuousAt.comp (f := fun v : Phase S => b.symm (d w v).val)
      (continuousAt_extChartAt_symm'' hin) hlin
  let P : ℝ × TM → ℝ × Phase S := Prod.map id Q
  have hP : Continuous P := continuous_fst.prodMk (hQ.comp continuous_snd)
  obtain ⟨hopen, hflow⟩ := Geo0701.C0105.domain_open_smooth S C' F hF
  refine ⟨hopen.preimage hP, ?_⟩
  intro z hz
  let f := flow (transferFamily L F)
  have hz' : P z ∈ flowDomain F := hz
  have hfs := (hflow (P z) hz').1
  have hcont : ContinuousAt f z :=
    hQinv.continuousAt.comp (hfs.1.comp hP.continuousAt)
  apply ContMDiffAt.contMDiffWithinAt
  apply contMDiffAt_iff.mpr
  refine ⟨hcont, ?_⟩
  let k := extChartAt (𝓘(ℝ).prod (IE).tangent) z
  have hk : k = (PartialEquiv.refl ℝ).prod (j z.2) := by
    dsimp only [k, j]
    rw [extChartAt_prod, extChartAt_model_space_eq_id]
  have hkz : z ∈ k.source := mem_extChartAt_source z
  let b₂ := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr b
  have hcoordProd (x : ℝ × TM) (hx : x ∈ k.source) :
      ((P x).1, (d z.2 (P x).2).val) = b₂ (k x) := by
    rw [hk] at hx ⊢
    exact Prod.ext rfl (hcoord z.2 x.2 hx.2)
  have hcancel (x : ℝ × TM) : Q (f x) = flow F (P x) := Q.apply_symm_apply _
  have hout := (hcancel z).symm
  obtain ⟨U, hU, hzU, H, hH, hEq⟩ := hfs.2 (d z.2) (hd z.2) (d (f z)) (hd (f z))
    ((hsrc z.2 z.2).mpr (hj z.2)) (hout.symm ▸ (hsrc (f z) (f z)).mpr (hj (f z)))
  rw [hcoordProd z hkz] at hzU
  have hsmooth : ContDiffAt ℝ ∞ (fun u => b.symm (H (b₂ u))) (k z) :=
    b.symm.contDiff.contDiffAt.comp (k z)
      ((hH.contDiffAt (hU.mem_nhds hzU)).comp (k z) b₂.contDiff.contDiffAt)
  have hEq' := hP.continuousAt.eventually hEq
  have hnear : ∀ᶠ x in 𝓝 z, f x ∈ (j (f z)).source :=
    hcont (extChartAt_source_mem_nhds (I := (IE).tangent) (f z))
  have ht := extChartAt_target_mem_nhds (I := 𝓘(ℝ).prod (IE).tangent) z
  have hinv : ContinuousAt k.symm (k z) := continuousAt_extChartAt_symm (I := 𝓘(ℝ).prod (IE).tangent) z
  -- Transport the local extension through the time-product chart germ.
  have hloc : (fun u => b.symm (H (b₂ u))) =ᶠ[𝓝 (k z)]
      (j (f z) ∘ f ∘ k.symm) := by
    have hback : Tendsto k.symm (𝓝 (k z)) (𝓝 z) := by
      simpa only [ContinuousAt, k.left_inv hkz] using hinv
    filter_upwards [ht, hback.eventually hEq', hback.eventually hnear] with u hu hEqU hnearU
    have hs : k.symm u ∈ k.source := k.map_target hu
    rw [hcoordProd (k.symm u) hs, k.right_inv hu] at hEqU
    have hh := hcoord (f z) (f (k.symm u)) hnearU
    rw [hcancel] at hh
    change b.symm (H (b₂ u)) = j (f z) (f (k.symm u))
    rw [hEqU, hh, ContinuousLinearEquiv.symm_apply_apply]
  exact (hsmooth.congr_of_eventuallyEq hloc.symm).contDiffWithinAt

theorem family_exists : family_existsType := by
  intro E M _ _ _ _ _ _ _ _ C
  obtain ⟨a⟩ := GeoEleven.GenomeAtlas.coordinates E
  obtain ⟨S, hS⟩ := GeoEleven.GenomeAtlas.toGenome (M := M) a
  obtain ⟨L, _, A, hL, _, _, _, _, hgeo⟩ := GeoEleven.GenomeCurveDerivative.comparison a S hS
  obtain ⟨F, hF⟩ := Geo0701.C0105.family_exists S (A C)
  have hmax := transfer_maximal L C (A C) (hgeo C) F hF
  obtain ⟨hopen, hsm⟩ := transfer_smooth L hS hL (A C) F hF
  refine ⟨transferFamily L F, hmax, hopen, hsm, ?_, transfer_radial L C (A C) F hF hmax⟩
  exact (Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, E) : M → Type _)).comp_contMDiffOn hsm

end
end GeoEleven.GeodesicBasic
