import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.ConvexNormal
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.ConfinedSegments

set_option autoImplicit false

namespace Geo0702.Causal

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.TangentBundleData SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.GeodesicData P202.ExponentialData P202.ConvexNormalData
  P202.MetricData P202.Geometry.ConvexNormalNeighborhoods
open P202.ExponentialJacobiData (selectedChart selectedCoordinates)
open P202.Geometry
open Specs.Geo0702.Causal.NormalData Specs.Geo0702.Causal.Conventions
open Set Filter
open scoped Topology

universe u
noncomputable section

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

/-- The zero geodesic stays in the chart region for the whole unit interval.
A tube around that compact time slice gives uniform control for nearby endpoints. -/
private theorem shortSegments_stay
    (C : Connection (tangentBundle S)) (F : CurveFamily (Phase S))
    (hF : IsMaximalFamily S C F) (x : M)
    (W : Set M) (hW : IsOpen W) (hxW : x ∈ W)
    (L : OpenPartialHomeomorph (Phase S) (M × M))
    (hx : (x, x) ∈ L.target) (hzero : L.symm (x, x) = ⟨x, 0⟩) :
    ∃ B : Set M, IsOpen B ∧ x ∈ B ∧
      ∀ p ∈ B, ∀ q ∈ B, ∀ t ∈ Icc (0 : ℝ) 1, (F.curve (L.symm (p, q)) t).1 ∈ W := by
  let D := flowDomain F ∩ (fun z : ℝ × Phase S => (F.curve z.2 z.1).1) ⁻¹' W
  have hflow := GeodesicIVP.domain_open_smooth S C F hF
  have hD : IsOpen D :=
    (show ContinuousOn (fun z : ℝ × Phase S => (F.curve z.2 z.1).1) (flowDomain F) from
      fun z hz => (hflow.2 z hz).2.1.continuousWithinAt).isOpen_inter_preimage hflow.1 hW
  let K : Set (ℝ × (M × M)) :=
    (univ ×ˢ L.target) ∩ (fun z : ℝ × (M × M) => (z.1, L.symm z.2)) ⁻¹' D
  have hK : IsOpen K := by
    apply ContinuousOn.isOpen_inter_preimage _ (isOpen_univ.prod L.open_target) hD
    exact continuous_fst.continuousOn.prodMk
      (L.symm.continuousOn.comp continuous_snd.continuousOn fun _ hz => hz.2)
  obtain ⟨_, Y, _, hY, hI, hpt, hprod⟩ := generalized_tube_lemma
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (isCompact_singleton (x := (x,x))) hK
    (by
      rintro ⟨t, z⟩ ⟨_, hz⟩
      have hz' : z = (x,x) := hz
      subst z
      refine ⟨⟨mem_univ _, hx⟩, ?_⟩
      change (t, L.symm (x,x)) ∈ D
      rw [hzero]
      obtain ⟨ht, hc⟩ := ExponentialNormalCoordinates.zero_family C F hF x
      refine ⟨?_, ?_⟩
      · change t ∈ (F.interval ⟨x, 0⟩).carrier
        rw [ht]
        exact mem_univ _
      · change (F.curve ⟨x,0⟩ t).1 ∈ W
        rwa [hc t])
  obtain ⟨B, hB, hxB, hBB⟩ := diagonal_product_neighborhood
    (hY.mem_nhds (hpt (mem_singleton (x,x))))
  refine ⟨B, hB, hxB, fun p hp q hq t ht => ?_⟩
  have hpq : (p,q) ∈ B ×ˢ B := ⟨hp, hq⟩
  have htpq : (t,(p,q)) ∈ K := hprod ⟨hI ht, hBB hpq⟩
  exact htpq.2.2

private def branchLog (L : OpenPartialHomeomorph (Phase S) (M × M))
    (p q : M) : TangentSpace S p :=
  let e := selectedChart S p
  let E := selectedCoordinates S p
  E.symm (fiberLog L p E e.val e.property.1 e.property.2 q)

private theorem branchLog_reconstruct (F : CurveFamily (Phase S))
    (L : OpenPartialHomeomorph (Phase S) (M × M))
    (hL : EqOn L (endpointMap S F) L.source) {p q : M} (hpq : (p,q) ∈ L.target) :
    L.symm (p,q) = (⟨p, branchLog L p q⟩ : Phase S) :=
  fiberLog_reconstruct F L hL p _ _ _ _ q hpq

/-- The fiber domain is the pullback of an open restriction of the endpoint
inverse branch along the fixed-base tangent inclusion. -/
private theorem branchLog_fiberOpen
    (F : CurveFamily (Phase S)) (L : OpenPartialHomeomorph (Phase S) (M × M))
    (hL : EqOn L (endpointMap S F) L.source)
    {U : Set M} (hU : IsOpen U) (p : M) (hp : ∀ q ∈ U, (p,q) ∈ L.target) :
    @IsOpen _ (fiberTopology S p) (branchLog L p '' U) := by
  let E := selectedCoordinates S p
  let j : Euclidean n → Phase S := fun z => ⟨p, E.symm z⟩
  let D := L.source ∩ (fun w => (L w).2) ⁻¹' U
  have hD : IsOpen D :=
    (continuous_snd.comp_continuousOn L.continuousOn).isOpen_inter_preimage L.open_source hU
  change @IsOpen _ (TopologicalSpace.induced E inferInstance) (branchLog L p '' U)
  refine isOpen_induced_iff.mpr ⟨j ⁻¹' D,
    hD.preimage (ExponentialNormalCoordinates.fiberInclusion_continuous_basis p E), ?_⟩
  ext v
  change j (E v) ∈ D ↔ v ∈ branchLog L p '' U
  have hj : j (E v) = (⟨p,v⟩ : Phase S) := by simp [j]
  rw [hj]
  constructor
  · rintro ⟨hv, hq⟩
    let q := (L (⟨p,v⟩ : Phase S)).2
    have hf : L (⟨p,v⟩ : Phase S) = (p,q) := Prod.ext
      ((congrArg Prod.fst (hL hv)).trans rfl) rfl
    have he := branchLog_reconstruct F L hL (hp q hq)
    rw [← hf, L.left_inv hv] at he
    exact ⟨q, hq, eq_of_heq (Sigma.mk.inj_iff.mp he).2.symm⟩
  · rintro ⟨q, hq, rfl⟩
    rw [← branchLog_reconstruct F L hL (hp q hq)]
    exact ⟨L.map_target (hp q hq), by
      change (L (L.symm (p,q))).2 ∈ U
      rw [L.right_inv (hp q hq)]
      exact hq⟩

private theorem branchLog_fiberSmooth
    (C : Connection (tangentBundle S)) (F : CurveFamily (Phase S))
    (hF : IsMaximalFamily S C F) (L : OpenPartialHomeomorph (Phase S) (M × M))
    (hL : EqOn L (endpointMap S F) L.source)
    (hi : ManifoldSmoothOn (endpointAtlas S) (phaseManifold S).smoothStructure.val L.symm L.target)
    (hdom : L.source ⊆ exponentialDomain F)
    {U : Set M} (p : M) (hp : ∀ q ∈ U, (p,q) ∈ L.target) :
    SmoothFiberInversePair p U (branchLog L p '' U) (branchLog L p) (fiberExponential F p) := by
  let E := selectedCoordinates S p
  let e := selectedChart S p
  have hlog (q : M) (hq : q ∈ U) :
      ManifoldContDiffToEuclideanAt (⊤ : ℕ∞) S.smoothStructure.val
        (fun z => E (branchLog L p z)) q := by
    simpa only [branchLog, LinearEquiv.apply_symm_apply, E, e] using
      fiberLog_smooth F L hL hi p E e.val e.property.1 e.property.2 q (hp q hq)
  have htime (v : TangentSpace S p) (hv : v ∈ branchLog L p '' U) :
      (⟨p,v⟩ : Phase S) ∈ exponentialDomain F := by
    obtain ⟨q, hq, rfl⟩ := hv
    rw [← branchLog_reconstruct F L hL (hp q hq)]
    exact hdom (L.map_target (hp q hq))
  let T := fiberTopology S p
  have hE : @Continuous _ _ T inferInstance E := continuous_induced_dom
  refine ⟨?_, ?_, fun c hc q hq => (hlog q hq.1).2 c hc hq.2, ?_⟩
  · intro q hq
    apply ContinuousAt.continuousWithinAt
    change Tendsto (branchLog L p) (𝓝 q) (@nhds _ (TopologicalSpace.induced E inferInstance) _)
    rw [nhds_induced, tendsto_comap_iff]
    exact (hlog q hq).1
  · intro v hv
    apply ContinuousAt.continuousWithinAt
    have hf : @ContinuousAt _ _ T inferInstance (fun w => (⟨p, w⟩ : Phase S)) v := by
      simpa only [Function.comp_def, LinearEquiv.symm_apply_apply] using
        ((ExponentialNormalCoordinates.fiberInclusion_continuous_basis p E).comp hE).continuousAt (x := v)
    exact (ExponentialNormalCoordinates.exponential_smooth C F hF _ (htime v hv)).1.comp hf
  · intro d hd v hv hvd
    apply ExponentialNormalCoordinates.fiberExponential_contDiffAt_basis C F hF p E d hd
    · change (⟨p, E.symm (E v)⟩ : Phase S) ∈ exponentialDomain F
      simpa only [LinearEquiv.symm_apply_apply] using htime v hv
    · change fiberExponential F p (E.symm (E v)) ∈ d.source
      simpa only [LinearEquiv.symm_apply_apply] using hvd

/-- Arbitrarily small convex normal neighborhoods for the pseudo-Riemannian
Levi-Civita connection and its given maximal geodesic family. -/
theorem exists_convexNormalNeighborhood :
    Specs.Geo0702.Causal.ConvexNormal.ExistsConvexNormalNeighborhood.{u} := by
  intro n M _ S g C hC F hF h x O hO hxO
  classical
  obtain ⟨r, V, L, hr, hV, hxV, hx0, hdom, hL, _, hi, hball, hVV, hinv⟩ :=
    uniform_inverse S h C F hF x
  obtain ⟨A, hA, hxA, hspeed⟩ := Geo0702.confinedSegments_initialSpeed g C hC F hF h x r hr
  obtain ⟨c, hc, hxc⟩ := S.smoothStructure.property.1.1 x
  let d : SmoothManifolds.BundleOperationsData.TangentIndex S := ⟨c, hc⟩
  have hxd : x ∈ (tangentBundle S).baseSet d := by
    rw [(tangentRealization S).baseSet d]
    exact hxc
  obtain ⟨W, hW, hxW, hWd, hconv⟩ := local_coordinate_square_convex C d x hxd
  obtain ⟨B, hB, hxB, hstay⟩ :=
    shortSegments_stay C F hF x W hW hxW L (hVV ⟨hxV,hxV⟩) (inverse_diagonal C F hF L hL x hx0)
  -- The selected segments stay in W, where the squared coordinate radius is convex.
  obtain ⟨δ, _, hU, hxU, hUN⟩ := coordinate_sublevel_neighborhood c x hxc
    (((B ∩ V) ∩ A) ∩ O) (((hB.inter hV).inter hA).inter hO)
    ⟨⟨⟨hxB,hxV⟩,hxA⟩,hxO⟩
  let U : Set M := {q ∈ c.source |
    (∑ i : Fin n, ((c q).val i - (c x).val i)^2) < δ^2}
  have hUB : U ⊆ B := fun _ hq => (hUN hq).1.1.1
  have hUV : U ⊆ V := fun _ hq => (hUN hq).1.1.2
  have hUA : U ⊆ A := fun _ hq => (hUN hq).1.2
  have htarget {p q : M} (hp : p ∈ U) (hq : q ∈ U) : (p,q) ∈ L.target :=
    hVV ⟨hUV hp, hUV hq⟩
  let log := branchLog L
  have hrec {p q : M} (hp : p ∈ U) (hq : q ∈ U) :
      L.symm (p,q) = (⟨p, log p q⟩ : Phase S) :=
    branchLog_reconstruct F L hL (htarget hp hq)
  have hsrc {p q : M} (hp : p ∈ U) (hq : q ∈ U) :
      (⟨p, log p q⟩ : Phase S) ∈ L.source :=
    hrec hp hq ▸ L.map_target (htarget hp hq)
  have htime (p : M) (hp : p ∈ U) (q : M) (hq : q ∈ U) :
      (⟨p, log p q⟩ : Phase S) ∈ exponentialDomain F := hdom (hsrc hp hq)
  have hexp {p q : M} (hp : p ∈ U) (hq : q ∈ U) :
      fiberExponential F p (log p q) = q := by
    have he := L.right_inv (htarget hp hq)
    rw [hrec hp hq, hL (hsrc hp hq)] at he
    exact congrArg Prod.snd he
  have hseg (p : M) (hp : p ∈ U) (q : M) (hq : q ∈ U) :
      IsAffineSegmentIn C U p q (F.curve ⟨p, log p q⟩) := by
    let w : Phase S := ⟨p, log p q⟩
    have hI : Icc (0 : ℝ) 1 ⊆ (F.interval w).carrier :=
      (F.interval w).ordConnected.out (hF w).1 (htime p hp q hq)
    have h0 : (F.curve w 0).1 = p := congrArg Sigma.fst (hF w).2.1
    have h1 : (F.curve w 1).1 = q := hexp hp hq
    have hWstay (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (F.curve w t).1 ∈ W := by
      simpa only [hrec hp hq] using hstay p (hUB hp) q (hUB hq) t ht
    have hgeo := (hF w).2.2.1
    have hcf := hconv (F.curve w) (fun t ht => hgeo t (hI ht)) hWstay
    refine ⟨h0, h1, ?_, F.interval w, F.curve w, hI, hgeo, fun _ _ => rfl⟩
    intro t ht
    refine ⟨(tangentRealization S).baseSet d ▸ hWd (hWstay t ht), ?_⟩
    exact convex_sublevel_segment hcf (by rw [h0]; exact hp.2) (by rw [h1]; exact hq.2) ht
  refine ⟨U, hxU, fun _ hq => (hUN hq).2, ⟨{
    maximalFamily := hF
    isOpen := hU
    log := log
    logSmooth := ?_
    timeOne := htime
    segment := hseg
    segment_unique := ?_
    fiberOpen := fun p hp => branchLog_fiberOpen F L hL hU p (fun _ => htarget hp)
    fiberZero := ?_
    fiberStarConvex := ?_
    fiberSmooth := fun p hp => branchLog_fiberSmooth C F hF L hL hi hdom p (fun _ => htarget hp)
  }⟩⟩
  · intro z hz
    exact SmoothManifolds.manifoldContDiffAt_congr (hi z (htarget hz.1 hz.2))
      (Filter.mem_of_superset ((hU.prod hU).mem_nhds hz) fun y hy => hrec hy.1 hy.2)
  · intro p hp q hq γ hγ
    obtain ⟨hγ0, hγ1, hγU, J, η, hJ, hη, heq⟩ := hγ
    have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
    have hη0 : (η 0).1 = p := (congrArg Sigma.fst (heq h0)).symm.trans hγ0
    have hη1 : (η 1).1 = q := (congrArg Sigma.fst (heq h1)).symm.trans hγ1
    -- Confinement puts the competitor's initial phase in the same inverse branch.
    have hb := hspeed J η hJ hη (fun t ht => by
      change (η t).1 ∈ A
      rw [← heq ht]
      exact hUA (hγU ht))
    have hw : η 0 ∈ L.source := hball _ (hη0 ▸ hUV hp) _ hb.le
    obtain ⟨_, hagree⟩ := (hF (η 0)).2.2.2 J η (hJ h0) rfl hη
    have hend : L (η 0) = (p,q) := by
      rw [hL hw]
      exact Prod.ext hη0 ((congrArg Sigma.fst (hagree (hJ h1))).trans hη1)
    have hwlog : η 0 = (⟨p, log p q⟩ : Phase S) := by
      rw [← hrec hp hq, ← hend, L.left_inv hw]
    intro t ht
    rw [heq ht, ← hwlog]
    exact (hagree (hJ ht)).symm
  · intro p hp
    refine ⟨p, hp, ?_⟩
    have hh := (hrec hp hp).symm.trans
      (inverse_diagonal C F hF L hL p (hball p (hUV hp) 0
        (by rw [SmoothMetrics.tangentNorm_zero]; exact hr.le)))
    exact eq_of_heq (Sigma.mk.inj_iff.mp hh).2
  · intro p hp
    rintro v ⟨q, hq, rfl⟩ a b ha hb hab
    rw [smul_zero, zero_add]
    have ht : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
    let w : Phase S := ⟨p, log p q⟩
    let z : M := (F.curve w b).1
    have hz : z ∈ U := (hseg p hp q hq).2.2.1 ht
    have hI : Icc (0 : ℝ) 1 ⊆ (F.interval w).carrier :=
      (F.interval w).ordConnected.out (hF w).1 (htime p hp q hq)
    have hnorm : tangentNorm h p (log p q) < r / 2 := by
      have hn := (hinv p (hUV hp) q (hUV hq)).2
      change (fun w : Phase S => tangentNorm h w.1 w.2) (L.symm (p,q)) < r / 2 at hn
      rwa [hrec hp hq] at hn
    have hscaled : (⟨p, b • log p q⟩ : Phase S) ∈ L.source := by
      apply hball p (hUV hp)
      rw [SmoothMetrics.tangentNorm_smul, abs_of_nonneg hb]
      exact (mul_le_of_le_one_left (SmoothMetrics.tangentNorm_nonneg h p _) ht.2).trans
        (by linarith)
    -- Stopping at time b gives the endpoint of the scaled initial velocity.
    have hends : L (⟨p, b • log p q⟩ : Phase S) = (p,z) :=
      (hL hscaled).trans (Prod.ext rfl
        (ExponentialNormalCoordinates.radial_identity_at C F hF p (log p q) b (hI ht)).2)
    have he := (hrec hp hz).symm
    rw [← hends, L.left_inv hscaled] at he
    exact ⟨z, hz, eq_of_heq (Sigma.mk.inj_iff.mp he).2⟩

end

end Geo0702.Causal
