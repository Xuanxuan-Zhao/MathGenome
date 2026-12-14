import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.BranchLength
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.CutPolarDomain
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Products

import MathGenome.Internal.RiemannianGeometry01.Geo0701.EndpointInverse
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Geo0701.BranchLength

open SmoothManifolds.ModelData SmoothManifolds.AtlasData
  SmoothManifolds.MapData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
  SmoothManifolds.ProductData SmoothManifolds.TangentBundleData
  SmoothManifolds.FrameData SmoothManifolds.PartitionData
open P202.MetricData P202.ConnectionData P202.GeodesicData P202.LeviCivitaData
  P202.ExponentialData P202.ExponentialJacobiData P202.ConvexNormalData P202.Geometry
open Set Filter
open scoped Topology

universe u

theorem branch_length_conditional (localInverse : Specs.Geo0701.EndpointInverse.localInverse.{u}) :
    Specs.Geo0701.BranchLength.branchLengthType.{u} := by
  intro n M inst S g C F hC hF p w hw₀ hw hbij
  dsimp only
  let q := fiberExponential F p w
  let E := selectedCoordinates S p
  let e := (selectedChart S p).val
  have he : e ∈ S.smoothStructure.val := (selectedChart S p).property.1
  have hp : p ∈ e.source := (selectedChart S p).property.2
  let B := tangentStructure S
  let A := B.productCoordinates.linearEquiv
  let c := B.chart e he
  have hc := SmoothManifolds.TangentBundle.chart_mem S B e he
  obtain ⟨h, hh, hdom, hEq, _, hsmooth, _, hbase⟩ :=
    localInverse S g C F hC hF ⟨p, w⟩ hw hbij
  let j : M → M × M := fun y => (p, y)
  have hj : Continuous j := continuous_const.prodMk continuous_id
  let V := j ⁻¹' h.target
  have hV : IsOpen V := h.open_target.preimage hj
  have hendpoint : h ⟨p, w⟩ = (p, q) := hEq hh
  have hqV : q ∈ V := by
    change (p, q) ∈ h.target
    rw [← hendpoint]
    exact h.map_source hh
  let decode : Euclidean (n + n) → Euclidean n := fun x => (A.symm x).2
  have hdecode : ContDiff ℝ (⊤ : ℕ∞) decode := contDiff_snd.comp A.symm.contDiff
  let b : M → TangentSpace S p := fun y => E.symm (decode (c (h.symm (j y))).val)
  have hphase (y : M) (hy : y ∈ V) : h.symm (j y) = (⟨p, b y⟩ : Phase S) := by
    have hb := (hbase (j y) hy).1
    dsimp only [b]
    generalize h.symm (j y) = v at hb ⊢
    rcases v with ⟨x, v⟩
    change x = p at hb
    subst x
    change (⟨p, v⟩ : Phase S) = ⟨p, E.symm (decode (c ⟨p, v⟩).val)⟩
    have hv : (c ⟨p, v⟩).val = A ((e p).val, E v) := B.chart_apply e he _ hp
    rw [hv]
    simp only [decode, A.symm_apply_apply, E.symm_apply_apply]
  have hbq : b q = w := by
    have hhq : h.symm (j q) = (⟨p, w⟩ : Phase S) :=
      calc
        h.symm (j q) = h.symm (h ⟨p, w⟩) := congrArg h.symm hendpoint.symm
        _ = _ := h.left_inv hh
    exact eq_of_heq (Sigma.mk.inj ((hphase q hqV).symm.trans hhq)).2
  have hleft : ∀ᶠ x in 𝓝 (E w), b (fiberExponential F p (E.symm x)) = E.symm x := by
    have hi : ContinuousAt (fun x : Euclidean n => (⟨p, E.symm x⟩ : Phase S)) (E w) :=
      ExponentialNormalCoordinates.fiberInclusion_continuousAt p e he hp (E w)
    have hh' : (⟨p, E.symm (E w)⟩ : Phase S) ∈ h.source := by simpa only [E.symm_apply_apply]
    filter_upwards [hi.preimage_mem_nhds (h.open_source.mem_nhds hh')] with x hx
    have hex : h (⟨p, E.symm x⟩ : Phase S) = j (fiberExponential F p (E.symm x)) := hEq hx
    have hy : fiberExponential F p (E.symm x) ∈ V := by
      change j (fiberExponential F p (E.symm x)) ∈ h.target
      rw [← hex]
      exact h.map_source hx
    have hxy := (hphase _ hy).symm.trans ((congrArg h.symm hex).symm.trans (h.left_inv hx))
    exact eq_of_heq (Sigma.mk.inj hxy).2
  have hbranch (y : M) (hy : y ∈ V) :
      ManifoldContDiffToEuclideanAt (⊤ : ℕ∞) S.smoothStructure.val (fun z => E (b z)) y := by
    have hcz : h.symm (j y) ∈ c.source := by
      rw [hphase y hy]
      simpa only [c, B.chart_source, mem_preimage, projection] using hp
    have hs := hsmooth (j y) hy
    have hcont : ContinuousAt (fun z => (c (h.symm (j z))).val) y :=
      (continuous_subtype_val.continuousAt.comp (c.continuousAt hcz)).comp
        (f := fun z => h.symm (j z)) (hs.1.comp (hj.continuousAt (x := y)))
    refine ⟨?_, ?_⟩
    · simpa only [b, E.apply_symm_apply, Function.comp_def] using hdecode.continuous.continuousAt.comp hcont
    · intro d hd hy_d
      let cd := productChart B.productCoordinates e d
      have hcd : cd ∈ endpointAtlas S := ⟨e, he, d, hd, rfl⟩
      have hys : j y ∈ cd.source := by
        rw [show cd.source = e.source ×ˢ d.source from SmoothManifolds.productChart_source _ _ _]
        exact ⟨hp, hy_d⟩
      obtain ⟨W, hW, hyW, K, hK, hK_eq⟩ := hs.2 cd hcd c hc hys hcz
      let i : Euclidean n → Euclidean (n + n) := fun x => A ((e p).val, x)
      have hi : ContDiff ℝ (⊤ : ℕ∞) i :=
        A.contDiff.comp (contDiff_const.prodMk contDiff_id)
      have hi_eq (z : M) : i (d z).val = (cd (j z)).val := rfl
      refine ⟨i ⁻¹' W, hW.preimage hi.continuous, ?_, decode ∘ K ∘ i, ?_, ?_⟩
      · change i (d y).val ∈ W
        rw [hi_eq]
        exact hyW
      · exact hdecode.comp_contDiffOn (hK.comp hi.contDiffOn (fun _ hx => hx))
      · filter_upwards [hK_eq.comp_tendsto (hj.continuousAt (x := y)).tendsto] with z hz
        change decode (K (i (d z).val)) = E (b z)
        change K (cd (j z)).val = (c (h.symm (j z))).val at hz
        rw [hi_eq, hz]
        exact (E.apply_symm_apply _).symm
  let L : M → ℝ := fun y => tangentNorm g p (b y)
  let N : Euclidean n → ℝ := fun x => tangentNorm g p (E.symm x)
  let P : Set (Euclidean n) := {x | 0 < N x}
  have hNcont : Continuous N := (CutCriterion.fiber_norm_compact_coordinates g p E).1
  have hP : IsOpen P := isOpen_lt continuous_const hNcont
  have hN : ContDiffOn ℝ (⊤ : ℕ∞) N P :=
    fun x hx => (CutPolarDomain.norm_contDiffAt g p E x hx).contDiffWithinAt
  have hpos : 0 < tangentNorm g p w :=
    lt_of_le_of_ne (SmoothMetrics.tangentNorm_nonneg g p w)
      (Ne.symm ((SmoothMetrics.tangentNorm_eq_zero_iff g p w).not.mpr hw₀))
  let U := V ∩ (fun y => E (b y)) ⁻¹' P
  have hU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨hy, hyP⟩
    exact inter_mem (hV.mem_nhds hy) ((hbranch y hy).1.preimage_mem_nhds (hP.mem_nhds hyP))
  have hqU : q ∈ U := ⟨hqV, by simpa only [mem_preimage, P, mem_ofPred_eq, N, E.symm_apply_apply, hbq] using hpos⟩
  have hL (y : M) (hy : y ∈ U) : ScalarContDiffAt (⊤ : ℕ∞) S.smoothStructure.val L y := by
    let d := selectedChart S y
    obtain ⟨W, hW, hyW, K, hK, hKeq⟩ := (hbranch y hy.1).2 d.val d.property.1 d.property.2
    have hyKP : K (d.val y).val ∈ P := by
      have hyK : K (d.val y).val = E (b y) := hKeq.self_of_nhds
      rw [hyK]
      exact hy.2
    have hW' : IsOpen (W ∩ K ⁻¹' P) := hK.continuousOn.isOpen_inter_preimage hW hP
    apply SmoothManifolds.scalarContDiffAt_of_chart S.smoothStructure.property.1 d.property.1 d.property.2
    refine ⟨_, hW', ⟨hyW, hyKP⟩, N ∘ K, hN.comp (hK.mono inter_subset_left) (fun _ hx => hx.2), ?_⟩
    filter_upwards [hKeq] with z hz
    change N (K (d.val z).val) = L z
    rw [hz]
    exact congrArg (tangentNorm g p) (E.symm_apply_apply (b z))
  refine ⟨U, b, hU, hqU, hbq, ?_, hleft, hL, congrArg (tangentNorm g p) hbq, ?_, ?_⟩
  · intro y hy
    have hphase_y := hphase y hy.1
    have hsource : (⟨p, b y⟩ : Phase S) ∈ h.source :=
      hphase_y ▸ h.map_target hy.1
    have hexy : h (⟨p, b y⟩ : Phase S) = j y := hphase_y ▸ h.right_inv hy.1
    exact ⟨hdom hsource, congrArg Prod.snd ((hEq hsource).symm.trans hexy), hbranch y hy.1⟩
  · have hsq := CutPolarDomain.canonical_gauss g C hC F hF p w w hw
    rw [← SmoothMetrics.tangentNorm_sq, ← SmoothMetrics.tangentNorm_sq] at hsq
    have hnorm : tangentNorm g q (fiberDifferential S F p w w) = tangentNorm g p w := by
      nlinarith [SmoothMetrics.tangentNorm_nonneg g q (fiberDifferential S F p w w)]
    rw [SmoothMetrics.tangentNorm_smul, abs_of_pos (inv_pos.mpr hpos), hnorm,
      inv_mul_cancel₀ hpos.ne']
  · intro Z
    obtain ⟨z, rfl⟩ := hbij.surjective Z
    let r : ℝ → M := fun s => fiberExponential F p (w + s • z)
    have h0 : q = r 0 := by simp only [q, r, zero_smul, add_zero]
    have hvel := ExponentialJacobi.fiber_ray_velocity C F hF p w z hw
    have hsm : VectorSmoothAt S.smoothStructure.val L (r 0) :=
      (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp (h0 ▸ hL q hqU)
    have hd := hasDerivWithinAt_univ.mp (CurveCovariantDerivative.scalar_chain hvel L hsm)
    rw [CutPolarDomain.scalarDerivative_cast] at hd
    have hx : HasDerivAt (fun s : ℝ => E w + s • E z) (E z) 0 := by
      simpa only [one_smul, id_eq] using! ((hasDerivAt_id (0 : ℝ)).smul_const (E z)).const_add (E w)
    have hEpos : 0 < tangentNorm g p (E.symm (E w)) := by simpa only [E.symm_apply_apply]
    have hnorm := ((CutPolarDomain.norm_contDiffAt g p E (E w) hEpos).differentiableAt
      (by simp)).hasFDerivAt
    have hdN := hnorm.comp_hasDerivAt_of_eq (0 : ℝ) hx (by simp)
    rw [CutPolarDomain.norm_fderiv g p E (E w) (E z) hEpos] at hdN
    simp only [E.symm_apply_apply] at hdN
    have hNray : HasDerivAt (fun s : ℝ => tangentNorm g p (w + s • z))
        ((tangentNorm g p w)⁻¹ * pairing g p w z) 0 := by
      simpa only [Function.comp_def, map_add, map_smul, E.symm_apply_apply] using hdN
    have hray : Tendsto (fun s : ℝ => E (w + s • z)) (𝓝 0) (𝓝 (E w)) := by
      simpa only [map_add, map_smul, zero_smul, add_zero] using
        hx.continuousAt.tendsto
    have heq : (fun s => L (r s)) =ᶠ[𝓝 (0 : ℝ)]
        (fun s => tangentNorm g p (w + s • z)) := by
      simpa only [Filter.EventuallyEq, r, L, E.symm_apply_apply] using
        ((hray.eventually hleft).mono (fun _ hs => congrArg (tangentNorm g p) hs))
    change scalarDerivative S L q (fiberDifferential S F p w z) =
      pairing g q ((tangentNorm g p w)⁻¹ • fiberDifferential S F p w w) (fiberDifferential S F p w z)
    rw [hd.unique (hNray.congr_of_eventuallyEq heq)]
    simp only [pairing, map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact congrArg ((tangentNorm g p w)⁻¹ * ·)
      (CutPolarDomain.canonical_gauss g C hC F hF p w z hw).symm

end Geo0701.BranchLength

universe v8_closure_db77f64760205cc1_u0
theorem _root_.«Geo0701».«BranchLength».«branch_length» : _root_.«Specs».«Geo0701».«BranchLength».«branchLengthType».{v8_closure_db77f64760205cc1_u0} :=
  @_root_.«Geo0701».«BranchLength».«branch_length_conditional».{v8_closure_db77f64760205cc1_u0} (@_root_.«Geo0701».«EndpointInverse».«local_inverse».{v8_closure_db77f64760205cc1_u0})
