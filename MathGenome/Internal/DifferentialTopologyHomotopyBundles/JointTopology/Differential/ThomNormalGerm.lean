import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.ThomNormalGerm
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DTransversality
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.ThomClass

noncomputable section
namespace JointTopology.ThomNormalGerm
open SmoothManifolds TangentBundleData BundleOperationsData
  AbstractTubularData P202Specs.ThomClass P202.ThomClass
  Filter Topology FiniteRegularityData BundleData
attribute [local instance] normalTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000

private theorem along_chart {r n l : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (c : ModelChart n .euclidean X) (d : ModelChart l .euclidean Y)
    (f : X → Y) (x : X) (hf : ChartContDiffAt ⊤ c d f x)
    (m : Euclidean r → X) (hm : Tendsto m (𝓝 0) (𝓝 x)) (h0 : m 0 = x)
    (D : Euclidean r →L[ℝ] Euclidean n)
    (hs : ContDiffAt ℝ 1 (fun z => (c (m z)).val) 0)
    (hd : HasFDerivAt (fun z => (c (m z)).val) D 0) :
    ContDiffAt ℝ 1 (fun z => (d (f (m z))).val) 0 ∧
    HasFDerivAt (fun z => (d (f (m z))).val) ((FiniteRegularityData.chartDerivative c d f x).comp D) 0 := by
  constructor
  · obtain ⟨U,hU,hx,F,hF,he⟩ := hf
    have h : ContDiffAt ℝ 1 F (c (m 0)).val := by
      rw [h0]
      exact (hF.contDiffAt (hU.mem_nhds hx)).of_le (by simp)
    exact (h.comp 0 hs).congr_of_eventuallyEq (he.comp_tendsto hm).symm
  · obtain ⟨F,hF,he⟩ := FiniteRegularity.chartDerivative_exists ⊤ (by simp) c d f x hf
    have h : HasFDerivAt F (FiniteRegularityData.chartDerivative c d f x) (c (m 0)).val := by rwa [h0]
    exact (h.comp 0 hd).congr_of_eventuallyEq (he.comp_tendsto hm).symm

private theorem centered {r : ℕ} {X : Type} [TopologicalSpace X]
    (c : ModelChart r .euclidean X) (x : X) (hx : x ∈ c.source) :
    let m := fun z : Euclidean r => c.symm ⟨z + (c x).val, Set.mem_univ _⟩
    Tendsto m (𝓝 0) (𝓝 x) ∧ m 0 = x ∧
    ContDiffAt ℝ 1 (fun z => (c (m z)).val) 0 ∧
    HasFDerivAt (fun z => (c (m z)).val) (ContinuousLinearMap.id ℝ _) 0 := by
  intro m
  let t : Euclidean r → ModelSpace r .euclidean := fun z => ⟨z + (c x).val, Set.mem_univ _⟩
  have ht : Tendsto t (𝓝 0) (𝓝 (c x)) := by
    apply tendsto_subtype_rng.mpr
    simpa using (continuousAt_id.add_const (c x).val : ContinuousAt
      (fun z : Euclidean r => z + (c x).val) 0).tendsto
  have h : (fun z => (c (m z)).val) =ᶠ[𝓝 0] (fun z => z + (c x).val) := by
    filter_upwards [ht.eventually (c.open_target.eventually_mem (c.map_source hx))] with z hz
    exact congrArg Subtype.val (c.right_inv hz)
  have hm := (c.continuousAt_symm (c.map_source hx)).tendsto.comp ht
  rw [c.left_inv hx] at hm
  refine ⟨hm, ?_, (contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq h,
    ((hasFDerivAt_id _).add_const (c x).val).congr_of_eventuallyEq h⟩
  change c.symm (t 0) = x
  rw [show t 0 = c x from Subtype.ext (zero_add _), c.left_inv hx]

private theorem quotient_bijective {U V W : Type}
    [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (L : U →ₗ[ℝ] V) (J : W →ₗ[ℝ] V) (hJ : Function.Injective J)
    (hd : Module.finrank ℝ U = Module.finrank ℝ V - Module.finrank ℝ W)
    (ht : LinearMap.range L ⊔ LinearMap.range J = ⊤) :
    Function.Bijective ((LinearMap.range J).mkQ.comp L) := by
  have hs : Function.Surjective ((LinearMap.range J).mkQ.comp L) := by
    rw [← LinearMap.range_eq_top, LinearMap.range_comp, Submodule.map_mkQ_eq_top, sup_comm]
    exact ht
  have he : Module.finrank ℝ U = Module.finrank ℝ (V ⧸ LinearMap.range J) := by
    rw [Submodule.finrank_quotient, LinearMap.finrank_range_of_inj hJ, hd]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr hs,hs⟩

theorem normal_germ : normalGermType := by
  intro n k X Y _ _ T s B _ he N K hK G hG heG A f hf x c hc hx E p C m
  obtain ⟨hm,hm0,hms,hmd⟩ := centered c x.val hx
  have hfm : Tendsto (f ∘ m) (𝓝 0) (𝓝 p.val) := f.continuous.continuousAt.tendsto.comp hm
  have hfm0 : (f ∘ m) 0 = p.val := congrArg f hm0
  have hs := hf.2.2.1
  obtain ⟨D,hD,_⟩ := differential_exists A T f hs x.val
  let q := Submodule.mkQ (R := ℝ) (M := TangentData.TangentSpace T (f x.val))
    (LinearMap.range (N.differential p))
  obtain ⟨_,dx⟩ := tangent_dimension A x.val
  obtain ⟨_,dy⟩ := tangent_dimension T (f x.val)
  obtain ⟨_,dp⟩ := tangent_dimension B p
  have ht := (DTransversality.p104 A T B f hs he).mp hf.2.2.2.1 x.val x.property
    D (N.differential p) hD (N.isDifferential p)
  have hbij := quotient_bijective (U := TangentData.TangentSpace A x.val)
    (V := TangentData.TangentSpace T p.val) (W := TangentData.TangentSpace B p)
    D (N.differential p) (N.injective p)
    (dx.trans (congrArg₂ (fun i j : ℕ => i - j) dy dp).symm) ht
  let Q : TangentData.TangentSpace A x.val ≃ₗ[ℝ] NormalFiber N p :=
    LinearEquiv.ofBijective (q.comp D) hbij
  refine ⟨?_, hfm0, D, hD, Q, rfl, ?_⟩
  · unfold ContinuousAt
    rwa [hfm0]
  obtain ⟨F,_,hF,_,heF,_⟩ := tubular_smoothRepresentatives N K p
  obtain ⟨a,ha,u,hu,hpu,d,hd,hpd,J,hJ,hn⟩ :=
    normalCompatible_full_derivative he N K hK F hF heF p
  let V := normalBundle N
  let e := bundleChart V.coordinates (V.trivialization a) u
  have hem : e ∈ V.totalManifold.smoothStructure.val := V.chart_mem a u hu
  have hpK : p.val ∈ K.target := K.inclusion_mem ⟨p,rfl⟩
  have hzero : G p.val = normalZero N p := by
    rw [heG _ hpK]
    have h : (⟨p.val,hpK⟩ : K.target) = K.homeomorph ⟨normalZero N p,K.zero_mem p⟩ :=
      Subtype.ext (K.zero_eq p).symm
    rw [h,K.homeomorph.symm_apply_apply]
  have hpe : G p.val ∈ e.source := by
    rw [hzero]
    exact (mem_bundleChart_source _ _ _ _).mpr
      ⟨(V.trivialization_baseSet a).symm ▸ ha, hpu⟩
  have hg := (hG _ hpK).2 d hd e hem hpd hpe
  let I := FiniteRegularityData.chartDerivative d e G p.val
  have hFG : ∀ᶠ y in 𝓝 p.val, F (G y) = y := by
    filter_upwards [K.isOpen_target.mem_nhds hpK] with y hy
    rw [heG y hy, heF _ (K.homeomorph.symm ⟨y,hy⟩).property]
    exact congrArg Subtype.val (K.homeomorph.apply_symm_apply ⟨y,hy⟩)
  have hinv := coordinate_inverse_derivative e d F G _ _ hpd hzero (hG _ hpK).1 hFG J I hJ
    (FiniteRegularity.chartDerivative_exists ⊤ (by simp) d e G _ hg)
  let R := FiniteRegularityData.chartDerivative c d f x.val
  obtain ⟨hfs,hfd⟩ := along_chart c d f x.val ((hs _).2 c hc d hd hx hpd)
    m hm hm0 _ hms hmd
  obtain ⟨hgs,hgd⟩ := along_chart d e G p.val hg (f ∘ m) hfm hfm0 _ hfs hfd
  let W := V.coordinates.linearEquiv
  let P := (ContinuousLinearMap.snd ℝ (Euclidean k) (Euclidean (n-k))).comp
    W.symm.toContinuousLinearMap
  let H := fun z => (V.trivialization a (G (f (m z)))).2
  have hH : H =ᶠ[𝓝 0] fun z => P (e (G (f (m z)))).val := by
    have ht := (hG _ hpK).1.tendsto.comp hfm
    filter_upwards [ht.eventually (e.open_source.eventually_mem hpe)] with z hz
    have hbase := ((mem_bundleChart_source _ _ _ _).mp hz).1
    change _ = (W.symm ((bundleChart V.coordinates (V.trivialization a) u)
      (G (f (m z)))).val).2
    rw [bundleChart_val V.coordinates (V.trivialization a) u (G (f (m z))) hbase, ContinuousLinearEquiv.symm_apply_apply]
  have hH0 : H 0 = 0 := by
    rw [hH.eq_of_nhds]
    change (W.symm (e (G ((f ∘ m) 0))).val).2 = 0
    rw [hfm0,hzero]
    exact congrArg Prod.snd (normalProductChart_zero N a p ha u)
  have hHs : ContDiffAt ℝ 1 H 0 :=
    (P.contDiff.contDiffAt.comp 0 hgs).congr_of_eventuallyEq hH
  have hHd : HasFDerivAt H (P.comp (I.comp (R.comp (ContinuousLinearMap.id ℝ _)))) 0 :=
    (P.hasFDerivAt.comp 0 hgd).congr_of_eventuallyEq hH
  refine ⟨a,ha,?_⟩
  intro b hb La Lb
  let U := (La.symm.trans Lb).toContinuousLinearEquiv
  refine ⟨?_, U.contDiff.contDiffAt.comp 0 hHs, ?_⟩
  · change U (H 0) = 0
    rw [hH0,map_zero]
  have hder := U.hasFDerivAt.comp 0 hHd
  convert hder using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro v
  change Lb (Q (C.symm v)) = Lb (La.symm (W.symm (I (R v))).2)
  apply congrArg Lb
  have hh := hn (W.symm (I (R v))).1 (W.symm (I (R v))).2
  have hji : J (I (R v)) = R v := congrArg (fun L => L (R v)) hinv
  rw [Prod.eta, ContinuousLinearEquiv.apply_symm_apply, hji] at hh
  let Z := N.ambientTangent.fiberCoordinates
  have hj : Z.equiv d hd p.val hpd (D (C.symm v)) = R v := by
    have h := FiniteRegularity.smooth_jacobian_coordinateDerivative A T f hs x.val D hD
      c d hc hd hx hpd C _ (E.isCoordinates c hc x.val hx)
      (Z.isCoordinates d hd p.val hpd) (C.symm v)
    rw [LinearEquiv.apply_symm_apply] at h
    exact h
  change q (D (C.symm v)) = _
  change q ((Z.equiv d hd p.val hpd).symm (R v)) = _ at hh
  rw [← hj, LinearEquiv.symm_apply_apply, hj] at hh
  exact hh

end JointTopology.ThomNormalGerm
