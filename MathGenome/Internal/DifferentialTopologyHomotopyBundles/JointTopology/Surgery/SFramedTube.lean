import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SFramedTube
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SNormalSplit
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.AbstractTubular
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

namespace JointTopology
open SmoothManifolds hiding Euclidean ModelChart SmoothVectorBundle IsSmoothMap ManifoldSmoothOn
open ModelData AtlasData BundleData BundleOperationsData AbstractTubularData
  Set Filter Topology StableNormalDefs FrameData TubularLocalGeometry
noncomputable section
set_option maxHeartbeats 300000
namespace Framed
variable {m n k : ℕ} {a : ModelKind} {X : Type} [TopologicalSpace X]
  {S : Manifold m a X} {T : Manifold n .euclidean (Euclidean n)}
  {F : X × Euclidean k → Euclidean n}

private theorem localInj {z} (h : Regular S T F z) :
    ∃ U ∈ 𝓝 z, InjOn F U := by
  obtain ⟨_,c,_,hc,d,_,_,G,hGnear,hb,he⟩ := h
  have hG := hGnear.self_of_nhds
  let A := fun y : X × Euclidean k => ((c y.1).val,y.2)
  have ha : ContinuousAt A z :=
    (continuous_subtype_val.continuousAt.comp ((c.continuousAt hc).comp
      continuousAt_fst)).prodMk continuousAt_snd
  let L := (LinearEquiv.ofBijective (fderiv ℝ G (A z)).toLinearMap hb).toContinuousLinearEquiv
  have hl : HasFDerivAt G L.toContinuousLinearMap (A z) :=
    (hG.differentiableAt (by simp)).hasFDerivAt
  let e := hG.toOpenPartialHomeomorph G hl (by simp)
  have hu : A z ∈ e.source := hG.mem_toOpenPartialHomeomorph_source hl (by simp)
  refine ⟨_, inter_mem (inter_mem (ha.preimage_mem_nhds (e.open_source.mem_nhds hu))
    (continuousAt_fst.preimage_mem_nhds (c.open_source.mem_nhds hc))) he, ?_⟩
  rintro x ⟨⟨hx,hcx⟩,ex⟩ y ⟨⟨hy,hcy⟩,ey⟩ hxy
  have eq : A x = A y := e.injOn hx hy (show G (A x) = G (A y) from
    ex.trans ((congrArg (fun t => (d t).val) hxy).trans ey.symm))
  exact Prod.ext (c.injOn hcx hcy (Subtype.ext (congrArg Prod.fst eq))) (congrArg (@Prod.snd (Euclidean m) _) eq)

private theorem rescale {δ : ℝ} (hδ : 0 < δ) {z : X × Euclidean k}
    (h : Regular S T F (z.1,δ • z.2)) :
    Regular S T (fun y => F (y.1,δ • y.2)) z := by
  obtain ⟨hf,c,hc,hp,d,hd,hq,G,hg,hb,he⟩ := h
  let A := fun y : X × Euclidean k => (y.1,δ • y.2)
  have ha : ContinuousAt A z := by unfold A; fun_prop
  let L : Euclidean k ≃L[ℝ] Euclidean k :=
    (LinearEquiv.smulOfNeZero ℝ _ δ hδ.ne').toContinuousLinearEquiv
  let B := (ContinuousLinearEquiv.refl ℝ (Euclidean m)).prodCongr L
  refine ⟨hf.comp (f := A) (x := z) ha,c,hc,hp,d,hd,hq,G ∘ B,?_,?_,ha.eventually he⟩
  · have ht : ContinuousAt B ((c z.1).val,z.2) := B.continuous.continuousAt
    filter_upwards [ht.eventually hg] with w hw
    exact hw.comp w B.contDiff.contDiffAt
  rw [fderiv_comp _ (show DifferentiableAt ℝ G (B ((c z.1).val,z.2)) from
    hg.self_of_nhds.differentiableAt (by simp)) B.differentiableAt, B.fderiv]
  exact hb.comp B.bijective

variable [CompactSpace X]
private theorem disk {r : ℝ}
    (hr : ∀ z : X × Euclidean k, radius z.2 ≤ r → Regular S T F z)
    (hj : InjOn F {z | radius z.2 ≤ r}) : DiskEmbedding S T F r := by
  let e := PiLp.homeomorph 2 (fun _ : Fin k => ℝ)
  have h : IsCompact {v : Euclidean k | radius v ≤ r} := by
    convert (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) r).image e.continuous using 1
    ext v
    constructor
    · intro hv; exact ⟨e.symm v, by rwa [Metric.mem_closedBall,dist_zero_right], e.apply_symm_apply _⟩
    · rintro ⟨w,hw,rfl⟩; rwa [Metric.mem_closedBall,dist_zero_right] at hw
  have ha : IsCompact {z : X × Euclidean k | radius z.2 ≤ r} := by
    convert (isCompact_univ (X := X)).prod h using 1; ext; simp
  let := isCompact_iff_compactSpace.mp ha
  exact ⟨((continuousOn_iff_continuous_domRestrict.mp
    (show ContinuousOn F {z | radius z.2 ≤ r} from
      fun z hz => (hr z hz).1.continuousWithinAt)).isClosedEmbedding
        (fun x y he => Subtype.ext (hj x.property y.property he))).isEmbedding, hr⟩

private theorem uniform {P : X × Euclidean k → Prop}
    (h : ∀ p, ∀ᶠ z in 𝓝 (p,(0 : Euclidean k)), P z) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : X × Euclidean k, radius z.2 < R → P z := by
  have hs : (univ : Set X) ×ˢ {(0 : Euclidean k)} ⊆ interior {z | P z} := by
    rintro ⟨p,v⟩ ⟨_,hv⟩
    change v = 0 at hv
    subst v
    exact mem_interior_iff_mem_nhds.mpr (h p)
  obtain ⟨U,V,_,ho,hu,hv,hsub⟩ := generalized_tube_lemma isCompact_univ
    isCompact_singleton isOpen_interior hs
  let e := PiLp.homeomorph 2 (fun _ : Fin k => ℝ)
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (e.continuous.continuousAt.preimage_mem_nhds
    (ho.mem_nhds (show e 0 ∈ V from hv (mem_singleton _))))
  refine ⟨r,hr,fun z hz => interior_subset (hsub ⟨hu (mem_univ _),?_⟩)⟩
  exact hb (show e.symm z.2 ∈ Metric.ball 0 r by rwa [Metric.mem_ball,dist_zero_right])

variable {i : X → Euclidean n} {hi : IsSmoothEmbedding S T i}
  {N : StableNormalDefs.NormalBundle hi} {D : TrivialBundle S (n-m)} {φ : Framing N D}

private theorem assemble {F : X × Euclidean (n-m) → Euclidean n}
    (h0 : ∀ p, F (p,0) = i p) (hv : Vertical N φ F 1)
    (hr : ∀ p, ∀ᶠ z in 𝓝 (p,0), Regular S T F z)
    {P : X × Euclidean (n-m) → Prop} (hp : ∀ p, ∀ᶠ z in 𝓝 (p,0), P z) :
    ∃ R, Tube N φ F R ∧ ∀ z : X × Euclidean (n-m), radius z.2 < R → P z := by
  let j := fun p : X => (p,(0 : Euclidean (n-m)))
  have hj : InjOn F (range j) := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ he
    exact congrArg j (hi.2.1 ((h0 x).symm.trans (he.trans (h0 y))))
  obtain ⟨U,ho,hu,hf⟩ := hj.exists_isOpen_superset (isCompact_range (by unfold j; fun_prop))
    (by rintro _ ⟨x,rfl⟩; exact (hr x).self_of_nhds.1)
    (by rintro _ ⟨x,rfl⟩; exact localInj (hr x).self_of_nhds)
  obtain ⟨R,hR,h⟩ := uniform (P := fun z => z ∈ U ∧ Regular S T F z ∧ P z)
    (fun p => (ho.eventually_mem (hu (mem_range_self p))).and ((hr p).and (hp p)))
  refine ⟨R,⟨hR,h0,hv,?_,?_⟩,fun z hz => (h z hz).2.2⟩
  · intro he p v
    have eq : v = 0 := funext fun l => False.elim (by have := l.isLt; omega)
    exact ⟨eq,by rw [eq,h0]⟩
  intro δ hd hl
  let L : Euclidean (n-m) ≃L[ℝ] Euclidean (n-m) :=
    (LinearEquiv.smulOfNeZero ℝ _ δ hd.ne').toContinuousLinearEquiv
  let A := fun z : X × Euclidean (n-m) => (z.1,δ • z.2)
  have scaled (b : ℝ) (hb : δ*b < R) : DiskEmbedding S T (F ∘ A) b := by
    have sub (z : X × Euclidean (n-m)) (hz : radius z.2 ≤ b) : radius (A z).2 < R := by
      change ‖δ • WithLp.toLp 2 z.2‖ < R
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hd]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hz hd.le) hb
    refine disk (fun z hz => rescale hd (h _ (sub z hz)).2.1) ?_
    intro x hx y hy he
    have eq := hf (h _ (sub x hx)).1 (h _ (sub y hy)).1 he
    have fstEq := congrArg Prod.fst eq
    have sndEq := congrArg Prod.snd eq
    exact Prod.ext fstEq (L.injective sndEq)
  obtain ⟨b,hb,hb'⟩ := exists_between (show 1 < R/δ by rwa [lt_div_iff₀ hd,one_mul])
  refine ⟨disk (fun z hz => (h z (hz.trans_lt hl)).2.1)
    (hf.mono (fun z hz => (h z (lt_of_le_of_lt hz hl)).1)),hd,
    fun p => by simp only [smul_zero,h0],?_,scaled 1 (by rwa [mul_one]),
    b,hb,scaled b (by rw [mul_comm]; exact (lt_div_iff₀ hd).mp hb')⟩
  intro p
  obtain ⟨d,hd',hp',K,hK,hq⟩ := hv p
  refine ⟨d,hd',hp',K.comp L.toContinuousLinearMap,?_,fun v => ?_⟩
  · exact HasFDerivAt.comp 0 (f := L) (g := fun v => (d (F (p,v))).val)
      (by rwa [map_zero]) L.hasFDerivAt
  · exact (hq (L v)).trans (by rw [one_smul,show L v = δ • v from rfl,map_smul])

private theorem blocks {Y Z : Type} [AddCommGroup Y] [Module ℝ Y]
    [AddCommGroup Z] [Module ℝ Z] (f : Y →ₗ[ℝ] Z) (hf : Function.Injective f)
    (C : Y ≃ₗ[ℝ] Euclidean m) (E : Z ≃ₗ[ℝ] Euclidean n)
    (φ : Euclidean k ≃ₗ[ℝ] Z ⧸ f.range)
    (J : Euclidean m →L[ℝ] Euclidean n) (K : Euclidean k →L[ℝ] Euclidean n)
    (hj : ∀ w, E.symm (J w) = f (C.symm w))
    (hv : ∀ v, f.range.mkQ (E.symm (K v)) = φ v) :
    Function.Bijective (J.coprod K) := by
  let Q := f.range.mkQ
  have proj (x : Euclidean m × Euclidean k) :
      Q (E.symm ((J.coprod K) x)) = φ x.2 := by
    rw [ContinuousLinearMap.coprod_apply,map_add,hj,map_add,
      show Q (f (C.symm x.1)) = 0 from
        (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self _ _), zero_add]
    exact hv _
  constructor
  · intro x y he
    have e := (φ).injective ((proj x).symm.trans
      ((congrArg (fun v => Q (E.symm v)) he).trans (proj y)))
    rw [ContinuousLinearMap.coprod_apply,ContinuousLinearMap.coprod_apply,e] at he
    exact Prod.ext (C.symm.injective (hf ((hj x.1).symm.trans
      ((congrArg E.symm (add_right_cancel he)).trans (hj y.1))))) e
  · intro y
    let v := (φ).symm (Q (E.symm y))
    have h : E.symm y - E.symm (K v) ∈ (f).range := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      change Q (_ - _) = 0
      rw [map_sub, show Q (E.symm (K v)) = φ v from hv _,show φ v = _ from
        (φ).apply_symm_apply (Q (E.symm y)),sub_self]
    obtain ⟨w,hw⟩ := h
    refine ⟨(C w,v), E.symm.injective ?_⟩
    change E.symm (J (C w) + K v) = _
    rw [map_add,hj,LinearEquiv.symm_apply_apply,hw,sub_add_cancel]

omit [CompactSpace X] in
private theorem invertible (N : StableNormalDefs.NormalBundle hi) (φ : Framing N D)
    (p : X) (c : ModelChart m a X) (hc : c ∈ S.smoothStructure.val) (hp : p ∈ c.source)
    (d : ModelChart n .euclidean (Euclidean n)) (hd : d ∈ T.smoothStructure.val)
    (hq : i p ∈ d.source) (K : Euclidean (n-m) →L[ℝ] Euclidean n)
    (hv : ∀ v, (N.differential p).range.mkQ
      ((N.ambientTangent.fiberCoordinates.equiv d hd (i p) hq).symm (K v)) = φ.val p v) :
    Function.Bijective ((FiniteRegularityData.chartDerivative c d i p).coprod K) := by
  let C := N.sourceTangent.fiberCoordinates.equiv c hc p hp
  let E := N.ambientTangent.fiberCoordinates.equiv d hd (i p) hq
  let J := FiniteRegularityData.chartDerivative c d i p
  have hj (w) : E.symm (J w) = N.differential p (C.symm w) := by
    apply E.injective
    rw [LinearEquiv.apply_symm_apply]
    have h := FiniteRegularity.smooth_jacobian_coordinateDerivative S T i hi.1 p
      (N.differential p) (N.isDifferential p) c d hc hd hp hq C E
      (N.sourceTangent.fiberCoordinates.isCoordinates c hc p hp)
      (N.ambientTangent.fiberCoordinates.isCoordinates d hd (i p) hq) (C.symm w)
    simpa only [LinearEquiv.apply_symm_apply] using h.symm
  exact @blocks m n (n-m) (TangentData.TangentSpace S p) (TangentData.TangentSpace T (i p)) (inferInstance) (inferInstance) (inferInstance) (inferInstance) (N.differential p) (N.injective p) C E (φ.val p) J K hj hv

omit [CompactSpace X] in
private theorem nearZero {F : X × Euclidean (n-m) → Euclidean n}
    (h0 : ∀ p, F (p,0) = i p) (hv : Vertical N φ F 1)
    (p : X) (hcont : ∀ᶠ z in 𝓝 (p,0), ContinuousAt F z)
    (extn : ∀ d ∈ T.smoothStructure.val, i p ∈ d.source →
      ∃ c ∈ S.smoothStructure.val, p ∈ c.source ∧
      ∃ G : Euclidean m × Euclidean (n-m) → Euclidean n,
        (∀ᶠ w in 𝓝 ((c p).val,(0 : Euclidean (n-m))), ContDiffAt ℝ (⊤ : ℕ∞) G w) ∧
        ∀ᶠ y in 𝓝 (p,(0 : Euclidean (n-m))), G ((c y.1).val,y.2) = (d (F y)).val) :
    ∀ᶠ z in 𝓝 (p,0), Regular S T F z := by
  obtain ⟨d,hd,hq,K,hK,he⟩ := hv p
  obtain ⟨c,hc,hp,G,hg,heq⟩ := extn d hd hq
  let x := ((c p).val,(0 : Euclidean (n-m)))
  let L := fderiv ℝ G x
  have hl : HasFDerivAt G L x := (hg.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  let B := ContinuousLinearMap.inl ℝ (Euclidean m) (Euclidean (n-m))
  let V := ContinuousLinearMap.inr ℝ (Euclidean m) (Euclidean (n-m))
  have hh : FiniteRegularityData.chartDerivative c d i p = L.comp B := by
    refine FiniteRegularity.coordinateDerivative_eq c (fun y => (d (i y)).val) p hp _
      ⟨G ∘ B,hl.comp (f := B) (c p).val B.hasFDerivAt,?_⟩
    have ht : ContinuousAt (fun y : X => (y,(0 : Euclidean (n-m)))) p := by fun_prop
    filter_upwards [ht.eventually heq] with y hy
    exact hy.trans (by rw [h0])
  have hk : K = L.comp V := by
    let A := fun v : Euclidean (n-m) => ((c p).val,v)
    have ha : HasFDerivAt A V 0 :=
      (hasFDerivAt_const (𝕜 := ℝ) (c p).val (0 : Euclidean (n-m))).prodMk (hasFDerivAt_id _)
    apply hK.unique
    apply (hl.comp (f := A) 0 ha).congr_of_eventuallyEq
    filter_upwards [(show ContinuousAt (fun v : Euclidean (n-m) => (p,v)) 0 by fun_prop).eventually heq] with v hv
    exact hv.symm
  have hb := invertible N φ p c hc hp d hd hq K (by simpa using he)
  rw [hh,hk,show (L.comp B).coprod (L.comp V) = L by
    apply ContinuousLinearMap.ext
    intro w
    change L (w.1,0) + L (0,w.2) = L w
    rw [← map_add]; simp] at hb
  have hL : L.IsInvertible :=
    ⟨(LinearEquiv.ofBijective L.toLinearMap hb).toContinuousLinearEquiv,rfl⟩
  let A := fun y : X × Euclidean (n-m) => ((c y.1).val,y.2)
  have ha : ContinuousAt A (p,0) :=
    (continuous_subtype_val.continuousAt.comp ((c.continuousAt hp).comp
      (f := Prod.fst) (x := (p,(0 : Euclidean (n-m)))) continuousAt_fst)).prodMk continuousAt_snd
  have h1 : F (p,0) ∈ d.source := by rwa [h0]
  filter_upwards [hcont, ha.eventually (eventually_eventually_nhds.mpr hg), eventually_eventually_nhds.mpr heq,
    ha.eventually ((hg.self_of_nhds.continuousAt_fderiv (by simp)).eventually
      hL.eventually_nhds), hcont.self_of_nhds.eventually (d.open_source.eventually_mem h1),
    (c.open_source.preimage continuous_fst).eventually_mem (show (p,(0 : Euclidean (n-m))) ∈
      Prod.fst ⁻¹' c.source from hp)] with y hy hgy hey hby hdy hcy
  exact ⟨hy,c,hc,hcy,d,hd,hdy,G,hgy,hby.bijective,hey⟩

open MapData ConstantRankData TangentBundleData
private abbrev Tot (X : Type) (k : ℕ) :=
  Bundle.TotalSpace (Euclidean k) (fun _ : X => Euclidean k)
private def pair (z : X × Euclidean k) : Tot X k := ⟨z.1,z.2⟩

omit [CompactSpace X] in
private theorem pairContinuous (D : TrivialBundle S k) :
    letI := D.val.topology
    Continuous (pair : X × Euclidean k → Tot X k) := by
  let := D.val.topology
  let B := D.val.bundle
  let e := B.trivialization ()
  have hb : e.baseSet = univ := (B.trivialization_baseSet ()).trans D.property.1
  have ht : ∀ z, e (pair z) = z := by
    intro z
    exact Prod.ext (e.coe_fst (e.mem_source.mpr (hb.symm ▸ mem_univ _))) (D.property.2 _ _)
  apply continuous_iff_continuousAt.mpr
  intro z
  have hm : pair z ∈ e.source := e.mem_source.mpr (hb.symm ▸ mem_univ _)
  have he := e.toOpenPartialHomeomorph.continuousAt_symm (e.map_source hm)
  change ContinuousAt e.toOpenPartialHomeomorph.symm (e (pair z)) at he
  rw [ht] at he
  apply he.congr_of_eventuallyEq
  filter_upwards with y
  symm
  exact (congrArg e.toOpenPartialHomeomorph.symm (ht y).symm).trans
    (e.left_inv (e.mem_source.mpr (hb.symm ▸ mem_univ _)))

private theorem fromBundle (N : StableNormalDefs.NormalBundle hi)
    (D : TrivialBundle S (n-m)) (φ : Framing N D)
    (F : Tot X (n-m) → Euclidean n) (U : Set (Tot X (n-m))) :
    letI := D.val.topology
    IsOpen U → (∀ p, pair (p,0) ∈ U) →
    ManifoldSmoothOn D.val.bundle.totalManifold.smoothStructure.val T.smoothStructure.val F U →
    (∀ p, F (pair (p,0)) = i p) → Vertical N φ (F ∘ pair) 1 →
    ∃ R, Tube N φ (F ∘ pair) R ∧
      ∀ z : X × Euclidean (n-m), radius z.2 < R → pair z ∈ U := by
  let := D.val.topology
  intro ho hu hs h0 hv
  have hmem (p : X) : ∀ᶠ z in 𝓝 (p,0), pair z ∈ U :=
    (pairContinuous D).continuousAt.eventually (ho.eventually_mem (hu p))
  refine assemble h0 hv (fun p => nearZero h0 hv p ?_ ?_) hmem
  · filter_upwards [hmem p] with z hz
    exact (hs _ hz).1.comp (pairContinuous D).continuousAt
  intro d hd hq
  obtain ⟨c,hc,hp⟩ := S.smoothStructure.property.1.1 p
  let B := D.val.bundle
  let b := bundleChart B.coordinates (B.trivialization ()) c
  have hb (x : X) : x ∈ (B.trivialization ()).baseSet := by
    rw [B.trivialization_baseSet,D.property.1]; trivial
  have hbp : pair (p,0) ∈ b.source :=
    (mem_bundleChart_source _ _ _ _).mpr ⟨hb p,hp⟩
  let A := B.coordinates.linearEquiv
  have eq (z : X × Euclidean (n-m)) : (b (pair z)).val = A ((c z.1).val,z.2) := by
    rw [bundleChart_val B.coordinates (B.trivialization ()) c (pair z) (hb z.1)]
    exact congrArg (fun v => A ((c z.1).val,v)) (D.property.2 _ _)
  obtain ⟨W,hw,hz,G,hg,he⟩ := (hs _ (hu p)).2 b (B.chart_mem () c hc) d hd hbp
    (by rwa [h0])
  change (b (pair (p,0))).val ∈ W at hz
  rw [eq] at hz
  refine ⟨c,hc,hp,G ∘ A,?_,?_⟩
  · filter_upwards [A.continuous.continuousAt.eventually (hw.eventually_mem hz)] with w h
    exact (hg.contDiffAt (hw.mem_nhds h)).comp w A.contDiff.contDiffAt
  · filter_upwards [(pairContinuous D).continuousAt.eventually he] with z hz'
    exact (congrArg G (eq z).symm).trans hz'

omit [CompactSpace X] in
private theorem frameSmooth (N : StableNormalDefs.NormalBundle hi)
    (D : TrivialBundle S (n-m)) (φ : Framing N D) :
    letI := D.val.topology
    letI := N.ambientRealization.space.topology
    letI := N.pullback.space.topology
    letI := N.quotient.topology
    IsSmoothMap D.val.bundle.totalManifold N.quotient.bundle.totalManifold
      (fun z => ⟨z.proj,φ.val z.proj z.snd⟩) := by
  let := D.val.topology
  let := N.ambientRealization.space.topology
  let := N.pullback.space.topology
  let := N.quotient.topology
  apply MetricSplittings.smooth_of_columns D.val.bundle N.quotient.bundle
    (fun p => (φ.val p).toLinearMap)
  intro p
  obtain ⟨j,hj⟩ := N.quotient.bundle.covers p
  have h : p ∈ D.val.bundle.baseSet () := by rw [D.property.1]; trivial
  exact ⟨(),j,h,hj,fun l => φ.property.1 () j l p ⟨h,hj⟩⟩

end Framed
open Framed MapData ConstantRankData TangentBundleData

theorem framedDiskEmbedding : Specs.JointTopology.framedDiskEmbedding := by
  intro m n a X _ _ S T std i hi N D φ
  obtain ⟨_,hc,_⟩ := NormalSplit.split std hi
  let := D.val.topology
  let := N.sourceRealization.space.topology
  let := N.ambientRealization.space.topology
  let := N.pullback.space.topology
  let := N.quotient.topology
  let B := N.pullback.space.bundle
  let d : SmoothBundleMorphism N.sourceRealization.space.bundle B :=
    ⟨N.differential,N.differential_smooth⟩
  obtain ⟨t,ht⟩ := quotient_rightInverse N.sourceRealization.space.bundle B d N.injective N.quotient
  let j : TangentIndex T := ⟨fiberChart n,hc⟩
  have hj (p : X) : i p ∈ N.ambientRealization.space.bundle.baseSet j := by
    rw [N.ambientRealization.baseSet]; exact mem_univ _
  have hb (p : X) : p ∈ B.baseSet j := by
    unfold B
    rw [N.pullback.baseSet]; exact hj p
  let C := fun p => N.ambientTangent.fiberCoordinates.equiv (fiberChart n) hc (i p) (mem_univ _)
  let L := fun p => ((C p).toLinearMap.comp
    ((t.linearMap p).comp (φ.val p).toLinearMap)).toContinuousLinearMap
  let f := fun z : Tot X (n-m) => i z.proj + L z.proj z.snd
  let A := D.val.bundle.totalManifold
  have hs : IsSmoothMap A T f := by
    apply smoothEuclidean_to_smoothMap A f T hc
    apply smoothEuclidean_add A (fun z => i z.proj) (fun z => L z.proj z.snd)
    · exact smoothEuclidean_comp A S _ i D.val.bundle.projection_smooth
        (fun p => smoothAt_target_chart _ _ i p (hi.1 p) (fiberChart n) hc (mem_univ _))
    let g := fun z : Tot X (n-m) =>
      (⟨z.proj,t.linearMap z.proj (φ.val z.proj z.snd)⟩ :
        Bundle.TotalSpace (Euclidean n) (fun p => TangentData.TangentSpace T (i p)))
    have hg : IsSmoothMap A B.totalManifold g :=
      manifoldContDiff_comp (⊤ : ℕ∞) _ _ _ N.quotient.bundle.totalManifold.smoothStructure.property.1.1
        _ _ (frameSmooth N D φ) t.smooth
    intro z
    have h := (Frames.trivializationCoordinates_smoothAt B j (g z) (hb z.proj)).comp
      B.totalManifold.smoothStructure.property.1.1 (hg z)
    apply VectorSmoothAt.congr h
    filter_upwards with y
    exact (N.pullback.coordinates j y.proj (hj y.proj) _).trans
      (N.ambientRealization.coordinates j (i y.proj) (mem_univ _) _)
  have h0 (p : X) : f (pair (p,0)) = i p := by
    change i p + L p 0 = _
    rw [map_zero,add_zero]
  have hv : Vertical N φ (f ∘ pair) 1 := by
    intro p
    refine ⟨fiberChart n,hc,mem_univ _,L p,?_,fun v => ?_⟩
    · exact (L p).hasFDerivAt.const_add (i p)
    · change (N.differential p).range.mkQ
        ((C p).symm (C p (t.linearMap p (φ.val p v)))) = _
      rw [LinearEquiv.symm_apply_apply,one_smul]
      exact ht p _
  obtain ⟨R,hR,_⟩ := fromBundle N D φ f univ isOpen_univ (fun _ => trivial)
    (fun z _ => hs z) h0 hv
  exact ⟨_,R,hR⟩

attribute [local instance] normalTopology

theorem restrictFramedTube : Specs.JointTopology.restrictFramedTube := by
  intro m n X _ _ S T std i hi N D φ _ H h
  obtain ⟨G,hG,hv⟩ := h
  let := D.val.topology
  let B := normalBundle N
  let g := fun z : Tot X (n-m) => (⟨z.proj,φ.val z.proj z.snd⟩ : NormalTotal N)
  have hg : IsSmoothMap D.val.bundle.totalManifold B.totalManifold g := frameSmooth N D φ
  have ht : MapData.ManifoldSmooth
      (MapData.openSubsetAtlas T.smoothStructure.val H.target H.isOpen_target)
      T.smoothStructure.val (Subtype.val : H.target → Euclidean n) :=
    (manifoldContDiff_restrict_open (⊤ : ℕ∞) _ _ id H.target H.isOpen_target).mp
      (fun y _ => manifoldContDiff_id _ _ T.smoothStructure.property.1 y)
  have hs : ManifoldSmoothOn B.totalManifold.smoothStructure.val T.smoothStructure.val
      G H.domain := by
    apply (manifoldContDiff_restrict_open (⊤ : ℕ∞) _ _ G H.domain H.isOpen_domain).mpr
    rw [show (fun z : H.domain => G z.val) = Subtype.val ∘ H.homeomorph from
      funext fun z => (hG z).symm]
    exact manifoldContDiff_comp (⊤ : ℕ∞) _ _ _
      (openSubsetAtlas_isContDiffAtlas (⊤ : ℕ∞) _ T.smoothStructure.property.1
        H.target H.isOpen_target).1 H.homeomorph _ H.smooth ht
  have hz (p : X) : g (pair (p,0)) = normalZero N p := by
    change (⟨p,φ.val p 0⟩ : NormalTotal N) = _
    rw [map_zero]; rfl
  have h0 (p : X) : (G ∘ g) (pair (p,0)) = i p := by
    rw [Function.comp_apply,hz]
    exact (hG ⟨_,H.zero_mem p⟩).symm.trans (H.zero_eq p)
  have hV : Vertical N φ ((G ∘ g) ∘ pair) 1 := by
    intro p
    obtain ⟨l,hl,d,hd,hp,K,hK,hq⟩ := hv p
    let C := B.fiberCoordinates l p hl
    let L := ((φ.val p).trans C).toContinuousLinearEquiv
    refine ⟨d,hd,hp,K.comp L.toContinuousLinearMap,?_,fun v => ?_⟩
    · let A := fun v => (d (G ⟨p,C.symm v⟩)).val
      have hA : HasFDerivAt A K (L 0) := by rw [map_zero]; exact hK
      apply (hA.comp (f := L) 0 L.hasFDerivAt).congr_of_eventuallyEq
      filter_upwards with v
      change (d (G ⟨p,φ.val p v⟩)).val = (d (G ⟨p,C.symm (C (φ.val p v))⟩)).val
      rw [LinearEquiv.symm_apply_apply]
    · exact (hq (L v)).trans (show C.symm (C (φ.val p v)) = 1 • φ.val p v by
        rw [one_smul,LinearEquiv.symm_apply_apply])
  obtain ⟨R,hR,hsub⟩ := fromBundle N D φ (G ∘ g) (g ⁻¹' H.domain)
    (H.isOpen_domain.preimage (continuous_iff_continuousAt.mpr fun z => (hg z).1))
    (fun p => show g (pair (p,0)) ∈ H.domain by rw [hz]; exact H.zero_mem p)
    (fun z h => manifoldContDiffAt_comp B.totalManifold.smoothStructure.property.1.1
      (hg z) (hs _ h)) h0 hV
  exact ⟨_,R,hR,fun z hz' => ⟨hsub z hz',(hG ⟨_,hsub z hz'⟩).symm⟩⟩

end
end JointTopology
