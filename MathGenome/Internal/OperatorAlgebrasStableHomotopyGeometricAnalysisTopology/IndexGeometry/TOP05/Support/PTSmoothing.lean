import Mathlib.Topology.TietzeExtension
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.PTSmoothing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PTTrace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result4_1

noncomputable section
open Set Filter Topology
open scoped unitInterval ContDiff
namespace IndexGeometry.TOP05.PTSmoothing
open BordismSpec Result41Spec StructuredZeroSpec StructuredZeroCore
open FramedCollapseSpec (SmoothNear)
open JointGeometry.UniversalBundle
variable {G : StructureGroup} {n r q d : ℕ} {K : TopCat.{0}}
variable {A : Cycle G n K} {f : Map G A.r A.q A.d K}

def TubeReads (A : Cycle G n K) (f : Map G A.r A.q A.d K) (c : ℝ) :=
  ∀ p : Normal A, Reads (f.f ↑(tube A c p)) (A.data p.val.1).plane
    ((A.data p.val.1).iso ⟨p.val.2,p.property⟩).val (A.label p.val.1)

lemma center_read {c : ℝ} (h : TubeReads A f c) (x : A.M) :
    Reads (f.f ↑(A.emb x)) (A.data x).plane 0 (A.label x) := by
  have hh := h (center A x)
  change Reads (f.f ↑(A.emb x + _ • (0 : V A.d))) (A.data x).plane
    ((A.data x).iso 0).val (A.label x) at hh
  simpa using hh

lemma collapse_zeros (h : Collapse A f) :
    zeros f = range A.emb ∧ ∃ c, TubeReads A f c := by
  obtain ⟨_,_,_,c,_,_,read,out⟩ := h
  have H : TubeReads A f c := by
    intro p
    obtain ⟨P,e,hp⟩ := read p
    cases eq_of_heq e
    exact hp
  refine ⟨?_,c,H⟩
  ext y
  constructor
  · intro hy
    by_cases m : y ∈ range (tube A c)
    · obtain ⟨p,rfl⟩ := m
      obtain ⟨Q,z,hz⟩ := hy
      have e := (reads_unique (H p) hz).2.1
      have k : (⟨p.val.2,p.property⟩ : (A.data p.val.1).normal) = 0 :=
        (A.data p.val.1).iso.map_eq_zero_iff.mp (Subtype.ext e)
      have j : p.val.2 = 0 := congrArg Subtype.val k
      exact ⟨p.val.1,by simp [tube,j]⟩
    · change Hit (f.f ↑y) at hy
      rw [out y m] at hy
      exact (not_hit hy).elim
  · rintro ⟨x,rfl⟩
    exact ⟨_,_,center_read H x⟩

lemma normal_derivative {c : ℝ} (h : TubeReads A f c) (x : A.M)
    (sm : SmoothNear (vectorAt f) (A.emb x)) (w : (A.data x).normal) :
    fderiv ℝ (vectorAt f) (A.emb x) w.val = ((A.data x).iso w).val := by
  let a := fun t : ℝ => (Real.sqrt (1+c*squaredLength (t • w.val)))⁻¹
  have a0 : a 0 = 1 := by simp [a,squaredLength]
  have da : DifferentiableAt ℝ a 0 := by
    unfold a squaredLength
    fun_prop (disch := simp)
  let p := fun t : ℝ => A.emb x + a t • (t • w.val)
  have dp : HasDerivAt p w.val 0 := by
    have d := (hasDerivAt_id' (0:ℝ)).smul_const w.val
    simpa [p,a0] using (da.hasDerivAt.smul d).const_add (A.emb x)
  have p0 : p 0 = A.emb x := by simp [p]
  have e : vectorAt f ∘ p = fun t : ℝ => t • ((A.data x).iso w).val := by
    funext t
    have ht : vectorAt f (p t) = ((A.data x).iso (t • w)).val :=
      vector_eq (h ⟨(x,t • w.val), (A.data x).normal.smul_mem t w.property⟩)
    exact ht.trans (by rw [map_smul]; rfl)
  have dv : DifferentiableAt ℝ (vectorAt f) (p 0) := p0.symm ▸
    (smooth_at sm).differentiableAt (by simp)
  have d := dv.hasFDerivAt.comp_hasDerivAt (0:ℝ) dp
  rw [e,p0] at d
  exact d.unique (by simpa using (hasDerivAt_id' (0:ℝ)).smul_const ((A.data x).iso w).val)

theorem extracts_of_regular (h : Collapse A f) (hf : Regular f) : Extracts f A := by
  obtain ⟨z,c,hc⟩ := collapse_zeros h
  refine ⟨rfl,rfl,rfl,z,?_⟩
  intro x
  have hx : A.emb x ∈ zeros f := z.symm ▸ mem_range_self x
  obtain ⟨sm,reads⟩ := vector_germ hf ⟨_,hx⟩
  exact ⟨_,vectorAt f,HEq.rfl,center_read hc x,sm,reads,normal_derivative hc x sm⟩

def Recovered (A : Cycle G n K) (f : Map G A.r A.q A.d K) :=
  ∃ (g : Map G A.r A.q A.d K) (B : Cycle G n K),
    Regular g ∧ f.f.HomotopicRel g.f {OnePoint.infty} ∧ Extracts g B ∧ cls B = cls A

lemma recovered_of_regular (h : Collapse A f) (hf : Regular f) : Recovered A f :=
  ⟨f,A,hf,ContinuousMap.HomotopicRel.refl _,extracts_of_regular h hf,rfl⟩

variable [CompactSpace K] [T2Space K]

lemma recovered_of_deformation {B : Cycle G n K} (hg : G ≠ .framed)
    (hr : 0 < A.r) (h : Collapse A f) (D : Deformation A B)
    (hb : ∀ g : Map G B.r B.q B.d K, Collapse B g → Recovered B g) :
    Recovered A f := by
  obtain ⟨g,hg'⟩ := Result44.NormalMap.collapse_exists B hg (D.hr ▸ hr)
  obtain ⟨u,C,reg,hom,ex,eq⟩ := hb g hg'
  have e : cls C = cls A := eq.trans (Result41.cls_stable ⟨.deform D⟩).symm
  suffices ∀ {r q d} (v w : Map G r q d K), A.r = r → A.q = q → A.d = d →
      Collapse B v → Regular w → v.f.HomotopicRel w.f {OnePoint.infty} → Extracts w C → Recovered A f from
    this g u D.hr D.hq D.hd hg' reg hom ex
  rintro _ _ _ v w rfl rfl rfl hv hw p hx
  exact ⟨w,C,hw,(PTTrace.deformation hg hr D h hv).trans p,hx,e⟩

open scoped Manifold
open SmoothManifolds.EuclideanTubular.NormalFrames

lemma inverse_near {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a : E} {g : E → F}
    {e : E ≃L[ℝ] F} (dg : HasFDerivAt g e.toContinuousLinearMap a)
    (sg : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ ∞ g z) :
    ∃ j : F → E, j (g a) = a ∧ ∀ᶠ z in 𝓝 (g a), ContDiffAt ℝ ∞ j z ∧ g (j z) = z := by
  let h := sg.self_of_nhds
  let b := h.toOpenPartialHomeomorph g dg (by simp)
  have m : a ∈ b.source := h.mem_toOpenPartialHomeomorph_source dg (by simp)
  have t := b.map_source m
  have c : Tendsto b.symm (𝓝 (g a)) (𝓝 a) := by
    change Tendsto b.symm (𝓝 (b a)) (𝓝 a)
    simpa only [ContinuousAt,b.left_inv m] using b.symm.continuousAt t
  have u := e.nhds
  rw [← dg.fderiv] at u
  refine ⟨b.symm,b.left_inv m,?_⟩
  filter_upwards [b.open_target.eventually_mem t,c.eventually sg,
    c.eventually ((h.continuousAt_fderiv (by simp)).eventually u)] with y hy sy uy
  obtain ⟨l,hl⟩ := uy
  have d : HasFDerivAt g l.toContinuousLinearMap (b.symm y) := by
    rw [hl]
    exact (sy.differentiableAt (by simp)).hasFDerivAt
  exact ⟨b.contDiffAt_symm hy d sy,b.right_inv hy⟩

/-- Smooth footpoint in ambient coordinates. The residual vector is normal. -/
lemma footpoint (A : Cycle G n K) (x : A.M) :
    ∃ π : V A.d → A.M, π (A.emb x) = x ∧ ContinuousAt π (A.emb x) ∧
      ∀ᶠ y in 𝓝 (A.emb x), ContDiffAt ℝ ∞ (A.emb ∘ π) y ∧
        y - A.emb (π y) ∈ (A.data (π y)).normal := by
  have hx : A.M.model.IsInteriorPoint x := by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    change x ∉ A.M.model.boundary A.M
    simp [A.closed.2]
  let e := extChartAt A.M.model x
  let g := A.emb ∘ e.symm
  let D := fderiv ℝ g
  let a := e x
  have ht : a ∈ interior e.target := ModelWithCorners.isInteriorPoint_iff.mp hx
  obtain ⟨hg,hi,hr⟩ := FramedCollapse.normal_chart A.embedded x hx
  obtain ⟨U,ho,hu,hxU,B,L,hB,_,hBL⟩ := exists_local_normal_frames isOpen_interior D
    (hg.fderiv_of_isOpen isOpen_interior (by simp)) a ht hi
  let k := A.d - A.M.dim
  let J := fun z : V A.M.dim × V k => g z.1 + B z.1 z.2
  have inj := Function.LeftInverse.injective (hBL a hxU).2.1
  let b := (LinearEquiv.ofInjective (B a).toLinearMap inj).trans
    (LinearEquiv.ofEq _ _ (hBL a hxU).1)
  have bij := SmoothManifolds.EuclideanTubular.normal_sum_bijective _ (D a) hi rfl b
    (B a) (fun _ => rfl)
  let H := (LinearEquiv.ofBijective ((D a).coprod (B a)).toLinearMap bij).toContinuousLinearEquiv
  have dJ : HasFDerivAt J H.toContinuousLinearMap (a,0) :=
    (((hg.contDiffAt (isOpen_interior.mem_nhds ht)).differentiableAt
      (by simp)).hasFDerivAt.comp (a,(0 : V k)) (hasFDerivAt_fst (𝕜 := ℝ))).add
      (hasFDerivAt_varying_linear_zero ((hB.contDiffAt (ho.mem_nhds hxU)).differentiableAt (by simp)))
  have sm : ∀ᶠ z in 𝓝 (a,(0 : V k)), ContDiffAt ℝ ∞ J z := by
    filter_upwards [continuous_fst.continuousAt.eventually (ho.eventually_mem hxU)] with z hz
    exact ((hg.contDiffAt (isOpen_interior.mem_nhds (hu hz))).comp z contDiffAt_fst).add
      (((hB.contDiffAt (ho.mem_nhds hz)).comp z contDiffAt_fst).clm_apply contDiffAt_snd)
  have inv := inverse_near dJ sm
  have ea : e.symm a = x := e.left_inv (mem_extChartAt_source x)
  rw [show J (a,0) = A.emb x by simp [J,g,ea]] at inv
  obtain ⟨j,j0,sj⟩ := inv
  let p := Prod.fst ∘ j
  have p0 : p (A.emb x) = a := by simp [p,j0]
  have cp : Tendsto p (𝓝 (A.emb x)) (𝓝 a) :=
    p0 ▸ (continuous_fst.continuousAt.comp sj.self_of_nhds.1.continuousAt : ContinuousAt p _)
  have cs : ContinuousAt e.symm a :=
    (contMDiffWithinAt_extChartAt_symm_target_self x (n := 1)).continuousWithinAt.continuousAt
      (mem_interior_iff_mem_nhds.mp ht)
  have ts : Tendsto e.symm (𝓝 a) (𝓝 x) := by simpa only [ContinuousAt,ea] using cs
  refine ⟨e.symm ∘ p,by simp [p0,ea],cs.comp_of_eq (show ContinuousAt p (A.emb x) by
    rw [ContinuousAt,p0]; exact cp) p0,?_⟩
  filter_upwards [sj,cp.eventually (ho.eventually_mem hxU),(ts.comp cp).eventually hr]
    with y hy my ry
  refine ⟨(hg.contDiffAt (isOpen_interior.mem_nhds (hu my))).comp y
    (contDiffAt_fst.comp y hy.1),?_⟩
  change LinearMap.range (D (e (e.symm (p y)))).toLinearMap = _ at ry
  rw [e.right_inv (interior_subset (hu my))] at ry
  have hm : y - g (p y) ∈ LinearMap.range (B (p y)).toLinearMap :=
    ⟨(j y).2,eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hy.2)⟩
  rw [(hBL _ my).1,ry] at hm
  exact (A.normal _ _).mpr fun u => hm _ ⟨u,rfl⟩

open StructuredPerturbation (synth synth_eq)

/-- Local ambient extensions of a frame and the coefficients of the
normal isomorphism in that frame, with the oriented lift retained. -/
def SmoothData (A : Cycle G n K) (x : A.M) : Prop :=
  ∃ (b : Fin A.r → V A.d → V A.q) (U : V A.d → V A.d →L[ℝ] V A.r) (s : ℝ),
    (∀ i, SmoothNear (b i) (A.emb x)) ∧
    (∀ᶠ y in 𝓝 (A.emb x), ContDiffAt ℝ ∞ U y) ∧
    ∀ᶠ z in 𝓝 x, ∃ e : Module.Basis (Fin A.r) ℝ (A.data z).plane.space,
      (∀ i, (e i).val = b i (A.emb z)) ∧ (A.data z).plane.sign e = s ∧
      ∀ w : (A.data z).normal, ((A.data z).iso w).val =
        synth (fun i => b i (A.emb z)) (U (A.emb z) w.val)

lemma near_of_eventually {u : V d → V r} {x : V d}
    (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ u y) : SmoothNear u x := by
  obtain ⟨O,s,o,m⟩ := mem_nhds_iff.mp h
  exact ⟨O,o,m,fun y hy => (show ContDiffAt ℝ ∞ u y from s hy).contDiffWithinAt⟩

lemma tube_inverse (A : Cycle G n K) (x : A.M) (c : ℝ) :
    ∃ (π : V A.d → A.M) (w : V A.d → V A.d),
      π (A.emb x) = x ∧ ContinuousAt π (A.emb x) ∧
      SmoothNear (A.emb ∘ π) (A.emb x) ∧ SmoothNear w (A.emb x) ∧
      ∀ᶠ y in 𝓝 (A.emb x), ∃ h : w y ∈ (A.data (π y)).normal,
        tube A c ⟨(π y,w y),h⟩ = y := by
  obtain ⟨π,p0,cp,hp⟩ := footpoint A x
  let v := fun y => y - A.emb (π y)
  let a := fun y => 1 + -c * squaredLength (v y)
  let w := fun y => (Real.sqrt (a y))⁻¹ • v y
  have cv : ContinuousAt v (A.emb x) :=
    continuousAt_id.sub (A.embedded.2.1.continuous.continuousAt.comp cp)
  have ca : ContinuousAt a (A.emb x) := by
    have h : Continuous (fun z : V A.d => 1 + -c * squaredLength z) := by
      unfold squaredLength
      fun_prop
    exact h.continuousAt.comp cv
  have ha : 0 < a (A.emb x) := by simp [a,v,p0,squaredLength]
  have pos := ca.eventually (lt_mem_nhds ha)
  refine ⟨π,w,p0,cp,near_of_eventually (hp.mono fun _ h => h.1),near_of_eventually ?_,?_⟩
  · filter_upwards [hp,pos] with y hy ey
    have dv : ContDiffAt ℝ ∞ v y := contDiffAt_id.sub hy.1
    have da : ContDiffAt ℝ ∞ a y := by
      unfold a squaredLength
      fun_prop
    exact ((da.sqrt (ne_of_gt ey)).inv (Real.sqrt_pos.mpr ey).ne').smul dv
  · filter_upwards [hp,pos] with y hy ey
    let p : Normal A := ⟨(π y,v y),hy.2⟩
    refine ⟨(shrink (-c) p).property,?_⟩
    change offset A (shrink c (shrink (-c) p)) = y
    have e := shrink_cancel (p := p) (c := -c) ey
    rw [neg_neg] at e
    rw [e]
    simp [offset,p,v]

lemma regular_center {c : ℝ} (h : TubeReads A f c) (x : A.M) (sm : SmoothData A x) :
    RegularAt (fun y => f.f ↑y) (A.emb x) := by
  obtain ⟨b,U,s,sb,sU,hb⟩ := sm
  obtain ⟨π,w,p0,cp,sp,sw,hw⟩ := tube_inverse A x c
  let p := A.emb ∘ π
  let a := A.emb x
  have pa : p a = a := by simp [p,a,p0]
  have tp : Tendsto p (𝓝 a) (𝓝 a) := by
    simpa only [ContinuousAt,pa] using (show ContinuousAt p a from (smooth_at sp).continuousAt)
  let u := fun y => U (p y) (w y)
  let B := fun i => b i ∘ p
  let lab := A.label ∘ π
  have su : SmoothNear u a := by
    apply near_of_eventually
    filter_upwards [tp.eventually sU,smooth_eventually sp,smooth_eventually sw] with y hy sy wy
    exact (hy.comp y (smooth_at sy)).clm_apply (smooth_at wy)
  have sB (i) : SmoothNear (B i) a := by
    apply near_of_eventually
    filter_upwards [tp.eventually (smooth_eventually (sb i)),smooth_eventually sp] with y hy sy
    exact (smooth_at hy).comp y (smooth_at sy)
  have tπ : Tendsto π (𝓝 a) (𝓝 x) := by simpa only [ContinuousAt,p0] using cp
  have H : ∀ᶠ y in 𝓝 a, ∃ e : Module.Basis (Fin A.r) ℝ (A.data (π y)).plane.space,
      (∀ i, (e i).val = B i y) ∧ (A.data (π y)).plane.sign e = s ∧
      Reads (f.f ↑y) (A.data (π y)).plane (∑ i, u y i • B i y) (lab y) := by
    filter_upwards [hw,tπ.eventually hb] with y hy he
    obtain ⟨m,em⟩ := hy
    obtain ⟨e,be,se,ve⟩ := he
    refine ⟨e,be,se,?_⟩
    have hh := h ⟨(π y,w y),m⟩
    rw [em] at hh
    change Reads _ (A.data (π y)).plane (((A.data (π y)).iso ⟨w y,m⟩).val) _ at hh
    rw [ve] at hh
    exact hh
  have hit : ∀ᶠ y : V A.d in 𝓝 a, Hit (f.f ↑y) ↔ u y = 0 := by
    filter_upwards [H] with y hy
    obtain ⟨e,be,_,hy⟩ := hy
    constructor
    · rintro ⟨P,z,hz⟩
      have ez := (reads_unique hy hz).2.1
      apply e.equivFun.symm.injective
      rw [map_zero]
      exact Subtype.ext ((synth_eq (P := (A.data (π y)).plane) e be (u y)).symm.trans ez)
    · intro h0
      exact ⟨_,lab y,by simpa [h0] using hy⟩
  refine ⟨u,B,lab,s,su,?_,sB,A.label.continuous.continuousAt.comp cp,?_⟩
  · have z := hit.self_of_nhds.mp ⟨_,_,center_read h x⟩
    have eq : vectorAt f =ᶠ[𝓝 a] fun y => ∑ i, u y i • B i y := by
      filter_upwards [H] with y hy
      exact vector_eq hy.choose_spec.2.2
    have sv := FramedCollapse.near_congr (frame_smooth su sB) eq
    obtain ⟨e,be,_,_⟩ := hb.self_of_nhds
    intro v
    let l := (A.data x).iso
    let t := l.symm (e.equivFun.symm v)
    refine ⟨t.val,?_⟩
    have d := normal_derivative h x sv t
    change fderiv ℝ (vectorAt f) a t.val = (l t).val at d
    rw [eq.fderiv_eq,frame_deriv su sB z,show l t = _ from l.apply_symm_apply _] at d
    apply e.equivFun.symm.injective
    apply Subtype.ext
    have be' : ∀ i, (e i).val = B i a := by simp [B,be,a,p,p0]
    exact (synth_eq (P := (A.data x).plane) e be' _).symm.trans d
  · filter_upwards [hit,H] with y hy ey
    exact ⟨hy,_,ey⟩

lemma regular_of_smooth (h : Collapse A f) (sm : ∀ x, SmoothData A x) : Regular f := by
  obtain ⟨z,c,t⟩ := collapse_zeros h
  intro y hy
  rw [z] at hy
  obtain ⟨x,rfl⟩ := hy
  exact regular_center t x (sm x)

section Smoothing
variable {M Y E : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {i : M → V d} {W : Set C(M,Y)}
  {R : C(M,Y) → M → Prop}

def LocalExtension (i : M → V d) (u : M → E) (x : M) : Prop :=
  ∃ v : V d → E, (∀ᶠ z in 𝓝 (i x), ContDiffAt ℝ ∞ v z) ∧
    ∀ᶠ y in 𝓝 x, u y = v (i y)

structure PatchChart (i : M → V d) (W : Set C(M,Y)) (R : C(M,Y) → M → Prop)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  source : Set Y
  op : IsOpen source
  get : Y → E
  put : Y → E → Y
  read : ∀ z ∈ source, ContinuousAt get z
  write : ∀ z ∈ source, ∀ a, ContinuousAt (Function.uncurry put) (z,a)
  restore : ∀ z ∈ source, put z (get z) = z
  old : ∀ g ∈ W, ∀ x, g x ∈ source → R g x → LocalExtension i (get ∘ g) x
  new : ∀ g ∈ W, ∀ h ∈ W, ∀ x, g x ∈ source → ∀ u : M → E,
    LocalExtension i u x → (∀ᶠ y in 𝓝 x, h y = put (g y) (u y)) → R h x

def ConnectedIn (W : Set C(M,Y)) (g h : C(M,Y)) :=
  ∃ H : g.Homotopy h, ∀ t, (⟨fun x => H (t,x),H.continuous.comp
    (continuous_const.prodMk continuous_id)⟩ : C(M,Y)) ∈ W

lemma ConnectedIn.trans {g h j : C(M,Y)} (a : ConnectedIn W g h) (b : ConnectedIn W h j) :
    ConnectedIn W g j := by
  obtain ⟨H,hH⟩ := a
  obtain ⟨J,hJ⟩ := b
  refine ⟨H.trans J,fun t => ?_⟩
  by_cases ht : (t : ℝ) ≤ 2⁻¹
  · convert hH ⟨2*t.val,by constructor <;> linarith [t.property.1]⟩ using 1
    ext x
    simp [ContinuousMap.Homotopy.trans_apply,ht]
  · convert hJ ⟨2*t.val-1,by constructor <;> linarith [t.property.2]⟩ using 1
    ext x
    simp [ContinuousMap.Homotopy.trans_apply,ht]

def Patch (W : Set C(M,Y)) (R : C(M,Y) → M → Prop) (f : C(M,Y)) (S : Set M) :=
  ∀ᶠ g in 𝓝 f, g ∈ W → ∀ N ∈ 𝓝 g, ∃ h ∈ N, h ∈ W ∧ ConnectedIn W g h ∧
    ∀ x, (R g x ∨ x ∈ S) → R h x

lemma compact_patching (f : C(M,Y)) (hf : f ∈ W)
    (localP : ∀ x, ∃ s ∈ 𝓝 x, Patch W R f s) :
    ∃ h ∈ W, ConnectedIn W f h ∧ ∀ x, R h x := by
  have hp : Patch W R f univ := by
    refine isCompact_univ.induction_on (p := Patch W R f) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun g hg N hN =>
        ⟨g,mem_of_mem_nhds hN,hg,⟨ContinuousMap.Homotopy.refl g,fun _ => hg⟩,
          fun _ h => h.resolve_right (by simp)⟩
    · intro s t sub p
      filter_upwards [p] with g pg
      intro hg N hN
      obtain ⟨h,a,b,c,k⟩ := pg hg N hN
      exact ⟨h,a,b,c,fun x hx => k x (hx.imp_right fun m => sub m)⟩
    · intro s t p q
      filter_upwards [p,q.eventually_nhds] with g pg qg
      intro hg N hN
      obtain ⟨h,⟨n,qh⟩,wh,gh,rh⟩ := pg hg _
        (inter_mem (eventually_eventually_nhds.mpr hN) qg)
      obtain ⟨k,nk,wk,hk,rk⟩ := qh wh N n
      refine ⟨k,nk,wk,gh.trans hk,fun x hx => rk x ?_⟩
      rcases hx with hx | hx | hx
      · exact .inl (rh _ (.inl hx))
      · exact .inl (rh _ (.inr hx))
      · exact .inr hx
    · intro x _
      obtain ⟨s,m,p⟩ := localP x
      exact ⟨s,mem_nhdsWithin_of_mem_nhds m,p⟩
  obtain ⟨h,_,w,c,r⟩ := hp.self_of_nhds hf univ univ_mem
  exact ⟨h,w,c,fun x => r x (.inr trivial)⟩

lemma approximate_on (hi : IsEmbedding i) {L : Set M} (cl : IsCompact L)
    {u : M → E} (cu : ContinuousOn u L) {ε : ℝ} (he : 0 < ε) :
    ∃ (v : V d → E) (a : C(V d,E)), ContDiff ℝ ∞ v ∧ (∀ y ∈ L, a (i y) = u y) ∧ ∀ z, ‖v z - a z‖ < ε := by
  letI : TietzeExtension.{0} E := TietzeExtension.of_homeo
    (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv.toHomeomorph
  letI : CompactSpace L := isCompact_iff_compactSpace.mp cl
  have emb : IsClosedEmbedding (i ∘ (Subtype.val : L → M)) :=
    ⟨hi.comp IsEmbedding.subtypeVal,(isCompact_range (hi.continuous.comp continuous_subtype_val)).isClosed⟩
  obtain ⟨a,ha⟩ := ContinuousMap.exists_extension' emb
    (⟨L.restrict u,continuousOn_iff_continuous_restrict.mp cu⟩ : C(L,E))
  obtain ⟨v,cv,hv,_⟩ := a.continuous.exists_contDiff_approx ⊤ (ε := fun _ => ε)
    continuous_const (fun _ => he)
  exact ⟨v,a,cv,fun y hy => congrFun ha ⟨y,hy⟩,by simpa only [dist_eq_norm] using hv⟩

lemma patch_at (hi : IsEmbedding i) (oW : IsOpen W)
    (congr : ∀ g h : C(M,Y), ∀ x, g =ᶠ[𝓝 x] h → R g x → R h x)
    (D : PatchChart i W R E) (f : C(M,Y)) (x : M) (hx : f x ∈ D.source) :
    ∃ s ∈ 𝓝 x, Patch W R f s := by
  classical
  obtain ⟨L,cL,xL,sub⟩ := exists_compact_between isCompact_singleton
    (D.op.preimage f.continuous) (singleton_subset_iff.mpr hx)
  obtain ⟨J,cJ,xJ,jl⟩ := exists_compact_between isCompact_singleton isOpen_interior xL
  obtain ⟨O,oO,hO⟩ := hi.isInducing.isOpen_iff.mp (isOpen_interior (s := L))
  obtain ⟨w,cw,_,zw,ow⟩ := StructuredPerturbation.cutoff (cJ.image hi.continuous) oO
    (image_subset_iff.mpr (by rw [hO]; exact jl))
  have wz (y) (hy : y ∉ interior L) : w (i y) = 0 := zw _ fun e => hy (hO ▸ e)
  refine ⟨J,mem_interior_iff_mem_nhds.mp (xJ (mem_singleton x)),?_⟩
  filter_upwards [ContinuousMap.eventually_mapsTo cL D.op
    (show MapsTo f L D.source from fun _ m => sub m)] with g hg
  intro wg N hN
  let T := C(V d,E)
  let act := fun p : T × M => D.put (g p.2)
    (D.get (g p.2) + w (i p.2) • p.1 (i p.2))
  let F := fun p : T × M => if g p.2 ∈ D.source then act p else g p.2
  have fix (h : T) (y : M) (e : w (i y) = 0 ∨ h (i y) = 0) : F (h,y) = g y := by
    have z : w (i y) • h (i y) = 0 := by rcases e with e|e <;> simp [e]
    simp only [F,act,z,add_zero]
    split
    · exact D.restore _ (by assumption)
    · rfl
  have cf : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    rintro ⟨h,y⟩
    have cg := (g.continuous.comp (continuous_snd (X := T))).continuousAt (x := (h,y))
    by_cases m : y ∈ L
    · have ce : ContinuousAt (fun p : T × M => p.1 (i p.2)) (h,y) :=
        (continuous_fst.eval (hi.continuous.comp continuous_snd)).continuousAt
      have cr := (D.read _ (hg m)).comp_of_eq cg rfl
      have cs := (cw.continuous.comp (hi.continuous.comp continuous_snd)).continuousAt (x := (h,y))
      have ca : ContinuousAt act (h,y) :=
        (D.write _ (hg m) _).comp_of_eq (cg.prodMk (cr.add (cs.smul ce))) rfl
      apply ca.congr
      filter_upwards [cg.eventually (D.op.mem_nhds (hg m))] with z hz
      exact (ite_eq_left (show g z.2 ∈ D.source from hz)).symm
    apply cg.congr
    filter_upwards [continuous_snd.continuousAt.eventually
      (cL.isClosed.isOpen_compl.mem_nhds m)] with z hz
    exact (fix z.1 z.2 (.inl (wz _ fun u => hz (interior_subset u)))).symm
  let P : C(T,C(M,Y)) := ContinuousMap.curry ⟨F,cf⟩
  have p0 : P 0 = g := ContinuousMap.ext fun y => fix 0 y (.inr rfl)
  obtain ⟨ε,he,small⟩ := StructuredPerturbation.small_shifts
    (P.continuous.continuousAt.preimage_mem_nhds (show N ∩ W ∈ 𝓝 (P 0) by
      rw [p0]; exact inter_mem hN (oW.mem_nhds wg)))
  have cu : ContinuousOn (D.get ∘ g) L :=
    fun y my => ((D.read _ (hg my)).comp g.continuous.continuousAt).continuousWithinAt
  obtain ⟨v,a,cv,ea,close⟩ := approximate_on hi cL cu he
  let h : T := ⟨v,cv.continuous⟩ - a
  have ph := small h close
  refine ⟨P h,ph.1,ph.2,?_,?_⟩
  · let H : g.Homotopy (P h) :=
      { toFun := fun p => F (p.1.val • h,p.2)
        continuous_toFun := cf.comp (((continuous_subtype_val.comp continuous_fst).smul
          continuous_const).prodMk continuous_snd)
        map_zero_left := fun y => by simp only [show (0 : I).val = 0 from rfl,zero_smul]
                                     exact fix 0 y (.inr rfl)
        map_one_left := fun y => by simp only [show (1 : I).val = 1 from rfl,one_smul]; rfl }
    refine ⟨H,fun t => (small (t.val • h) ?_).2⟩
    intro z
    change ‖t.val • (v z - a z)‖ < ε
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans_lt (close z)
  intro y hy
  by_cases m : y ∈ L
  · let u := fun z => D.get (g z) + w (i z) • h (i z)
    apply D.new g wg _ ph.2 y (hg m) u
    · by_cases j : y ∈ J
      · refine ⟨v,Eventually.of_forall fun _ => cv.contDiffAt,?_⟩
        filter_upwards [hi.continuous.continuousAt.eventually (ow _ (mem_image_of_mem i j)),
          isOpen_interior.eventually_mem (jl j)] with z hz mz
        change D.get (g z) + w (i z) • (v (i z) - a (i z)) = _
        rw [hz,one_smul,ea z (interior_subset mz),Function.comp_apply,add_sub_cancel]
      obtain ⟨b,sb,eb⟩ := D.old g wg y (hg m) (hy.resolve_right j)
      refine ⟨fun z => b z + w z • (v z - b z),?_,?_⟩
      · exact sb.mono fun z sz => sz.add (cw.contDiffAt.smul (cv.contDiffAt.sub sz))
      filter_upwards [eb] with z ez
      change D.get (g z) + w (i z) • (v (i z) - a (i z)) = _
      rw [← ez,Function.comp_apply]
      by_cases mz : z ∈ L
      · rw [ea z mz,Function.comp_apply]
      · simp [wz z (fun e => mz (interior_subset e))]
    filter_upwards [g.continuous.continuousAt.eventually (D.op.eventually_mem (hg m))] with z hz
    exact ite_eq_left (show g z ∈ D.source from hz)
  apply congr g _ y _ (hy.resolve_right fun j => m (interior_subset (jl j)))
  filter_upwards [cL.isClosed.isOpen_compl.mem_nhds m] with z hz
  exact (fix h z (.inl (wz _ fun e => hz (interior_subset e)))).symm

end Smoothing

open StructuredPerturbation (Operator GraphChart HasGraphs normalFrame normalFrame_left
  normalFrame_right inv_cont)
open Result44.NormalMap (basisOp basisOp_inj basisOp_cont)
open FramedCollapse (leftOp leftOp_left)

abbrev Pt := TopCat.of PUnit.{1}

structure Lift (G : StructureGroup) (r q d : ℕ) where
  P : Grass G r q
  z : Target G r q Pt
  E : Operator d q
  read : Reads z P 0 PUnit.unit
  mem : ∀ w, E w ∈ P.space

namespace Lift
variable {m : ℕ}

def coords (p : Lift G r q d) := (p.z,p.E)
instance : TopologicalSpace (Lift G r q d) := TopologicalSpace.induced coords inferInstance

lemma ext {p t : Lift G r q d} (hz : p.z = t.z) (he : p.E = t.E) : p = t := by
  have h := (reads_unique p.read (hz.symm ▸ t.read : Reads p.z t.P 0 PUnit.unit)).1
  cases p; cases t; congr

lemma cz : Continuous (fun p : Lift G r q d => p.z) :=
  (continuous_induced_dom (f := coords)).fst
lemma ce : Continuous (fun p : Lift G r q d => p.E) :=
  (continuous_induced_dom (f := coords)).snd

variable (D : GraphChart G r q m Pt)

def base (p : Lift G r q d) := (D.get p.z).2
def frame (v : V m) := synth (fun i => D.B i v)

lemma smooth_frame : ContDiff ℝ ∞ (frame D) := by
  apply contDiffOn_univ.mp
  apply contDiffOn_clm_apply.mpr
  intro u
  apply contDiffOn_univ.mpr
  change ContDiff ℝ ∞ (fun y => ∑ i, u i • D.B i y)
  exact ContDiff.sum (f := fun i y => u i • D.B i y) fun i _ =>
    (contDiff_const (c := u i)).smul (D.smooth i)

variable {D} {p : Lift G r q d}

lemma base_basis (hp : p.z ∈ D.source) :
    ∃ e : Module.Basis (Fin r) ℝ p.P.space,
      (∀ i, (e i).val = D.B i (base D p)) ∧ p.P.sign e = D.sign := by
  obtain ⟨P,e,b,s,h⟩ := D.write _ hp (D.get p.z)
  rw [D.restore _ hp] at h
  obtain rfl := (reads_unique h p.read).1
  exact ⟨e,b,s⟩

lemma frame_unit (hp : p.z ∈ D.source) : IsUnit (D.L.comp (frame D (base D p))) := by
  obtain ⟨e,b,_⟩ := base_basis hp
  have he : ⇑(D.L.comp (frame D (base D p))) =
      (fun w : p.P.space => D.L w.val) ∘ e.equivFun.symm :=
    funext fun v => congrArg D.L (synth_eq (P := p.P) e b v)
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr
    (by rw [he]; exact (D.read _ hp _ _ _ p.read).2.1.comp e.equivFun.symm.bijective)

abbrev Params (d r m : ℕ) := V m × Operator d r

def get (D : GraphChart G r q m Pt) (p : Lift G r q d) : Params d r m :=
  (base D p,(Ring.inverse (D.L.comp (frame D (base D p)))).comp (D.L.comp p.E))

lemma read_cont (hp : p.z ∈ D.source) : ContinuousAt (get D) p := by
  have cb : ContinuousAt (base D) p := ((D.readCont _ hp).comp cz.continuousAt).snd
  have cf := (smooth_frame D).continuous.continuousAt.comp cb
  exact cb.prodMk_nhds ((inv_cont (continuousAt_const.clm_comp cf) (frame_unit hp)).clm_comp
    (continuousAt_const.clm_comp ce.continuousAt))

lemma restore_op (hp : p.z ∈ D.source) :
    (frame D (base D p)).comp (get D p).2 = p.E := by
  obtain ⟨e,b,_⟩ := base_basis hp
  apply ContinuousLinearMap.ext
  intro w
  let u := e.equivFun ⟨p.E w,p.mem w⟩
  have h : frame D (base D p) u = p.E w :=
    (synth_eq (P := p.P) e b u).trans (congrArg Subtype.val (e.equivFun.symm_apply_apply _))
  let T := D.L.comp (frame D (base D p))
  change frame D (base D p) (Ring.inverse T (D.L (p.E w))) = p.E w
  rw [← h]
  change frame D (base D p) ((Ring.inverse T * T) u) = _
  rw [Ring.inverse_mul_cancel _ (frame_unit hp)]
  rfl

lemma can_write (hp : p.z ∈ D.source) (v : Params d r m) :
    ∃ t : Lift G r q d, t.z = D.put p.z (0,v.1) ∧ t.E = (frame D v.1).comp v.2 := by
  obtain ⟨P,e,b,_,h⟩ := D.write _ hp (0,v.1)
  refine ⟨⟨P,_,_,?_,?_⟩,rfl,rfl⟩
  · simpa using h
  · intro w
    change synth (fun i => D.B i v.1) (v.2 w) ∈ P.space
    rw [synth_eq (P := P) e b]
    exact Subtype.property _

def put (D : GraphChart G r q m Pt) (p : Lift G r q d) (v : Params d r m) : Lift G r q d := by
  classical
  exact if h : p.z ∈ D.source then (can_write h v).choose else p

lemma put_eq (hp : p.z ∈ D.source) (v : Params d r m) :
    (put D p v).z = D.put p.z (0,v.1) ∧ (put D p v).E = (frame D v.1).comp v.2 := by
  rw [put,dite_eq_left hp]
  exact (can_write hp v).choose_spec

lemma restore (hp : p.z ∈ D.source) : put D p (get D p) = p := by
  apply ext
  · rw [(put_eq hp _).1]
    have h : (0,(get D p).1) = D.get p.z :=
      Prod.ext (by simpa using (D.read _ hp _ _ _ p.read).1.symm) rfl
    rw [h,D.restore _ hp]
  · exact (put_eq hp _).2.trans (restore_op hp)

lemma write_cont (hp : p.z ∈ D.source) (v : Params d r m) :
    ContinuousAt (Function.uncurry (put D)) (p,v) := by
  have ind : IsInducing (@coords G r q d) := ⟨rfl⟩
  apply ind.continuousAt_iff.mpr
  have c := (cz.comp (continuous_fst (Y := Params d r m))).continuousAt (x := (p,v))
  have b := (continuous_fst.comp continuous_snd).continuousAt (x := (p,v))
  have a := (D.writeCont _ hp (0,v.1)).comp_of_eq
    (c.prodMk (continuousAt_const.prodMk b)) rfl
  have e := ((smooth_frame D).continuous.continuousAt.comp b).clm_comp
    (continuous_snd.comp continuous_snd).continuousAt
  apply ContinuousAt.congr (a.prodMk_nhds e)
  filter_upwards [c.eventually (D.isOpen.mem_nhds hp)] with y hy
  exact Prod.ext (put_eq hy y.2).1.symm (put_eq hy y.2).2.symm

lemma smooth_get {M : Type} [TopologicalSpace M] {i : M → V d}
    {g : C(M,Lift G r q d)} {x : M} (ci : Continuous i) (hx : (g x).z ∈ D.source)
    (sm : LocalExtension i (fun y => (g y).E) x)
    (J : Operator r d) (inj : Function.Injective ((g x).E.comp J)) :
    LocalExtension i (get D ∘ g) x := by
  obtain ⟨V',sv,ev⟩ := sm
  let T := fun z => (V' z).comp J
  let M' := fun z => D.L.comp (T z)
  have unit : IsUnit (M' (i x)) := by
    apply ContinuousLinearMap.isUnit_iff_bijective.mpr
    suffices h : Function.Injective (M' (i x)) from
      ⟨h,LinearMap.surjective_of_injective (f := (M' (i x)).toLinearMap) h⟩
    dsimp only [M',T]
    rw [← ev.self_of_nhds]
    intro u v e
    apply inj
    exact congrArg Subtype.val ((D.read _ hx _ _ _ (g x).read).2.1.1
      (a₁ := ⟨_,(g x).mem (J u)⟩) (a₂ := ⟨_,(g x).mem (J v)⟩) e)
  have st : ∀ᶠ z in 𝓝 (i x), ContDiffAt ℝ ∞ T z :=
    sv.mono fun _ h => h.clm_comp contDiffAt_const
  have sM : ∀ᶠ z in 𝓝 (i x), ContDiffAt ℝ ∞ M' z :=
    st.mono fun _ h => contDiffAt_const.clm_comp h
  have um := sM.self_of_nhds.continuousAt.eventually (Units.isOpen.eventually_mem unit)
  let b := fun z => D.enc (normalFrame D.L (T z))
  have sb : ∀ᶠ z in 𝓝 (i x), ContDiffAt ℝ ∞ b z := by
    filter_upwards [st,sM,um] with z h k u
    have iv : ContDiffAt ℝ ∞ Ring.inverse (M' z) := contDiffAt_ringInverse ℝ u.unit
    exact D.enc.contDiff.contDiffAt.comp z (h.clm_comp (iv.comp z k))
  have eb : ∀ᶠ y in 𝓝 x, base D (g y) = b (i y) := by
    filter_upwards [ev,ci.continuousAt.eventually um,
      (cz.comp g.continuous).continuousAt.eventually (D.isOpen.eventually_mem hx)] with y hy uy my
    refine (D.read _ my _ _ _ (g y).read).2.2 _ ?_ (normalFrame_left uy)
    intro w
    unfold normalFrame T
    rw [← hy]
    exact (g y).mem _
  let L := fun z => D.L.comp (frame D (b z))
  have sl : ∀ᶠ z in 𝓝 (i x), ContDiffAt ℝ ∞ L z :=
    sb.mono fun z h => contDiffAt_const.clm_comp ((smooth_frame D).contDiffAt.comp z h)
  have ul : IsUnit (L (i x)) := by
    unfold L
    rw [← eb.self_of_nhds]
    exact frame_unit hx
  refine ⟨fun z => (b z,(Ring.inverse (L z)).comp (D.L.comp (V' z))),?_,?_⟩
  · filter_upwards [sb,sl,sv,sl.self_of_nhds.continuousAt.eventually
      (Units.isOpen.eventually_mem ul)] with z h k v u
    have iv : ContDiffAt ℝ ∞ Ring.inverse (L z) := contDiffAt_ringInverse ℝ u.unit
    exact h.prodMk ((iv.comp z k).clm_comp (contDiffAt_const.clm_comp v))
  filter_upwards [eb,ev] with y by' vy
  simp only [Function.comp_apply,get,L,by',vy]

def Injects (a : Datum G r d q) (p : Lift G r q d) :=
  Function.Injective (fun v : a.normal => p.E v.val)

lemma basis_injects (a : Datum G r d q) (p : Lift G r q d)
    (b : Module.Basis (Fin r) ℝ a.normal) :
    Injects a p ↔ Function.Injective (p.E.comp (basisOp b)) := by
  constructor
  · intro h
    exact fun u v e => b.equivFun.symm.injective (h (a₁ := b.equivFun.symm u) (a₂ := b.equivFun.symm v) e)
  intro h u v e
  obtain ⟨u,rfl⟩ := b.equivFun.symm.surjective u
  obtain ⟨v,rfl⟩ := b.equivFun.symm.surjective v
  exact congrArg b.equivFun.symm (h e)

lemma open_inj : IsOpen {T : Operator d q | Function.Injective T} :=
  ContinuousLinearMap.isOpen_injective

lemma valid_open {M : Type} [TopologicalSpace M] {a : M → Datum G r d q} (ha : Family a) :
    IsOpen {t : M × Lift G r q d | Injects (a t.1) t.2} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨x,p⟩ h
  obtain ⟨U,o,m,b,hb,_⟩ := ha x
  let j := Prod.map (Subtype.val : U → M) (id : Lift G r q d → _)
  have oj : IsOpenEmbedding j := o.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
  have c : Continuous (fun y : U × Lift G r q d => y.2.E.comp (basisOp (b y.1))) :=
    (ce.comp continuous_snd).clm_comp ((basisOp_cont b hb).comp continuous_fst)
  let z : U × Lift G r q d := (⟨x,m⟩,p)
  have hz := (basis_injects _ p (b z.1)).mp h
  rw [← show j z = (x,p) from rfl,← oj.map_nhds_eq]
  change ∀ᶠ t in map j (𝓝 z), Injects (a t.1) t.2
  rw [eventually_map]
  filter_upwards [(c.continuousAt (x := z)).eventually (open_inj.eventually_mem hz)] with y hy
  exact (basis_injects _ _ (b y.1)).mpr hy

abbrev Maps (A : Cycle G n K) := C(A.M,Lift G A.r A.q A.d)
def valid (A : Cycle G n K) : Set (Maps A) := {g | ∀ x, Injects (A.data x) (g x)}
def smooth (A : Cycle G n K) (g : Maps A) (x : A.M) :=
  LocalExtension A.emb (fun y => (g y).E) x

lemma op_valid (A : Cycle G n K) : IsOpen (valid A) := by
  letI := A.closed.1
  apply isOpen_iff_mem_nhds.mpr
  intro g hg
  have c : Continuous (fun p : Maps A × A.M => (p.2,p.1 p.2)) :=
    continuous_snd.prodMk continuous_eval
  have h : ∀ᶠ f in 𝓝 g, ∀ x ∈ (univ : Set A.M), Injects (A.data x) (f x) :=
    isCompact_univ.eventually_forall_of_forall_eventually fun x _ =>
      (c.continuousAt (x := (g,x))).eventually ((valid_open A.regular).eventually_mem (hg x))
  exact h.mono fun _ hy x => hy x trivial

lemma smooth_params {g : Maps A} (h : g ∈ valid A) {x : A.M}
    {m} {D : GraphChart G A.r A.q m Pt} (hx : (g x).z ∈ D.source)
    (s : smooth A g x) : LocalExtension A.emb (get D ∘ g) x := by
  obtain ⟨U,_,m,b,_⟩ := A.regular x
  exact smooth_get A.embedded.2.1.continuous hx s (basisOp (b ⟨x,m⟩))
    ((basis_injects _ _ _).mp (h x))

def chart (A : Cycle G n K) {m} (D : GraphChart G A.r A.q m Pt) :
    PatchChart A.emb (valid A) (smooth A) (Params A.d A.r m) where
  source := (fun p => p.z) ⁻¹' D.source
  op := D.isOpen.preimage cz
  get := get D
  put := put D
  read _ h := read_cont h
  write _ h := write_cont h
  restore _ h := restore h
  old _ h _ hx := smooth_params h hx
  new := by
    intro g _ h _ x hx u su eu
    obtain ⟨v,sv,ev⟩ := su
    refine ⟨fun z => (frame D (v z).1).comp (v z).2,?_,?_⟩
    · exact sv.mono fun z hz => ((smooth_frame D).contDiffAt.comp z hz.fst).clm_comp hz.snd
    filter_upwards [ev,eu,(cz.comp g.continuous).continuousAt.eventually
      (D.isOpen.eventually_mem hx)] with y ey hy my
    rw [hy,ey]
    exact (put_eq my _).2

lemma smooth_approx (A : Cycle G n K) (charts : HasGraphs G A.r A.q Pt) (f : Maps A)
    (hf : f ∈ valid A) : ∃ h ∈ valid A, ConnectedIn (valid A) f h ∧ ∀ x, smooth A h x := by
  letI := A.closed.1
  apply compact_patching f hf
  intro x
  obtain ⟨m,D,hx⟩ := charts _ ⟨_,_,(f x).read⟩
  refine patch_at A.embedded.2.1 (op_valid A) ?_ (chart A D) f x hx
  rintro g h y e ⟨v,s,r⟩
  exact ⟨v,s,(e.and r).mono fun z hz => by dsimp only; rw [← hz.1]; exact hz.2⟩

open Result44.NormalMap (vector_cont projector_cont family_centers)
open scoped Matrix

lemma initial (A : Cycle G n K) (hg : G ≠ .framed) (hr : 0 < A.r) :
    ∃ f : Maps A, f ∈ valid A ∧ ∀ x, (f x).P = (A.data x).plane ∧
      ∀ v : (A.data x).normal, (f x).E v.val = ((A.data x).iso v).val := by
  have rank (x : A.M) : Module.finrank ℝ (A.data x).normal = A.r :=
    (A.data x).iso.finrank_eq.trans (A.data x).plane.rank
  choose P hp using fun x => plane_exists _ (rank x)
  have cp : Continuous P := by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨U,o,m,b,c,_⟩ := A.regular x
    apply (o.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨x,m⟩)).mp
    exact (projector_cont (fun y : U => P y.val) (fun y => hp y.val) b c).continuousAt
  let proj (x : A.M) := (P x).val.toLin'.codRestrict (A.data x).normal
    (fun w => by rw [← hp x]; exact ⟨w,rfl⟩)
  let E (x : A.M) := (((A.data x).plane.space.subtype.comp
    (A.data x).iso.toLinearMap).comp (proj x)).toContinuousLinearMap
  have e (x : A.M) (v : (A.data x).normal) : E x v.val = ((A.data x).iso v).val := by
    have k : proj x v.val = v := Subtype.ext ((memPlane (P x) v.val).mp
      (by rw [hp]; exact v.property))
    exact congrArg (fun w => ((A.data x).iso w).val) k
  have cE : Continuous E := by
    rw [continuous_clm_apply]
    intro v
    have cv := vector_cont (fun {_ _} T => leftOp T) (fun h => leftOp_left h)
      (fun c h => FramedCollapse.leftOp_cont c h) A.regular
    have c : Continuous (fun x : A.M => (P x).val *ᵥ v) :=
      (continuous_subtype_val.comp cp).matrix_mulVec continuous_const
    exact cv.comp ((continuous_id.prodMk c).subtype_mk
      (fun x => (proj x v).property))
  obtain ⟨z,hz⟩ := family_centers (X := Pt) A.regular ⟨hg,A.fits,A.unitaryStage⟩ hr
    (ContinuousMap.const A.M (PUnit.unit : Pt))
  let g (x : A.M) : Lift G A.r A.q A.d :=
    ⟨(A.data x).plane,z x,E x,hz x,fun w => ((A.data x).iso (proj x w)).property⟩
  have cg : Continuous g := (show IsInducing (@coords G A.r A.q A.d) from
    ⟨rfl⟩).continuous_iff.mpr (z.continuous.prodMk cE)
  refine ⟨⟨g,cg⟩,?_,fun x => ⟨rfl,e x⟩⟩
  intro x u v h
  exact (A.data x).iso.injective (Subtype.ext ((e x u).symm.trans (h.trans (e x v))))

def data (a : Datum G r d q) (p : Lift G r q d) (h : Injects a p) : Datum G r d q :=
  let l := (p.E.toLinearMap.comp a.normal.subtype).codRestrict p.P.space (fun v => p.mem v.val)
  have inj : Function.Injective l := fun _ _ e => h (congrArg Subtype.val e)
  have dim := a.iso.finrank_eq.trans (a.plane.rank.trans p.P.rank.symm)
  ⟨a.normal,p.P,LinearEquiv.ofBijective l ⟨inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj⟩⟩

lemma data_eq (a : Datum G r d q) (p : Lift G r q d) (h : Injects a p)
    (e : p.P = a.plane) (k : ∀ v : a.normal, p.E v.val = (a.iso v).val) :
    data a p h = a := by
  cases a with
  | mk N P l =>
    cases p with
    | mk Q z E b j =>
      change Q = P at e
      subst Q
      apply congrArg (fun i : N ≃ₗ[ℝ] P.space => (⟨N,P,i⟩ : Datum G r d q))
      apply LinearEquiv.ext
      exact fun w => Subtype.ext (k w)

lemma family {M : Type} [TopologicalSpace M] {a : M → Datum G r d q}
    (ha : Family a) {g : M → Lift G r q d} (cg : Continuous g)
    (h : ∀ x, Injects (a x) (g x)) (charts : HasGraphs G r q Pt) :
    Family (fun x => data (a x) (g x) (h x)) := by
  intro x
  obtain ⟨m,D,hx⟩ := charts _ ⟨_,_,(g x).read⟩
  obtain ⟨U,o,mx,b,cb,_⟩ := ha x
  let S := U ∩ (fun y => (g y).z) ⁻¹' D.source
  have os : IsOpen S := o.inter (D.isOpen.preimage (cz.comp cg))
  have ms : x ∈ S := ⟨mx,hx⟩
  let j := fun y : S => (⟨y.val,y.property.1⟩ : U)
  have cj : Continuous j := continuous_subtype_val.subtype_mk _
  let p := fun y : S => g y.val
  have cp : Continuous p := cg.comp continuous_subtype_val
  have hp (y : S) : (p y).z ∈ D.source := y.property.2
  choose e be se using fun y : S => base_basis (hp y)
  have cbase : Continuous (fun y => base D (p y)) :=
    continuous_iff_continuousAt.mpr fun y => ((D.readCont _ (hp y)).comp_of_eq
      (cz.comp cp).continuousAt rfl).snd
  have cE (i) : Continuous (fun y => (e y i).val) :=
    ((D.smooth i).continuous.comp cbase).congr (fun y => (be y i).symm)
  let l : ∀ y : S, (a y.val).normal ≃ₗ[ℝ] (p y).P.space := fun y : S => (data (a y.val) (p y) (h y.val)).iso
  let c := fun y : S => (e y).map (l y).symm
  have eq (y : S) : (c y).map (l y) = e y := by
    apply DFunLike.ext
    intro i
    rw [Module.Basis.map_apply]
    unfold c
    rw [Module.Basis.map_apply,LinearEquiv.apply_symm_apply]
  refine ⟨S,os,ms,c,?_,?_,?_⟩
  · let B := fun y : S => basisOp (b (j y))
    have cB : Continuous B := (basisOp_cont b cb).comp cj
    have ci := FramedCollapse.leftOp_cont ((ce.comp cp).clm_comp cB)
      (fun y => (basis_injects _ _ (b (j y))).mp (h y.val))
    intro i
    apply (cB.clm_apply (ci.clm_apply (cE i))).congr
    intro y
    let v := (b (j y)).equivFun (c y i)
    have bv : B y v = (c y i).val := congrArg Subtype.val
      ((b (j y)).equivFun.symm_apply_apply (c y i))
    have ev : ((p y).E.comp (B y)) v = (e y i).val := by
      rw [ContinuousLinearMap.comp_apply,bv]
      change (l y (c y i)).val = _
      rw [show l y (c y i) = e y i from congrArg (fun b => b i) (eq y)]
    change B y (leftOp ((p y).E.comp (B y)) (e y i).val) = _
    rw [← ev,leftOp_left ((basis_injects _ _ (b (j y))).mp (h y.val)),bv] <;> rfl
  · intro i
    apply (cE i).congr
    intro y
    exact congrArg Subtype.val (congrArg (fun b => b i) (eq y).symm)
  · intro y
    let t : S := ⟨x,ms⟩
    change (p y).P.sign ((c y).map (l y)) = (p t).P.sign ((c t).map (l t))
    rw [eq,eq,se,se]

def cycle (A : Cycle G n K) (g : Maps A) (hg : g ∈ valid A)
    (charts : HasGraphs G A.r A.q Pt) : Cycle G n K :=
  { A with
    data := fun x => data (A.data x) (g x) (hg x)
    normal := A.normal
    regular := family A.regular g.continuous hg charts }

lemma cycle_smooth {g : Maps A} (hg : g ∈ valid A)
    (charts : HasGraphs G A.r A.q Pt) (x : A.M) (sm : smooth A g x) :
    SmoothData (cycle A g hg charts) x := by
  obtain ⟨m,D,hx⟩ := charts _ ⟨_,_,(g x).read⟩
  obtain ⟨u,su,eu⟩ := smooth_params hg hx sm
  refine ⟨fun i z => D.B i (u z).1,fun z => (u z).2,D.sign,?_,?_,?_⟩
  · intro i
    exact near_of_eventually (su.mono fun z h => (D.smooth i).contDiffAt.comp z h.fst)
  · exact su.mono fun _ h => h.snd
  · filter_upwards [eu,(cz.comp g.continuous).continuousAt.eventually
      (D.isOpen.eventually_mem hx)] with y ey my
    obtain ⟨b,be,se⟩ := base_basis my
    dsimp only [cycle]
    rw [← ey]
    exact ⟨b,be,se,fun w => DFunLike.congr_fun (restore_op my).symm w.val⟩

theorem smooth_deformation (A : Cycle G n K) (hg : G ≠ .framed) (hr : 0 < A.r) :
    ∃ B : Cycle G n K, Nonempty (Deformation A B) ∧ ∀ x, SmoothData B x := by
  have charts : HasGraphs G A.r A.q Pt := by
    cases G with
    | O => exact StructuredPerturbation.o_graphs
    | SO => exact StructuredPerturbation.so_graphs
    | U => exact StructuredPerturbation.u_graphs (A.unitaryStage rfl).1 (A.unitaryStage rfl).2
    | framed => exact (hg rfl).elim
  obtain ⟨f,hf,ef⟩ := initial A hg hr
  obtain ⟨g,hg',⟨H,hH⟩,sg⟩ := smooth_approx A charts f hf
  let B := cycle A g hg' charts
  have validH (p : Time × A.M) : Injects (A.data p.2) (H p) := hH p.1 p.2
  let F := fun p : Time × A.M => data (A.data p.2) (H p) (validH p)
  have fam : Family F := family (DeformationTrace.family_comp A.regular continuous_snd)
    H.continuous validH charts
  refine ⟨B,⟨{ u := Equiv.refl _
               param := ⟨contMDiff_id,contMDiff_id,fun _ => rfl⟩
               hd := rfl
               hq := rfl
               hr := rfl
               path := fun z => A.emb z.2
               smooth := (A.embedded.1.comp contMDiff_snd).contMDiffOn
               slices := fun _ => A.embedded
               data := F
               regular := fam
               normal := fun _ => A.normal
               start := ?_
               finish := ?_ }⟩,fun x => cycle_smooth hg' charts x (sg x)⟩
  · intro x
    refine ⟨rfl,data_eq _ _ _ ?_ ?_⟩
    · rw [H.apply_zero]
      exact (ef x).1
    · rw [H.apply_zero]
      exact (ef x).2
  · intro x
    have eq : F (1,x) = B.data x := by
      have e := H.apply_one x
      exact (show ∀ p q : Lift G A.r A.q A.d, p = q →
        ∀ (u : Injects (A.data x) p) (v : Injects (A.data x) q),
          data (A.data x) p u = data (A.data x) q v from
        by rintro p _ rfl _ _; rfl) _ _ e (validH (1,x)) (hg' x)
    refine ⟨rfl,?_⟩
    rw [eq]
    exact DeformationTrace.carries_id _

end Lift

theorem recovery {G : StructureGroup} {n : ℕ} {K : TopCat.{0}} [CompactSpace K] [T2Space K]
    (A : Cycle G n K) (hg : G ≠ .framed) (hr : 0 < A.r)
    (f : Map G A.r A.q A.d K) (hf : Collapse A f) :
    ∃ (g : Map G A.r A.q A.d K) (B : Cycle G n K),
      Regular g ∧ f.f.HomotopicRel g.f {OnePoint.infty} ∧ Extracts g B ∧ cls B = cls A := by
  obtain ⟨B,⟨D⟩,sm⟩ := Lift.smooth_deformation A hg hr
  exact recovered_of_deformation hg hr hf D fun _ h =>
    recovered_of_regular h (regular_of_smooth h sm)

end IndexGeometry.TOP05.PTSmoothing
