import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.DoubleTrace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.OddTrackLift
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.OddTrackCylinder
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.OddTrackRealization
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

noncomputable section
namespace IndexGeometry.TOP08.OddTrackRealization
open IndexGeometry.TOP08.Geometry GEO12 IntersectionSpec OddTrackRealizationSpec Set Filter
open scoped Manifold Topology ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

section Second
variable {T V W U Y : Type}
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- In fixed charts insert time and space by J. Only the spatial projection K
of the output enters the mixed derivative. -/
theorem mixedProjection (J : T × V →L[ℝ] U) (K : Y →L[ℝ] W)
    (F : U → Y) (G : T × V → W) (p : T × V)
    (A : Set T) (B : Set V) (ha : A ∈ 𝓝 p.1) (hb : B ∈ 𝓝 p.2)
    (hf : ContDiffAt ℝ ∞ F (J p)) (he : G =ᶠ[𝓝 p] K ∘ F ∘ J)
    (u : T × V) (v : V) :
    fderivWithin ℝ (fun q : T × V =>
      fderivWithin ℝ (fun z => G (q.1,z)) B q.2) (A ×ˢ B) p u v =
    K (fderiv ℝ (fderiv ℝ F) (J p) (J u) (J (0,v))) := by
  let L := J.comp (ContinuousLinearMap.inr ℝ T V)
  let C : (U →L[ℝ] Y) →L[ℝ] (V →L[ℝ] W) :=
    (ContinuousLinearMap.compL ℝ V Y W K).comp
      ((ContinuousLinearMap.compL ℝ V U Y).flip L)
  have hg : (fun q : T × V => fderivWithin ℝ (fun z => G (q.1,z)) B q.2)
      =ᶠ[𝓝 p] C ∘ fderiv ℝ F ∘ J := by
    filter_upwards [continuousAt_snd.eventually (eventually_eventually_nhds.mpr hb),
      he.eventuallyEq_nhds, J.continuous.continuousAt.eventually
        ((hf.of_le (by simp : 1 ≤ (∞ : WithTop ℕ∞))).eventually (by simp))] with q hq eq df
    let i : V → T × V := fun z => (q.1,z)
    have di : HasFDerivAt i (ContinuousLinearMap.inr ℝ T V) q.2 :=
      (hasFDerivAt_const q.1 _).prodMk (hasFDerivAt_id _)
    have eg : (fun z => G (q.1,z)) =ᶠ[𝓝 q.2] K ∘ F ∘ J ∘ i := eq.comp_tendsto di.continuousAt
    rw [fderivWithin_of_mem_nhds (show B ∈ 𝓝 q.2 from hq), eg.fderiv_eq]
    have dj := J.hasFDerivAt.comp q.2 di
    have dg : DifferentiableAt ℝ F ((J ∘ i) q.2) := df.differentiableAt (by simp)
    exact (K.hasFDerivAt.comp q.2 (dg.hasFDerivAt.comp q.2
      dj)).fderiv
  have hn : A ×ˢ B ∈ 𝓝 p := prod_mem_nhds ha hb
  rw [fderivWithin_of_mem_nhds hn,hg.fderiv_eq,
    (C.hasFDerivAt.comp _ (((hf.fderiv_right (m := 1) (by simp)).differentiableAt
      one_ne_zero).hasFDerivAt.comp _ J.hasFDerivAt)).fderiv]
  rfl
end Second

abbrev T := JetSpec.Time true

/-- The cylinder chart places time last. The jet model uses a one-coordinate function first. -/
def pack (n : ℕ) : T × E n →L[ℝ] E (n+1) :=
  ContinuousLinearMap.pi fun i => Fin.lastCases
    ((ContinuousLinearMap.proj (⟨0,by decide⟩ : Fin true.toNat)).comp (ContinuousLinearMap.fst ℝ T (E n)))
    (fun j => (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ T (E n))) i

variable {n m : ℕ}

@[simp] theorem pack_last (p : T × E n) : pack n p (Fin.last n) = p.1 (0 : Fin 1) := by
  simp [pack]; rfl

@[simp] theorem pack_init (p : T × E n) (i : Fin n) : pack n p i.castSucc = p.2 i := by
  simp [pack]

def headL (n : ℕ) : E (n+1) →L[ℝ] E n :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.castSucc

def tick (n : ℕ) : E (n+1) →L[ℝ] ℝ := ContinuousLinearMap.proj (Fin.last n)

theorem unpack_eq (v : E (n+1)) :
    pack n (fun _ => tick n v,headL n v) = v := by
  funext i
  cases i using Fin.lastCases <;> simp [tick,headL]

theorem coords_ext {v w : E (n+1)} (a : tick n v = tick n w)
    (b : headL n v = headL n w) : v = w := by
  exact (unpack_eq v).symm.trans (by rw [a,b,unpack_eq])

@[simp] theorem tick_pack (p : T × E n) : tick n (pack n p) = p.1 (0 : Fin 1) := pack_last p
@[simp] theorem head_pack (p : T × E n) : headL n (pack n p) = p.2 :=
  funext (pack_init p)

theorem pack_zero {v : E (n+1)} (h : tick n v = 0) :
    pack n (0, headL n v) = v := coords_ext (by rw [tick_pack]; exact h.symm) (head_pack _)

theorem second_tick {F : E (n+1) → E (m+1)} {p : E (n+1)}
    (hf : ContDiffAt ℝ ∞ F p) (he : tick m ∘ F =ᶠ[𝓝 p] tick n)
    (u v : E (n+1)) : tick m (fderiv ℝ (fderiv ℝ F) p u v) = 0 := by
  let K := ContinuousLinearMap.compL ℝ (E (n+1)) (E (m+1)) ℝ (tick m)
  have eg : K ∘ fderiv ℝ F =ᶠ[𝓝 p] fun _ => tick n := by
    filter_upwards [he.eventuallyEq_nhds,
      (hf.of_le (by simp : 1 ≤ (∞ : WithTop ℕ∞))).eventually (by simp)] with q hq h
    have e := hq.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ (tick m).differentiableAt (h.differentiableAt one_ne_zero),
      (tick m).fderiv,(tick n).fderiv] at e
    exact e
  have e := eg.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ K.differentiableAt
      ((hf.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero),
      K.fderiv,fderiv_const_apply] at e
  exact DFunLike.congr_fun (DFunLike.congr_fun e u) v

section Interior
open JetSpec (MapsAt velocity spatial cube Admissible)
variable {P M : Space} {f : MapsAt (fun _ : Fin 1 => P) M true}
  {t : T} {x y : P}

theorem pairInterior (hp : PairTest f) (ht : t ∈ cube true) (hi : t ∉ frontier (cube true))
    (hn : x ≠ y) (he : f 0 (t,x) = f 0 (t,y))
    (A B : E (P.dim+1) →L[ℝ] E (M.dim+1))
    (ha : ∀ u v, A (pack P.dim (u,v)) = pack M.dim (u,velocity f t 0 x u v))
    (hb : ∀ u v, B (pack P.dim (u,v)) = pack M.dim (u,velocity f t 0 y u v))
    (z : E (M.dim+1)) (hz : tick M.dim z = 0) :
    ∃ u v, tick P.dim u = tick P.dim v ∧ A u - B v = z := by
  obtain ⟨s,v,w,hw⟩ := hp ht hi hn he (headL M.dim z)
  refine ⟨pack _ (s,v), pack _ (s,w), by simp, ?_⟩
  rw [ha,hb,← map_sub,Prod.mk_sub_mk,sub_self,hw,pack_zero hz]

theorem rankInterior (hr : RankTest f) (ht : t ∈ cube true) (hi : t ∉ frontier (cube true))
    (A : E (P.dim+1) →L[ℝ] E (M.dim+1))
    (B : E (P.dim+1) →L[ℝ] E (P.dim+1) →L[ℝ] E (M.dim+1))
    (ha : ∀ v, A (pack P.dim (0,v)) = pack M.dim (0,spatial f t 0 x v))
    (hb : ∀ u v, B (pack P.dim u) (pack P.dim (0,v)) =
      pack M.dim (0,mixed f t x u v))
    (v : E (P.dim+1)) (hne : v ≠ 0) (h0 : tick P.dim v = 0) (hv : A v = 0) :
    (∀ w, tick P.dim w = 0 → A w = 0 → ∃ a : ℝ, a • v = w) ∧
    ∀ z, tick M.dim z = 0 → ∃ u w, B u v + A w = z := by
  have ker (w) (h : tick P.dim w = 0) (k : A w = 0) :
      spatial f t 0 x (headL P.dim w) = 0 := by
    have eq := ha (headL P.dim w)
    rw [pack_zero h,k] at eq
    exact (head_pack _).symm.trans (by rw [← eq,map_zero])
  have nv : headL P.dim v ≠ 0 := fun e => hne (coords_ext (by rw [h0,map_zero])
    (by rw [e,map_zero]))
  obtain ⟨span,onto⟩ := hr ht hi x _ nv (ker v h0 hv)
  constructor
  · intro w hw kw
    obtain ⟨a,ea⟩ := span _ (ker w hw kw)
    exact ⟨a,coords_ext (by rw [map_smul,h0,smul_zero,hw]) (by rw [map_smul,ea])⟩
  intro z hz
  obtain ⟨u,w,eq⟩ := onto (headL M.dim z)
  refine ⟨pack _ u,pack _ (0,w),?_⟩
  rw [← pack_zero h0,hb,ha,← map_add,Prod.mk_add_mk,zero_add,eq,pack_zero hz]

end Interior

section Charts
open JetSpec (MapsAt velocity spatial cube Admissible)
variable {P M : Space} {f : MapsAt (fun _ : Fin 1 => P) M true}
  {t : T} {x : P}

def localMap (f : MapsAt (fun _ : Fin 1 => P) M true) (t : T) (x : P)
    (p : T × E P.dim) :=
  extChartAt M.model (f 0 (t,x)) (f 0 (p.1,(extChartAt P.model x).symm p.2))

theorem localVelocity (hf : Admissible f) (ht : cube true ∈ 𝓝 t)
    (hx : P.model.IsInteriorPoint x) (u : T) (v : E P.dim) :
    fderiv ℝ (localMap f t x) (t,extChartAt P.model x x) (u,v) =
    velocity f t 0 x u v := by
  let I := 𝓘(ℝ,T).prod P.model
  have df : MDifferentiableAt I M.model (f 0) (t,x) :=
    ((hf 0).1.contMDiffAt (prod_mem_nhds ht univ_mem)).mdifferentiableAt (by simp)
  have hr : range I ∈ 𝓝 (extChartAt I (t,x) (t,x)) := by
    rw [ModelWithCorners.range_prod,ModelWithCorners.Boundaryless.range_eq_univ]
    exact prod_mem_nhds univ_mem (range_mem_nhds_isInteriorPoint hx)
  have e := df.mfderiv_abuse
  rw [fderivWithin_of_mem_nhds hr] at e
  unfold velocity
  rw [mfderivWithin_of_mem_nhds ht]
  have eq := mfderiv_prod_eq_add_comp df
  rw [e] at eq
  exact DFunLike.congr_fun eq (u,v)

variable {F : E (P.dim+1) → E (M.dim+1)}
local notation "ctr" => (t,extChartAt P.model x x)

theorem chartVelocity (hf : Admissible f) (ht : cube true ∈ 𝓝 t)
    (hx : P.model.IsInteriorPoint x)
    (dF : ContDiffAt ℝ ∞ F (pack _ ctr))
    (eg : localMap f t x =ᶠ[𝓝 ctr] headL _ ∘ F ∘ pack _)
    (et : tick _ ∘ F =ᶠ[𝓝 (pack _ ctr)] tick _)
    (u : T) (v : E P.dim) :
    fderiv ℝ F (pack _ ctr) (pack _ (u,v)) = pack _ (u,velocity f t 0 x u v) := by
  have d := dF.differentiableAt (by simp)
  have e := et.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (tick _).differentiableAt d,(tick _).fderiv,(tick _).fderiv] at e
  apply coords_ext
  · exact (DFunLike.congr_fun e _).trans (by rw [tick_pack,tick_pack])
  · rw [head_pack,← localVelocity hf ht hx,eg.fderiv_eq,
      fderiv_comp _ (headL _).differentiableAt (d.comp _ (pack _).differentiableAt),
      (headL _).fderiv,fderiv_comp _ d (pack _).differentiableAt,(pack _).fderiv]
    rfl

theorem chartMixed (ht : cube true ∈ 𝓝 t)
    (hx : P.model.IsInteriorPoint x)
    (dF : ContDiffAt ℝ ∞ F (pack _ ctr))
    (eg : localMap f t x =ᶠ[𝓝 ctr] headL _ ∘ F ∘ pack _)
    (et : tick _ ∘ F =ᶠ[𝓝 (pack _ ctr)] tick _)
    (u : T × E P.dim) (v : E P.dim) :
    fderiv ℝ (fderiv ℝ F) (pack _ ctr) (pack _ u) (pack _ (0,v)) =
      pack _ (0,mixed f t x u v) := by
  apply coords_ext
  · rw [second_tick dF et,tick_pack]; rfl
  · rw [head_pack]
    exact (mixedProjection (pack _) (headL _) F (localMap f t x) ctr _ _
      ht (range_mem_nhds_isInteriorPoint hx) dF eg u v).symm
end Charts

open OddTrackCylinderSpec OddTrackCylinder TOP05.Collars FramedSumSpec
open JetSpec (MapsAt cube Admissible)
section Cylinder
variable {P M : Space} (h : Patch (id : P → P))
  (k : Patch (Subtype.val : Inside M → M))
  {f : MapsAt (fun _ : Fin 1 => P) M true}

def instant (t : unitInterval) : T := fun _ => t.val
theorem instant_mem (t : unitInterval) : instant t ∈ cube true :=
  ⟨fun _ => t.property.1,fun _ => t.property.2⟩

theorem instant_interior {t : unitInterval} (ht : ¬(t = 0 ∨ t = 1)) :
    cube true ∈ 𝓝 (instant t) := by
  have h0 : 0 < t.val := lt_of_le_of_ne t.property.1 (fun e => ht (.inl (Subtype.ext e.symm)))
  have h1 : t.val < 1 := lt_of_le_of_ne t.property.2 (fun e => ht (.inr (Subtype.ext e)))
  have ho : ∀ᶠ u : T in 𝓝 (instant t), u (0 : Fin 1) ∈ Ioo (0 : ℝ) 1 :=
    (continuous_apply (0 : Fin 1)).continuousAt.eventually (Ioo_mem_nhds h0 h1)
  filter_upwards [ho] with u hu
  have eu (i : Fin true.toNat) : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact ⟨fun i => by rw [eu i]; exact hu.1.le,fun i => by rw [eu i]; exact hu.2.le⟩

theorem smoothTime : ContMDiff h.space.model 𝓘(ℝ,T) ∞ (instant ∘ h.tm) := by
  intro z
  let c : ℝ → T := fun s _ => clock (h.tm z) s
  have dc : ContDiff ℝ ∞ c := contDiff_pi.mpr fun _ => Patch.clock_smooth _
  have d := dc.contDiffAt.contMDiffAt.comp z
    ((lastL P.dim).contDiff.contDiffAt.contMDiffAt.comp z
      (contMDiffAt_extChartAt (M := h.space) (I := h.space.model) (x := z)))
  rw [← h.last_eq] at d
  convert d using 1
  funext w i
  change h.time w = clock (h.tm z) (clock (h.tm z) (h.time w))
  unfold clock
  split <;> simp

variable (g : unitInterval × P → Inside M)
def track : h.space → k.space := fun z : unitInterval × P => (z.1,g z)

theorem smoothTrack (hf : Admissible f)
    (eq : ∀ t x, (g (t,x)).val = f 0 (instant t,x)) :
    GEO12.Smooth h.space k.space (track h k g) := by
  have ds : GEO12.Smooth h.space M (k.sp ∘ track h k g) := by
    have d := (hf 0).1.comp_contMDiff ((smoothTime h).prodMk h.smooth_sp)
      (fun z => ⟨instant_mem _,trivial⟩)
    exact (show k.sp ∘ track h k g = _ from funext fun z => eq (h.tm z) (h.sp z)).symm ▸ d
  have cg : Continuous g := continuous_induced_rng.mpr ds.continuous
  intro z
  rw [contMDiffAt_iff_target]
  refine ⟨(continuous_fst.prodMk cg).continuousAt,?_⟩
  have a := (contMDiffAt_iff_target.mp (ds z)).2
  have b := (lastL P.dim).contDiff (n := ∞) |>.contDiffAt.contMDiffAt.comp z
    (contMDiffAt_extChartAt (M := h.space) (I := h.space.model) (x := z))
  have d := (joinTime_smooth M.dim).contDiffAt.contMDiffAt.comp z (a.prodMk_space b)
  rw [← h.last_eq] at d
  apply d.congr_of_eventuallyEq
  exact Eventually.of_forall (fun w => k.ext _ _)

abbrev DT (z : h.space) : E (P.dim+1) →L[ℝ] E (M.dim+1) :=
  mfderiv h.space.model k.space.model (track h k g) z

theorem clockTrack (ds : GEO12.Smooth h.space k.space (track h k g))
    (z : h.space) (v : E (P.dim+1)) :
    tick _ (DT h k g z v) = tick _ v := by
  have eq : (lastL M.dim ∘ extChartAt k.space.model (track h k g z)) ∘ track h k g =
      lastL P.dim ∘ extChartAt h.space.model z := by
    rw [← k.last_eq,← h.last_eq]; rfl
  have aux {N : Space} (x : N) (L : E N.dim →L[ℝ] ℝ) :
      MDifferentiableAt N.model 𝓘(ℝ,ℝ) (L ∘ extChartAt N.model x) x ∧
      mfderiv N.model 𝓘(ℝ,ℝ) (L ∘ extChartAt N.model x) x = L := by
    have d := (contMDiffAt_extChartAt (I := N.model) (x := x) (n := ∞)).mdifferentiableAt (by simp)
    refine ⟨L.differentiableAt.mdifferentiableAt.comp x d,?_⟩
    rw [mfderiv_comp _ L.differentiableAt.mdifferentiableAt d,
      mfderiv_extChartAt_self,mfderiv_eq_fderiv,L.fderiv]
    rfl
  have e := mfderiv_comp z (aux (N := k.space) (track h k g z) (lastL M.dim)).1
    ((ds z).mdifferentiableAt (by simp))
  erw [eq,(aux (N := h.space) z _).2,(aux (N := k.space) _ _).2] at e
  exact DFunLike.congr_fun e.symm v

def vert (n : ℕ) : E n →L[ℝ] E (n+1) :=
  (pack n).comp (ContinuousLinearMap.inr ℝ T (E n))

def atTime (t : unitInterval) : P → h.space := fun y => (t,y)

theorem sliceD (t : unitInterval) (x : P) :
    ContMDiffAt P.model h.space.model ∞ (atTime h t) x ∧
      ∀ v, mfderiv P.model h.space.model (atTime h t) x v = vert P.dim v := by
  have e : (extChartAt (M := h.space) h.space.model (t,x)) ∘ (atTime h t) =
      fun y => vert P.dim (extChartAt P.model x y) +
        pack P.dim ((fun _ => clock t t.val),0) := by
    funext y
    simp only [Function.comp_apply,atTime,h.ext]
    apply coords_ext <;> simp [vert,ContinuousLinearMap.inr_apply,headL,tick,joinTime,
      ContinuousLinearMap.comp_apply]
  have dc : ContinuousAt (atTime h t) x := continuousAt_const.prodMk continuousAt_id
  have ds : ContMDiffAt P.model h.space.model ∞ (atTime h t) x := by
    rw [contMDiffAt_iff_target]
    refine ⟨dc,?_⟩
    erw [e]
    exact ((vert _).contDiff.contDiffAt.contMDiffAt.comp _ contMDiffAt_extChartAt).add
      contMDiffAt_const
  refine ⟨ds,fun v => ?_⟩
  have d := (contMDiffAt_extChartAt (M := h.space) (I := h.space.model) (x := atTime h t x)
    (n := ∞)).mdifferentiableAt (by simp)
  have H := mfderiv_comp x d (ds.mdifferentiableAt (by simp))
  erw [e,mfderiv_extChartAt_self,ContinuousLinearMap.id_comp] at H
  have dx := (contMDiffAt_extChartAt (I := P.model) (x := x) (n := ∞)).mdifferentiableAt (by simp)
  erw [mfderiv_add ((vert _).differentiableAt.mdifferentiableAt.comp _ dx)
    mdifferentiableAt_const,mfderiv_const,add_zero,mfderiv_comp _
      (vert _).differentiableAt.mdifferentiableAt dx,mfderiv_extChartAt_self,
      mfderiv_eq_fderiv,ContinuousLinearMap.fderiv] at H
  exact DFunLike.congr_fun H.symm _

theorem verticalTrack (ds : GEO12.Smooth h.space k.space (track h k g))
    (t : unitInterval) (x : P) (v : E P.dim) :
    DT h k g (t,x) (vert P.dim v) =
      vert M.dim (mfderiv P.model M.model (fun y => (g (t,y)).val) x v) := by
  apply coords_ext
  · rw [clockTrack h k g ds]
    simp [vert]
  have de := ((sliceD h t x).1).mdifferentiableAt (by simp)
  have df := (ds (atTime h t x)).mdifferentiableAt (by simp)
  have dk := (k.smooth_sp (track h k g (atTime h t x))).mdifferentiableAt (by simp)
  have e := mfderiv_comp x dk (df.comp x de)
  rw [mfderiv_comp x df de] at e
  have a := DFunLike.congr_fun e v
  erw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,k.Dsp,ContinuousLinearMap.comp_apply,(sliceD h t x).2] at a
  rw [show ∀ w, headL M.dim (vert M.dim w) = w from fun w => head_pack (0,w)]
  exact a.symm

abbrev rep (z : h.space) : E (P.dim+1) → E (M.dim+1) :=
  writtenInExtChartAt h.space.model k.space.model z (track h k g)

/-- Compare germs in the fixed preferred charts. The first projection recovers the local spatial map and the last coordinate is unchanged. -/
theorem interiorCharts (ds : GEO12.Smooth h.space k.space (track h k g))
    (eq : ∀ t x, (g (t,x)).val = f 0 (instant t,x))
    (t : unitInterval) (x : P) (hi : ¬(t = 0 ∨ t = 1)) :
    let p := (instant t,extChartAt P.model x x)
    let F := rep h k g (t,x)
    ContDiffAt ℝ ∞ F (pack _ p) ∧
    fderiv ℝ F (pack _ p) = DT h k g (t,x) ∧
    localMap f (instant t) x =ᶠ[𝓝 p] headL _ ∘ F ∘ pack _ ∧
    tick _ ∘ F =ᶠ[𝓝 (pack _ p)] tick _ := by
  intro p F
  let z := atTime h t x
  let e := extChartAt h.space.model z
  have hz : h.space.model.IsInteriorPoint z :=
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).mpr
      (fun b => hi ((h.boundary (t,x)).mp b))
  have ht : t ≠ 1 := fun a => hi (.inr a)
  have cv (s : unitInterval) (y : P) :
      e (atTime h s y) = pack _ (instant s,extChartAt P.model x y) := by
    change extChartAt (M := h.space) h.space.model (t,x) (s,y) = _
    rw [h.ext]
    funext i
    cases i using Fin.lastCases <;> simp [joinTime,clock,ht,instant]
  have ce : e z = pack _ p := cv t x
  have hn : e.target ∈ 𝓝 (pack _ p) := ce ▸
    mem_interior_iff_mem_nhds.mp (ModelWithCorners.isInteriorPoint_iff.mp hz)
  have hr := range_mem_nhds_isInteriorPoint hz
  have dd := ((ds z).mdifferentiableAt (by simp)).mfderiv_abuse
  rw [fderivWithin_of_mem_nhds hr] at dd
  refine ⟨ce ▸ (contMDiffAt_iff.mp (ds z)).2.contDiffAt hr,ce ▸ dd.symm,?_,?_⟩
  · have ec : Tendsto (e.symm ∘ pack P.dim) (𝓝 p) (𝓝 z) := by
      have cv' : ContinuousAt e.symm (pack _ p) := ce ▸ continuousAt_extChartAt_symm z
      have a := cv'.tendsto.comp (pack P.dim).continuous.continuousAt.tendsto
      rw [← ce,e.left_inv (mem_extChartAt_source z)] at a
      exact a
    have ep : Tendsto (h.sp ∘ e.symm ∘ pack P.dim) (𝓝 p) (𝓝 x) :=
      h.smooth_sp.continuous.continuousAt.tendsto.comp ec
    filter_upwards [(pack P.dim).continuous.continuousAt.preimage_mem_nhds hn,
      ep.eventually (extChartAt_source_mem_nhds (I := P.model) x)] with q hq hu
    obtain ⟨s,y,ey⟩ : ∃ s y, e.symm (pack _ q) = atTime h s y :=
      ⟨(e.symm (pack _ q)).1,(e.symm (pack _ q)).2,rfl⟩
    have a := e.right_inv hq
    rw [ey,cv] at a
    have es : instant s = q.1 := by
      funext i
      rw [show i = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) _ _]
      have b := congrArg (tick _) a
      rw [tick_pack,tick_pack] at b
      exact b
    have ey' : (extChartAt P.model x).symm q.2 = y := by
      have b := congrArg (headL _) a
      rw [head_pack,head_pack] at b
      change h.sp (e.symm (pack _ q)) ∈ (extChartAt P.model x).source at hu
      rw [ey] at hu
      rw [← b]
      exact (extChartAt P.model x).left_inv hu
    change localMap f (instant t) x q = headL _ (extChartAt (M := k.space) k.space.model
      (t,g (t,x)) (track h k g (e.symm (pack _ q))))
    rw [ey]
    erw [k.ext]
    unfold localMap
    rw [ey',← es]
    funext i
    simp [headL,joinTime,track,atTime,eq]
  · filter_upwards [hn] with q hq
    obtain ⟨s,y,he⟩ : ∃ s y, e.symm q = atTime h s y :=
      ⟨(e.symm q).1,(e.symm q).2,rfl⟩
    have a := e.right_inv hq
    rw [he,cv] at a
    change tick _ (extChartAt (M := k.space) k.space.model (t,g (t,x))
      (track h k g (e.symm q))) = tick _ q
    rw [he]
    erw [k.ext]
    rw [← a,tick_pack]
    simp [tick,joinTime,clock,ht,instant,track,atTime]

def hor (n : ℕ) : E (n+1) →L[ℝ] E (n+1) :=
  ContinuousLinearMap.id ℝ _ - (vert n).comp (headL n)

@[simp] theorem tick_vert (v : E n) : tick n (vert n v) = 0 := tick_pack (0,v)
@[simp] theorem head_vert (v : E n) : headL n (vert n v) = v := head_pack (0,v)
@[simp] theorem tick_hor (v : E (n+1)) : tick n (hor n v) = tick n v := by simp [hor]
@[simp] theorem head_hor (v : E (n+1)) : headL n (hor n v) = 0 := by simp [hor]

theorem hor_cont : Continuous (fun z : TB h.space =>
    (⟨z.1,hor P.dim z.2⟩ : TB h.space)) := by
  have c := (h.continuous_iff id).mp continuous_id
  apply (h.continuous_iff _).mpr
  refine ⟨c.1,?_,?_⟩
  · apply c.2.1.congr
    intro z
    exact congrArg (speed (h.tm z.1)) (tick_hor _).symm
  · have cc : Continuous (fun z : TB h.space => h.sp z.1) :=
      h.smooth_sp.continuous.comp (FiberBundle.continuous_proj _ _)
    have cz : Continuous (fun x : P => (⟨x,0⟩ : TB P)) := Bundle.Trivialization.continuous_zeroSection ℝ
    apply (cz.comp cc).congr
    intro z
    exact congrArg (fun v : E P.dim => (⟨h.sp z.1,v⟩ : TB P)) (head_hor _).symm

/-- On the horizontal line keep the derivative of the movie, including spatial motion in time. Insert the given monomorphism on vertical vectors. -/
theorem extendTrack (ds : GEO12.Smooth h.space k.space (track h k g))
    (L : ∀ (t : unitInterval) (x : P), Tangent P x →L[ℝ] Tangent M (g (t,x)).val)
    (hi : ∀ t x, Function.Injective (L t x))
    (hc : Continuous (fun z : unitInterval × TB P =>
      (⟨(g (z.1,z.2.1)).val,L z.1 z.2.1 z.2.2⟩ : TB M)))
    (he : ∀ t, t = 0 ∨ t = 1 → ∀ x, L t x =
      mfderiv P.model M.model (fun y => (g (t,y)).val) x) :
    ∃ A : ∀ z : h.space, Tangent h.space z →L[ℝ] Tangent k.space (track h k g z),
      (∀ z, Function.Injective (A z)) ∧
      Continuous (fun z : TB h.space => (⟨track h k g z.1,A z.1 z.2⟩ : TB k.space)) ∧
      ∀ z ∈ h.space.model.boundary h.space, A z = DT h k g z := by
  let B : ∀ z : h.space, Tangent h.space z →L[ℝ] Tangent k.space (track h k g z) :=
    fun z => (vert M.dim).comp ((L (h.tm z) (h.sp z)).comp (headL P.dim))
  let H : ∀ z : h.space, Tangent h.space z →L[ℝ] Tangent k.space (track h k g z) := fun z => (DT h k g z).comp (hor P.dim)
  have cb : Continuous (fun z : TB h.space => (⟨track h k g z.1,B z.1 z.2⟩ : TB k.space)) := by
    have c := (h.continuous_iff id).mp continuous_id
    apply (k.continuous_iff _).mpr
    refine ⟨c.1,?_,?_⟩
    · apply (continuous_const (y := (0 : ℝ))).congr
      intro z
      change 0 = speed _ (tick _ (vert _ _))
      rw [tick_vert]
      unfold speed
      split <;> simp
    · apply (hc.comp (c.1.prodMk c.2.2)).congr
      intro z
      exact congrArg (fun v : E M.dim => (⟨(g z.1).val,v⟩ : TB M))
        (head_vert (L (h.tm z.1) (h.sp z.1) (headL P.dim z.2))).symm
  refine ⟨fun z => H z + B z,?_,?_,?_⟩
  · intro z
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    change DT h k g z (hor _ v) + vert _ (L (h.tm z) (h.sp z) (headL _ v)) = 0 at hv
    have et := congrArg (tick M.dim) hv
    rw [map_add,clockTrack h k g ds,tick_hor,tick_vert,add_zero,map_zero] at et
    have eh : hor P.dim v = 0 := coords_ext (by rw [tick_hor,et,map_zero]) (by rw [head_hor,map_zero])
    rw [eh,map_zero,zero_add] at hv
    have ev := congrArg (headL M.dim) hv
    rw [head_vert,map_zero] at ev
    exact coords_ext (by rw [et,map_zero]) (by rw [map_zero]; exact hi _ _ (ev.trans (map_zero _).symm))
  · have ch : Continuous (fun z : TB h.space => (⟨track h k g z.1,H z.1 z.2⟩ : TB k.space)) :=
      (ds.continuous_tangentMap (by simp)).comp (hor_cont h)
    rw [continuous_iff_continuousAt] at ch cb ⊢
    intro z
    have h₁ := ch z
    have h₂ := cb z
    rw [FiberBundle.continuousAt_totalSpace] at h₁ h₂ ⊢
    refine ⟨h₁.1,(h₁.2.add h₂.2).congr ?_⟩
    let e := trivializationAt (E k.space.dim) (Tangent k.space) (track h k g z.1)
    have em : track h k g z.1 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
    filter_upwards [h₁.1.preimage_mem_nhds (e.open_baseSet.mem_nhds em)] with y hy
    exact ((e.linear ℝ (show track h k g y.1 ∈ e.baseSet from hy)).map_add
      (H y.1 y.2) (B y.1 y.2)).symm
  · rintro ⟨t,x⟩ hz
    apply ContinuousLinearMap.ext
    intro v
    change DT h k g (t,x) (@id (E (P.dim+1)) v - vert P.dim (headL P.dim v)) +
      vert M.dim (L t x (headL P.dim v)) = DT h k g (t,x) v
    rw [map_sub,verticalTrack h k g ds,he _ ((h.boundary _).mp hz),sub_add_cancel]
    rfl
end Cylinder
open OddTrackCylinderSpec OddTrackCylinder TOP05.Collars FramedSumSpec
open JetSpec (MapsAt cube Admissible)
open DoubleTraceSpec P202Specs.Topology JointTopology.Homotopy.HCover.Spec
open OddCoreUniquenessSpec

section Faces
variable {Q B P M : Space}
/-- Recover the derivative on an open summand from the two preferred chart equations. The dimension casts keep the original sphere coordinates. -/
theorem faceDeriv {i : P → Q} (hi : Topology.IsOpenEmbedding i)
    (e : Q.dim = P.dim) (a : B.dim = M.dim)
    (ci : ∀ x y, extChartAt Q.model (i x) (i y) =
      reindex e.symm (extChartAt P.model x y))
    {G : Q → B} {u : P → M} (du : GEO12.Immersion P M u)
    (cg : Continuous (G ∘ i))
    (co : ∀ x y, extChartAt B.model (G (i x)) (G (i y)) =
      reindex a.symm (extChartAt M.model (u x) (u y))) (x : P) :
    ContMDiffAt Q.model B.model ∞ G (i x) ∧
      Function.Injective (mfderiv Q.model B.model G (i x)) ∧
      ∀ v, mfderiv Q.model B.model G (i x) v =
        castL a.symm (mfderiv P.model M.model u x (castL e v)) := by
  let : Nonempty P := ⟨x⟩
  let r := Function.invFun i
  have hr : ∀ y, r (i y) = y := Function.leftInverse_invFun hi.injective
  obtain ⟨dr,er⟩ := sideD (Q := Q) (p := r) hi continuous_id e ci (good_id P) hr x
  have re (v) : mfderiv Q.model P.model r (i x) v = castL e v := by
    have b := er v
    unfold OddTrackCylinder.D at b
    rw [mfderiv_id] at b
    exact b
  have dc : ContinuousAt G (i x) := by
    rw [ContinuousAt,← hi.map_nhds_eq,tendsto_map'_iff]
    exact cg.continuousAt
  let L := (castL a.symm).toContinuousLinearMap
  have eg : extChartAt B.model (G (i x)) ∘ G =ᶠ[𝓝 (i x)]
      L ∘ extChartAt M.model (u x) ∘ u ∘ r := by
    rw [← hi.map_nhds_eq]
    apply eventually_map.mpr
    apply Eventually.of_forall
    intro y
    simp only [Function.comp_apply,hr,co]
    exact (show ∀ {n m} (d : n = m) (v : E n), reindex d v = castL d v by
      intro n m d; subst m; intro; rfl) a.symm _
  have dx := (du.1 x).comp_of_eq dr (hr x)
  have dm := contMDiffAt_extChartAt (I := M.model) (n := ∞) (x := u x)
  have dz := dm.comp_of_eq dx (congrArg u (hr x))
  have dg := contMDiffAt_iff_target.mpr
    ⟨dc,(L.contDiff.contDiffAt.contMDiffAt.comp _ dz).congr_of_eventuallyEq eg⟩
  have der (v) : mfderiv Q.model B.model G (i x) v =
      castL a.symm (mfderiv P.model M.model u x (castL e v)) := by
    have d := mfderiv_comp (i x) (g := extChartAt B.model (G (i x)))
      ((contMDiffAt_extChartAt (n := ∞)).mdifferentiableAt (by simp))
      (dg.mdifferentiableAt (by simp))
    rw [eg.mfderiv_eq,mfderiv_extChartAt_self,ContinuousLinearMap.id_comp,
      mfderiv_comp _ L.differentiableAt.mdifferentiableAt (dz.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv,L.fderiv,mfderiv_comp_of_eq (dm.mdifferentiableAt (by simp))
        (dx.mdifferentiableAt (by simp)) (congrArg u (hr x)),
      mfderiv_comp_of_eq ((du.1 x).mdifferentiableAt (by simp))
        (dr.mdifferentiableAt (by simp)) (hr x)] at d
    rw [← d]
    change L (mfderiv M.model 𝓘(ℝ,E M.dim) (extChartAt M.model (u x)) ((u ∘ r) (i x))
      (mfderiv P.model M.model u (r (i x)) (mfderiv Q.model P.model r (i x) v))) = _
    rw [re]
    have aux (w : P) (hw : w = x) :
        L (mfderiv M.model 𝓘(ℝ,E M.dim) (extChartAt M.model (u x)) (u w)
        (mfderiv P.model M.model u w (castL e v))) =
          castL a.symm (mfderiv P.model M.model u x (castL e v)) := by
      subst w
      rw [mfderiv_extChartAt_self]
      rfl
    exact aux _ (hr x)
  refine ⟨dg,?_,der⟩
  intro v w eq
  rw [der,der] at eq
  exact (castL e).injective (du.2 x ((castL a.symm).injective eq))
end Faces

abbrev Src (P P' : Space) := Setup (id : P → P) (id : P' → P')
abbrev Tgt (M : Space) := Setup (Subtype.val : Inside M → M) (Subtype.val : Inside M → M)

structure Movie (P P' M : Space) where
  s : Src P P'
  r : Tgt M
  g : unitInterval × P → Inside M
  G : s.Q → r.Q
  ds : GEO12.Smooth s.Z r.Z (track s.h r.h g)
  edge : ∀ z, track s.h r.h g (s.enter z) = r.enter (G z)
  imm : GEO12.Immersion s.Q r.Q G
  dim : P.dim + P.dim = M.dim
  odd : Odd P.dim
  S : Sphere P
  o : GEO12.Orientation M

namespace Movie
variable {P P' M : Space} (m : Movie P P' M)

abbrev F := track m.s.h m.r.h m.g

theorem neat (z : m.s.Z) (v : Tangent m.s.Z z) (hv : Outward m.s.Z z v) :
    Outward m.r.Z (m.F z) (mfderiv m.s.Z.model m.r.Z.model m.F z v) := by
  obtain ⟨hb,i,hi,hn⟩ := hv
  have e : i = Fin.last P.dim := Fin.ext (Nat.succ.inj hi)
  subst i
  refine ⟨(m.r.h.boundary _).mpr ((m.s.h.boundary _).mp hb),Fin.last M.dim,rfl,?_⟩
  exact (clockTrack m.s.h m.r.h m.g m.ds z v).trans_lt hn

variable {b : m.r.Z} (U : C(m.s.Z,Total b)) (hu : ∀ x, down (U x) = m.F x)
include hu in
def data : Data where
  X := m.s.Z
  M := m.r.Z
  P := m.s.Q
  B := m.r.Q
  j := m.s.mark
  l := m.r.mark
  full := m.s.full
  dim := m.dim
  large := m.S.pos
  odd := m.odd
  compact := by
    have : CompactSpace P := m.S.closed.1
    exact inferInstanceAs (CompactSpace (unitInterval × P))
  sx := m.s.h.orientation m.S.u
  sm := m.r.h.orientation m.o
  sp := m.s.edgeOri m.S.u
  sb := m.r.edgeOri m.o
  sourceOri := m.s.induced _
  targetOri := m.r.induced _
  b := b
  lift := U
  f := m.F
  covers := hu
  smooth := m.ds
  inside := by
    intro z hz
    apply (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).mpr
    intro hb
    exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).mp hz
      ((m.s.h.boundary z).mpr ((m.r.h.boundary _).mp hb))
  g := m.G
  edge := m.edge
  immersion := m.imm
  neat := m.neat

local notation "d" => m.data U hu
local notation "A" => DT m.s.h m.r.h m.g

theorem edgeD (x : m.s.Q) (v : E P.dim) :
    headL M.dim (A (m.s.enter x) (OddTrackCylinder.D m.s.Q m.s.Z m.s.enter x v)) =
      OddTrackCylinder.D m.r.Q M m.r.p (m.G x) (OddTrackCylinder.D m.s.Q m.r.Q m.G x v) := by
  have e := mfderiv_comp x ((m.ds _).mdifferentiableAt (by simp))
    ((m.s.enter_smooth x).mdifferentiableAt (by simp))
  rw [show track m.s.h m.r.h m.g ∘ m.s.enter = m.r.enter ∘ m.G from funext m.edge,
    mfderiv_comp _ ((m.r.enter_smooth _).mdifferentiableAt (by simp))
      ((m.imm.1 x).mdifferentiableAt (by simp))] at e
  exact (congrArg (headL M.dim) (DFunLike.congr_fun e.symm v)).trans (m.r.horizontal _ _)

/-- Solve in boundary coordinates and push both velocities into the cylinder via the marking. The last coordinate of both velocities vanishes. -/
theorem boundaryPair (edge : ∀ p ∈ ends d, (block (d).dim (DG d p.1) (DG d p.2)).det ≠ 0)
    (x y : m.s.Z) (hx : x ∈ m.s.Z.model.boundary m.s.Z)
    (hy : y ∈ m.s.Z.model.boundary m.s.Z) (hn : x ≠ y) (he : m.F x = m.F y)
    (w : E (M.dim+1)) (hw : tick M.dim w = 0) :
    ∃ u v, tick P.dim u = tick P.dim v ∧ A x u - A y v = w := by
  rw [← m.s.full] at hx hy
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  have eq : m.G a = m.G b := m.r.enter_emb.injective
    ((m.edge a).symm.trans (he.trans (m.edge b)))
  have hit : (a,b) ∈ ends d := ⟨fun e => hn (congrArg m.s.enter e),eq⟩
  obtain ⟨z,hz⟩ := (m.r.gp.bij (m.G a)).2 (headL M.dim w)
  obtain ⟨⟨u,v⟩,e⟩ := (Intersections.diffLinear_bijective (d).dim _ _ (edge _ hit)).2 z
  let J := OddTrackCylinder.D m.s.Q m.s.Z m.s.enter
  have e1 : tick P.dim (J a u) = 0 := m.s.vertical _ _
  have e2 : tick P.dim (J b v) = 0 := m.s.vertical _ _
  refine ⟨J a u,J b v,e1.trans e2.symm,coords_ext ?_ ?_⟩
  · rw [map_sub,clockTrack _ _ _ m.ds,clockTrack _ _ _ m.ds,e1,e2,sub_zero,hw]
  · change OddTrackCylinder.D m.s.Q m.r.Q m.G a u - OddTrackCylinder.D m.s.Q m.r.Q m.G b v = z at e
    rw [map_sub,m.edgeD,m.edgeD,← eq,← map_sub,e]
    exact hz

theorem generic {f : MapsAt (fun _ : Fin 1 => P) M true} (hf : Admissible f)
    (eq : ∀ t x, (m.g (t,x)).val = f 0 (instant t,x))
    (hp : PairTest f) (hr : RankTest f) (ex : DoubleTraceSpec.Extends d)
    (edge : ∀ p ∈ ends d, (block (d).dim (DG d p.1) (DG d p.2)).det ≠ 0) :
    Generic d := by
  refine DoubleTrace.genericOfSpatial d ex (fun _ => tick P.dim) (fun _ => tick M.dim)
    (fun _ => ⟨pack P.dim ((fun _ => 1),0),tick_pack _⟩)
    (clockTrack _ _ _ m.ds) edge ?_ ?_
  · rintro ⟨⟨t,x⟩,⟨s,y⟩⟩ ⟨hn,he⟩ w hw
    change m.F (t,x) = m.F (s,y) at he
    obtain rfl : t = s := congrArg (fun z : unitInterval × Inside M => z.1) he
    by_cases ht : t = 0 ∨ t = 1
    · exact m.boundaryPair U hu edge _ _ ((m.s.h.boundary _).mpr ht)
        ((m.s.h.boundary _).mpr ht) hn he w hw
    have ti := instant_interior ht
    have hxy : f 0 (instant t,x) = f 0 (instant t,y) := by
      rw [← eq,← eq]
      exact congrArg (fun z : unitInterval × Inside M => z.2.val) he
    have vel (a : P) (u : T) (v : E P.dim) :
        A (t,a) (pack _ (u,v)) = pack _ (u,JetSpec.velocity f (instant t) 0 a u v) := by
      obtain ⟨df,da,eg,et⟩ := interiorCharts _ _ _ m.ds eq t a ht
      rw [← da]
      exact chartVelocity hf ti (m.s.h.inside a) df eg et u v
    exact pairInterior hp (instant_mem t) (fun h => h.2 (mem_interior_iff_mem_nhds.mpr ti))
      (fun e : x = y => hn (Prod.ext rfl e)) hxy _ _ (vel x) (vel y) w hw
  · rintro ⟨t,x⟩ v hn hv hk
    have ht : ¬(t = 0 ∨ t = 1) := by
      intro h
      obtain ⟨L,inj,_,agree⟩ := ex
      have inj' := inj (t,x)
      rw [agree _ ((m.s.h.boundary _).mpr h)] at inj'
      exact hn (inj' (hk.trans (map_zero _).symm))
    have ti := instant_interior ht
    obtain ⟨df,da,eg,et⟩ := interiorCharts _ _ _ m.ds eq t x ht
    let p := (instant t,extChartAt P.model x x)
    have ec : extChartAt (M := m.s.Z) m.s.Z.model (t,x) (t,x) = pack _ p := by
      erw [m.s.h.ext]
      funext i
      cases i using Fin.lastCases <;> simp [joinTime,clock,show t ≠ 1 from fun e => ht (.inr e),p,instant]
    have sec : DoubleTrace.second d (t,x) =
        fderiv ℝ (fderiv ℝ (rep m.s.h m.r.h m.g (t,x))) (pack _ p) := by
      rw [← ec]; rfl
    refine rankInterior (x := x) hr (instant_mem t)
      (fun h => h.2 (mem_interior_iff_mem_nhds.mpr ti))
      (A (t,x)) (DoubleTrace.second d (t,x)) ?_ ?_ v hn hv hk
    · intro w
      erw [← da,chartVelocity hf ti (m.s.h.inside x) df eg et]
      unfold JetSpec.velocity
      erw [map_zero]
      simp
    · rw [sec]
      exact chartMixed ti (m.s.h.inside x) df eg et
end Movie

section Boundary
variable {P P' M : Space} (s : Src P P') (r : Tgt M)
  (a : P → Inside M) (b : P' → Inside M)

def endsMap : s.Q → r.Q := Sum.map a b

theorem leftD (ha : GEO12.Immersion P M (Subtype.val ∘ a)) (x : P) :
    ContMDiffAt s.Q.model r.Q.model ∞ (endsMap s r a b) (.inl x) ∧
      Function.Injective (mfderiv s.Q.model r.Q.model (endsMap s r a b) (.inl x)) ∧
      ∀ v, mfderiv s.Q.model r.Q.model (endsMap s r a b) (.inl x) v =
        mfderiv P.model M.model (Subtype.val ∘ a) x v := by
  have c : Continuous a := continuous_induced_rng.mpr ha.1.continuous
  exact faceDeriv (M := M) (Q := s.Q) (B := r.Q) (G := endsMap s r a b) (i := Sum.inl)
    .inl rfl rfl (rim_left s.h s.k s.e) ha (continuous_inl.comp c)
    (fun y z => rim_left r.h r.k r.e (a y) (a z)) x

theorem rightD (hb : GEO12.Immersion P' M (Subtype.val ∘ b)) (x : P') :
    ContMDiffAt s.Q.model r.Q.model ∞ (endsMap s r a b) (.inr x) ∧
      Function.Injective (mfderiv s.Q.model r.Q.model (endsMap s r a b) (.inr x)) ∧
      ∀ v, mfderiv s.Q.model r.Q.model (endsMap s r a b) (.inr x) v =
        mfderiv P'.model M.model (Subtype.val ∘ b) x (castL s.e v) := by
  have c : Continuous b := continuous_induced_rng.mpr hb.1.continuous
  exact faceDeriv (M := M) (Q := s.Q) (B := r.Q) (G := endsMap s r a b) (i := Sum.inr)
    .inr s.e rfl (rim_right s.h s.k s.e) hb (continuous_inr.comp c)
    (fun y z => rim_right r.h r.k r.e (b y) (b z)) x

theorem endsImm (ha : GEO12.Immersion P M (Subtype.val ∘ a))
    (hb : GEO12.Immersion P' M (Subtype.val ∘ b)) :
    GEO12.Immersion s.Q r.Q (endsMap s r a b) := by
  constructor
  · rintro (x|y)
    · exact (leftD s r a b ha x).1
    · exact (rightD s r a b hb y).1
  · rintro (x|y)
    · exact (leftD s r a b ha x).2.1
    · exact (rightD s r a b hb y).2.1

theorem sameBlock {n m : ℕ} (e : n = m) (h : n+n=M.dim) (k : m+m=M.dim)
    {A B : E n →L[ℝ] E M.dim} {C D : E m →L[ℝ] E M.dim}
    (ha : ∀ v, A v = C (castL e v)) (hb : ∀ v, B v = D (castL e v)) :
    (block h A B).det = (block k C D).det := by
  subst m
  rw [show A = C from ContinuousLinearMap.ext ha,show B = D from ContinuousLinearMap.ext hb]

end Boundary

section Main
variable {P P' M : Space}

theorem reversePositive (S : Sphere P) (S' : Sphere P') (e : P.dim = P'.dim)
    (j : P ≃ₜ P') (hj : ∀ x, S'.radial (j x) = radialTransport e (S.radial x))
    (dj : GEO12.Smooth P' P j.symm) :
    Setup.Pos j.symm e S.u S'.u := by
  have rev (y : P') : S.radial (j.symm y) = radialTransport e.symm (S'.radial y) := by
    have h := hj (j.symm y)
    rw [j.apply_symm_apply] at h
    rw [h]
    exact (show ∀ {n m} (a : n = m) (v : E (n+1)),
      v = radialTransport a.symm (radialTransport a v) by
        intro n m a; subst m; intro; rfl) e _
  intro y b hb
  exact radial_sign S' S e.symm j.symm rev dj y (std P' y) b hb

theorem idPositive (o : GEO12.Orientation M) : Setup.Pos (id : M → M) rfl o o := by
  intro y b hb
  have he : b = std M y := by
    ext i
    rw [hb,OddTrackCylinder.D,mfderiv_id]
    rfl
  rw [he]
  rfl

set_option maxHeartbeats 4500000 in
/-- Use the cylinder over the target interior. Mark the outgoing face by the original second sphere and use the given homotopy to project deck equations. -/
theorem realize : OddTrackRealizationSpec.statement := by
  intro k hk ho X cx A R cr b P P' dp dp' S S' h h' a a' e j hj dj dj' H K rim
    f hf hp hr eq L hi hc he
  let s : Src P P' := ⟨closedPatch S,closedPatch S',e,j.symm,j.symm,
    good_homeo j.symm e.symm dj' dj,fun _ => rfl⟩
  let r : Tgt R.M := ⟨openPatch R.M,openPatch R.M,rfl,Homeomorph.refl _,id,
    good_id _,fun _ => rfl⟩
  let g : unitInterval × P → Inside R.M := fun z => ⟨down (H z),by
    rw [← eq]
    exact ((hf 0).2 _ (instant_mem _)).2 _⟩
  let l : P → Inside R.M := fun x => ⟨baseMap a.lift x,a.inside ⟨x,rfl⟩⟩
  let l' : P' → Inside R.M := fun x => ⟨baseMap a'.lift x,a'.inside ⟨x,rfl⟩⟩
  have eg : ∀ t x, (g (t,x)).val = f 0 (instant t,x) := fun t x => (eq t x).symm
  have zero (x : P) : H (0,x) = a.lift x := H.apply_zero x
  have one (x : P') : H (1,j.symm x) = a'.lift x :=
    (H.apply_one _).trans (congrArg a'.lift (j.apply_symm_apply x))
  have edge : ∀ z, track s.h r.h g (s.enter z) = r.enter (endsMap s r l l' z) := by
    rintro (x|x)
    · exact Prod.ext rfl (Subtype.ext (congrArg down (zero x)))
    · exact Prod.ext rfl (Subtype.ext (congrArg down (one x)))
  let m : Movie P P' R.M := {
    s := s
    r := r
    g := g
    G := endsMap s r l l'
    ds := smoothTrack s.h r.h g hf eg
    edge := edge
    imm := endsImm s r l l' a.immersed a'.immersed
    dim := h
    odd := dp.symm ▸ ho
    S := S
    o := R.o }
  obtain ⟨c,U,φ,hu,proj⟩ := OddTrackLift.liftTrack P S s.Z r.Z R.M
    (Homeomorph.refl _) b ⟨r.h.sp,r.h.smooth_sp.continuous⟩ ⟨m.F,m.ds.continuous⟩
    ⟨H,H.continuous⟩ (fun _ => rfl)
  let d := m.data U hu
  have ex : DoubleTraceSpec.Extends d := extendTrack s.h r.h g m.ds L hi hc he
  let F : Slice d φ a (-1) := {
    i := ⟨Sum.inl,Sum.inl_injective⟩
    images := by
      intro x y
      change Sum.inl (β := Inside R.M) (l x) = Sum.inl (l y) ↔ _
      rw [Sum.inl.injEq,Subtype.ext_iff]
    project := by
      intro x y u heq
      have b0 : prepend (φ u) (H (0,y)) = H (0,x) := proj (0,x) (0,y) u heq
      rwa [zero,zero] at b0
    src := fun x => (s.incoming S.u x).1
    tgt := fun x => (r.incoming R.o (l x)).1
    det := fun x y => sameBlock (M := R.M) (n := P.dim) rfl h h
      (A := DG d (.inl x)) (B := DG d (.inl y))
      (C := derivative a.lift x) (D := derivative a.lift y)
      (leftD s r l l' a.immersed x).2.2 (leftD s r l l' a.immersed y).2.2 }
  let G : Slice d φ a' 1 := {
    i := ⟨Sum.inr,Sum.inr_injective⟩
    images := by
      intro x y
      change Sum.inr (α := Inside R.M) (l' x) = Sum.inr (l' y) ↔ _
      rw [Sum.inr.injEq,Subtype.ext_iff]
    project := by
      intro x y u heq
      have b1 : prepend (φ u) (H (1,j.symm y)) = H (1,j.symm x) :=
        proj (1,j.symm x) (1,j.symm y) u heq
      rwa [one,one] at b1
    src := fun x => (s.outgoing S.u S'.u (reversePositive S S' e j hj dj') x).1
    tgt := fun x => (r.outgoing R.o R.o (idPositive R.o) (l' x)).1
    det := fun x y => sameBlock (M := R.M) e h h'
      (A := DG d (.inr x)) (B := DG d (.inr y))
      (C := derivative a'.lift x) (D := derivative a'.lift y)
      (rightD s r l l' a'.immersed x).2.2 (rightD s r l l' a'.immersed y).2.2 }
  refine ⟨d,φ,F,G,dp,ex,?_,?_,m.generic U hu hf eg hp hr ex⟩
  · rintro (x|x)
    · exact Or.inl ⟨x,rfl⟩
    · exact Or.inr ⟨x,rfl⟩
  · intro x y
    change Sum.inl (l x) ≠ Sum.inr (l' y)
    exact Sum.inl_ne_inr
end Main
end IndexGeometry.TOP08.OddTrackRealization
