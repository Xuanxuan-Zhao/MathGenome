import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MovieSpherePatch
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MovieImmersion
import Mathlib.Geometry.Manifold.Instances.Sphere

noncomputable section
open scoped ContDiff InnerProductSpace Topology
open Set Filter Metric IndexGeometry.TOP05.BordismSpec
namespace IndexGeometry.TOP08.MovieSpherePatch
open CoreMovieSpec MovieSpherePatchSpec RelativeCore ContinuousLinearMap
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
variable {k : ℕ}
abbrev Plane (p : S k) := (ℝ ∙ p.val)ᗮ
/-- The stereographic plane and the normal coordinates of the thickened chart. -/
structure Chart (p : S k) where
  e : Plane p ≃L[ℝ] Spatial k
  n : Joint k ≃L[ℝ] N k

lemma chartExists (hk : 2 ≤ k) (p : S k) : Nonempty (Chart p) := by
  have : Fact (Module.finrank ℝ (N k) = k+1) := ⟨by simp [N,CoreSpec.E]⟩
  refine ⟨⟨ContinuousLinearEquiv.ofFinrankEq ?_,ContinuousLinearEquiv.ofFinrankEq ?_⟩⟩
  · rw [show Module.finrank ℝ (Plane p) = k from
      Submodule.finrank_orthogonal_span_singleton (MovieImmersion.radial_ne p)]
    simp [Spatial,Module.finrank_prod,CoreSpec.E]; omega
  · simp [Joint,Base,N,CoreSpec.E,Module.finrank_prod]; omega

namespace Chart
variable {p : S k} (C : Chart p)
lemma un (y : S k) : ‖y.val‖ = 1 := mem_sphere_zero_iff_norm.mp y.property

def X (z : N k) : Spatial k := C.e (stereoToFun p.val z)
def Y (x : Spatial k) : S k := stereoInvFun (un p) (C.e.symm x)
def V (x : Spatial k) := (C.Y x).val

lemma avoid (x) : C.Y x ≠ p := stereoInvFun_ne_north_pole (un p) _
lemma XY (x) : C.X (C.V x) = x := by
  unfold X V Y
  rw [stereo_right_inv,ContinuousLinearEquiv.apply_symm_apply]
lemma YX {y : S k} (hy : y ≠ p) : C.Y (C.X y.val) = y := by
  unfold X Y
  rw [ContinuousLinearEquiv.symm_apply_apply,stereo_left_inv (un p) (fun e => hy (Subtype.ext e))]
lemma smV : ContDiff ℝ ∞ C.V :=
  (contDiff_stereoInvFunAux (v := p.val)).comp
    ((Plane p).subtypeL.contDiff.comp C.e.symm.contDiff)
lemma cy : Continuous C.Y := C.smV.continuous.subtype_mk _
lemma smX {y : S k} (hy : y ≠ p) : ContDiffAt ℝ ∞ C.X y.val := by
  have h : innerSL ℝ p.val y.val ≠ 1 := fun e =>
    hy (Subtype.ext ((inner_eq_one_iff_of_norm_eq_one (un p) (un y)).mp e).symm)
  exact C.e.contDiff.contDiffAt.comp _ (contDiffOn_stereoToFun.contDiffAt
    ((innerSL ℝ p.val).continuous.continuousAt.eventually (eventually_ne_nhds h)))

def A (x : Spatial k) := fderiv ℝ C.V x
def B (y : S k) := fderiv ℝ C.X y.val
lemma BA (x u) : C.B (C.Y x) (C.A x u) = u := by
  have e := fderiv_comp x ((C.smX (C.avoid x)).differentiableAt (by simp))
    (C.smV.differentiable (by simp) x)
  rw [show C.X ∘ C.V = id from funext C.XY,fderiv_id] at e
  exact DFunLike.congr_fun e.symm u
lemma tan (x u) : inner ℝ (C.Y x).val (C.A x u) = 0 := by
  have e := fderiv_comp x ((hasStrictFDerivAt_norm_sq (C.V x)).hasFDerivAt.differentiableAt)
    (C.smV.differentiable (by simp) x)
  change fderiv ℝ ((fun z : N k => ‖z‖ ^ 2) ∘ C.V) x = _ at e
  rw [show (fun z : N k => ‖z‖ ^ 2) ∘ C.V = fun _ => 1 from
    funext fun x => by simp [V],show fderiv ℝ (fun _ : Spatial k => (1 : ℝ)) x = 0 from (hasFDerivAt_const (1 : ℝ) x).fderiv] at e
  have w := DFunLike.congr_fun e u
  simp only [comp_apply,fderiv_norm_sq_apply,zero_apply,two_smul] at w
  change (0 : ℝ) = inner ℝ (C.Y x).val (C.A x u) + inner ℝ (C.Y x).val (C.A x u) at w
  linarith

/-- On tangent vectors the derivative of the parametrization is also a right inverse. -/
lemma AB {y : S k} (hy : y ≠ p) {u : N k} (hu : inner ℝ y.val u = 0) :
    C.A (C.X y.val) (C.B y u) = u := by
  obtain ⟨x,rfl⟩ : ∃ x, C.Y x = y := ⟨_,C.YX hy⟩
  have : Fact (Module.finrank ℝ (N k) = k+1) := ⟨by simp [N,CoreSpec.E]⟩
  have dim (z : S k) : Module.finrank ℝ (Plane z) = k :=
    Submodule.finrank_orthogonal_span_singleton (MovieImmersion.radial_ne z)
  let L := (C.A x).toLinearMap.codRestrict (Plane (C.Y x)) fun v =>
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (C.tan x v)
  have inj : Function.Injective L := by
    intro v w h
    have e : C.A x v = C.A x w := congrArg Subtype.val h
    exact (show Function.LeftInverse (C.B (C.Y x)) (C.A x) from C.BA x).injective e
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (C.e.toLinearEquiv.finrank_eq.symm.trans ((dim p).trans (dim (C.Y x)).symm)) (f := L)).mp inj
  obtain ⟨v,hv⟩ := sur ⟨u,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hu⟩
  have ev : C.A x v = u := congrArg Subtype.val hv
  change C.A (C.X (C.V x)) _ = _
  rw [C.XY,← ev,C.BA]

def split (k : ℕ) : Sheet k ≃L[ℝ] Spatial k × Joint k :=
  (ContinuousLinearEquiv.prodAssoc ℝ _ _ _).symm
abbrev base (k : ℕ) := flat (axis k)
lemma sf (x : Spatial k) : split k (base k x) = (x,0) := by
  change ((x.1,x.2 * 1),x.2 • (0 : Joint k)) = _
  simp

def out (w : Sheet k) : T k := (C.V (split k w).1,C.n (split k w).2)
lemma smooth : ContDiff ℝ ∞ C.out :=
  (C.smV.comp (split k).contDiff.fst).prodMk (C.n.contDiff.comp (split k).contDiff.snd)
def push (w : Sheet k) : Sheet k →L[ℝ] T k :=
  ((C.A (split k w).1).prodMap C.n.toContinuousLinearMap).comp (split k).toContinuousLinearMap
lemma dout (w) : fderiv ℝ C.out w = C.push w := by
  have d := (split k).toContinuousLinearMap.hasFDerivAt (x := w)
  exact ((((C.smV.differentiable (by simp) _).hasFDerivAt.comp w d.fst).prodMk
    (C.n.toContinuousLinearMap.hasFDerivAt.comp w d.snd))).fderiv
lemma cp : Continuous C.push := by
  rw [show C.push = fderiv ℝ C.out from (funext C.dout).symm]
  exact C.smooth.continuous_fderiv (by simp)
lemma ca : Continuous C.A := C.smV.continuous_fderiv (by simp)
lemma cb {y : S k} (hy : y ≠ p) : ContinuousAt C.B y :=
  ((C.smX hy).fderiv_right (m := 0) (by simp)).continuousAt.comp continuous_subtype_val.continuousAt
lemma pinj (w) : Function.Injective (C.push w) := by
  intro a b h
  apply (split k).injective
  exact Prod.ext ((show Function.LeftInverse (C.B (C.Y (split k w).1)) (C.A (split k w).1)
    from C.BA _).injective (congrArg Prod.fst h)) (C.n.injective (congrArg Prod.snd h))
lemma ptan (w v) : inner ℝ (C.out w).1 (C.push w v).1 = 0 :=
  C.tan _ _
def pull (y : S k) : T k →L[ℝ] Sheet k :=
  (split k).symm.toContinuousLinearMap.comp ((C.B y).prodMap C.n.symm.toContinuousLinearMap)

lemma cancel {y : S k} (hy : y ≠ p) {v : T k} (hv : inner ℝ y.val v.1 = 0) :
    C.push (base k (C.X y.val)) (C.pull y v) = v := by
  change (C.A (split k _).1 (split k ((split k).symm (C.B y v.1,C.n.symm v.2))).1,
    C.n (split k ((split k).symm (C.B y v.1,C.n.symm v.2))).2) = _
  rw [sf,ContinuousLinearEquiv.apply_symm_apply]
  exact Prod.ext (C.AB hy hv) (C.n.apply_symm_apply _)

def proj (y : S k) : N k →L[ℝ] N k :=
  ContinuousLinearMap.id ℝ _ - (innerSL ℝ y.val).smulRight y.val
lemma orth (y : S k) (u) : inner ℝ y.val (proj y u) = 0 := by
  change inner ℝ y.val (u - inner ℝ y.val u • y.val) = 0
  simp [inner_sub_right,real_inner_smul_right]
lemma fixP {y : S k} {u} (hu : inner ℝ y.val u = 0) : proj y u = u := by
  change u - inner ℝ y.val u • y.val = u
  simp [hu]
lemma cproj : Continuous (proj (k := k)) := by
  apply continuous_clm_apply.mpr
  intro u
  change Continuous fun y : S k => u - inner ℝ y.val u • y.val
  fun_prop

abbrev Op (k : ℕ) := N k →L[ℝ] T k
def std (y : S k) : Op k := (proj y).prod 0
lemma cs : Continuous (std (k := k)) := by
  apply continuous_clm_apply.mpr
  intro u
  exact (cproj.clm_apply continuous_const).prodMk continuous_const

def Good (y : S k) (w : T k) (L : Op k) : Prop :=
  (∀ u, inner ℝ w.1 (L u).1 = 0) ∧ (∀ u, inner ℝ y.val u = 0 → L u = 0 → u = 0)
lemma gs (y : S k) : Good y (pt y) (std y) :=
  ⟨orth y,fun _ h e => (fixP h).symm.trans (congrArg Prod.fst e)⟩

def readOp (x : Spatial k) (L : Op k) :=
  (C.pull (C.Y x)).comp (L.comp (C.A x))
lemma readInj (x) {L : Op k} (hl : Good (C.Y x) (pt (C.Y x)) L) :
    Function.Injective (C.readOp x L) := by
  intro v w he
  have h : C.pull (C.Y x) (L (C.A x (v-w))) = 0 :=
    (map_sub (C.readOp x L) v w).trans (sub_eq_zero.mpr he)
  have e := C.cancel (C.avoid x) (v := L (C.A x (v-w))) (hl.1 _)
  rw [h,map_zero] at e
  have d := hl.2 _ (C.tan x _) e.symm
  have r := C.BA x (v-w)
  rw [d,map_zero] at r
  exact sub_eq_zero.mp r.symm

lemma readStd (x) : C.readOp x (std (C.Y x)) = base k := by
  apply ContinuousLinearMap.ext
  intro u
  apply (split k).injective
  rw [sf]
  change split k ((split k).symm (C.B (C.Y x) (proj (C.Y x) (C.A x u)),C.n.symm 0)) = _
  rw [ContinuousLinearEquiv.apply_symm_apply,fixP (C.tan x u),C.BA,map_zero]

abbrev Dom (k : ℕ) := Time × Time × S k
structure Input (p : S k) (δ : ℝ) where
  K : C(Dom k,Op k)
  good : ∀ t s y, Good y (pt y) (K (t,s,y))
  edge : ∀ t s, s ∈ EndZone δ → ∀ y, K (t,s,y) = std y
  pole : ∀ᶠ y in 𝓝 p, ∀ s, K (1,s,y) = std y

variable {δ : ℝ} (I : Input p δ)
def data : C(Time × Spatial k,SheetOp k) := by
  refine ⟨fun z => ⟨C.readOp z.2 (I.K (1,z.1,C.Y z.2)),C.readInj _ (I.good ..)⟩,?_⟩
  apply Continuous.subtype_mk
  have b : Continuous (C.B ∘ C.Y) := continuous_iff_continuousAt.mpr fun x =>
    (C.cb (C.avoid x)).comp C.cy.continuousAt
  have l : Continuous fun z : Time × Spatial k => I.K (1,z.1,C.Y z.2) :=
    I.K.continuous.comp (continuous_const.prodMk (continuous_fst.prodMk (C.cy.comp continuous_snd)))
  apply continuous_clm_apply.mpr
  intro u
  have r := l.clm_apply ((C.ca.comp continuous_snd).clm_apply (continuous_const (y := u)))
  exact (split k).symm.continuous.comp (((b.comp continuous_snd).clm_apply r.fst).prodMk
    (C.n.symm.continuous.comp r.snd))

/-- The complement of the pole neighborhood has bounded stereographic image. -/
lemma radius : ∃ R : ℝ, 0 < R ∧ ∀ s x, R ≤ ‖x‖ → C.data I (s,x) = sheetBase k := by
  obtain ⟨U,hU,o,hp⟩ := _root_.mem_nhds_iff.mp I.pole
  have co : ContinuousOn (fun y : S k => C.X y.val) Uᶜ := by
    intro y hy
    exact ((C.smX (show y ≠ p from fun e => hy (e.symm ▸ hp))).continuousAt.comp
      continuous_subtype_val.continuousAt).continuousWithinAt
  obtain ⟨R,hR⟩ := o.isClosed_compl.isCompact.exists_bound_of_continuousOn co
  refine ⟨max R 0 + 1,by positivity,fun s x hx => ?_⟩
  have mem : C.Y x ∈ U := by
    by_contra hn
    have l : ‖C.X (C.V x)‖ ≤ R := hR _ hn
    rw [C.XY] at l
    linarith [le_max_left R 0]
  apply Subtype.ext
  change C.readOp x (I.K (1,s,C.Y x)) = base k
  rw [hU mem s,C.readStd]

/-- Rescaled Euclidean insertion on the first part of the movie. -/
structure Local (C : Chart p) (I : Input p δ) where
  a : ℝ
  b : ℝ
  c : ℝ
  R : ℝ
  F : Patch k
  H : C(Time × Time × Spatial k,SheetOp k)
  bounds : 0 < b ∧ b < a ∧ a ≤ δ ∧ a ≤ 1/4 ∧ 0 < c ∧ c < a-b
  smooth : ContDiff ℝ ∞ (Function.uncurry F)
  small : ∀ s x, ‖(C.out (F s x)).2‖ ≤ 1
  endF : ∀ s, s ≤ b ∨ a-c ≤ s → F s = base k
  off : ∀ s x, R ≤ ‖x‖ → F s x = base k x
  start : ∀ s x, H (1,s,x) = sheetBase k
  far : ∀ t s x, R ≤ ‖x‖ ∨ s ∈ EndZone b → H (t,s,x) = sheetBase k
  early : ∀ (s : Time) x, s.val ≤ a → (H (0,s,x)).val = fderiv ℝ (F s.val) x
  late : ∀ (s : Time) x, a ≤ s.val → H (0,s,x) = C.data I (s,x)

lemma build (eu : Euclidean k) (hd : 0 < δ) : Nonempty (Local C I) := by
  obtain ⟨R,hR,hr⟩ := C.radius I
  let f := fun w : Sheet k => C.n (split k w).2
  have hf : Continuous f := C.n.continuous.comp (split k).continuous.snd
  obtain ⟨ε,he,le⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := 0)) 1 one_pos
  have ends (s x) (hs : s ∈ EndZone δ) : C.data I (s,x) = sheetBase k := by
    apply Subtype.ext
    change C.readOp x (I.K (1,s,C.Y x)) = base k
    rw [I.edge 1 s hs,C.readStd]
  obtain ⟨a,Q,H,ha,ad,aq,sm,cl,off,⟨d,hd',ed⟩,_,st,far,ea,la⟩ :=
    eu (lt_min he hR) hd (min_le_right ε R) (C.data I) hr ends
  let c := min (a/4) (a*d/2)
  have hc : 0 < c := by unfold c; positivity
  have ca : c ≤ a/4 := min_le_left ..
  refine ⟨⟨a,a/2,c,R,fun s => Q (2*s/a-1),H,
    ⟨by linarith,by linarith,ad,aq,hc,by linarith⟩,?_,?_,?_,?_,st,far,ea,la⟩⟩
  · exact sm.comp (f := fun z : ℝ × Spatial k => (2*z.1/a-1,z.2)) (by fun_prop)
  · intro s x
    have w := lt_of_lt_of_le (cl (2*s/a-1) x) (min_le_left ε R)
    have e : dist (Q (2*s/a-1) x - base k x) 0 < ε := by rwa [dist_zero_right]
    have v := le e
    simp [f,map_sub,sf,Prod.snd_sub] at v
    exact v.le
  · intro s hs
    apply ed
    rcases hs with h|h
    · left; rw [sub_le_iff_le_add,div_le_iff₀ ha]; nlinarith
    · right; rw [le_sub_iff_add_le,le_div_iff₀ ha]
      nlinarith [show c ≤ a*d/2 from min_le_right ..]
  · intro s x hx
    apply off
    linarith [min_le_right ε R]

variable {C : Chart p} {I : Input p δ}
namespace Local
variable (D : Local C I)

def rev (t : Time) : Time := ⟨1-t.val,by constructor <;> linarith [t.property.1,t.property.2]⟩
lemma cr : Continuous rev := by unfold rev; fun_prop
@[simp] lemma r0 : rev 0 = 1 := by ext; simp [rev]
@[simp] lemma r1 : rev 1 = 0 := by ext; simp [rev]

def slide (t : Time) (s : ℝ) (x : Spatial k) :=
  base k x + t.val • (D.F s x - base k x)
lemma sb (t s x) (h : D.F s x = base k x) : D.slide t s x = base k x := by
  simp [slide,h]
@[simp] lemma s0 (s x) : D.slide 0 s x = base k x := by simp [slide]
@[simp] lemma s1 (s x) : D.slide 1 s x = D.F s x := by simp [slide]

/-- Slide the center in the chart. Transport the formal operator by the derivative
of the chart at this moving center, independently of the differential of the slide. -/
def raw (t s : Time) (y : S k) : T k × Op k :=
  let x := C.X y.val
  let w := D.slide t s.val x
  (C.out w,(C.push w).comp ((D.H (rev t,s,x)).val.comp ((C.B y).comp (proj y))))
open Classical in
def mov (z : Dom k) : T k × Op k :=
  if z.2.2 = p then (pt z.2.2,std z.2.2) else D.raw z.1 z.2.1 z.2.2
lemma away (t s) {y} (h : y ≠ p) : D.mov (t,s,y) = D.raw t s y := ite_eq_right h
@[simp] lemma pole (t s) : D.mov (t,s,p) = (pt p,std p) := ite_eq_left rfl

lemma rawBase (t s : Time) {y : S k} (hy : y ≠ p)
    (hs : D.slide t s.val (C.X y.val) = base k (C.X y.val))
    (hh : D.H (rev t,s,C.X y.val) = sheetBase k) : D.mov (t,s,y) = (pt y,std y) := by
  rw [D.away t s hy,raw]
  rw [hs,hh]
  apply Prod.ext
  · simp [out,sf,V,C.YX hy,pt]
  · apply ContinuousLinearMap.ext
    intro u
    change (C.A (split k (base k _)).1 (split k (base k (C.B y (proj y u)))).1,
      C.n (split k (base k (C.B y (proj y u)))).2) = _
    rw [sf,sf]
    exact Prod.ext (C.AB hy (orth y u)) (map_zero _)

lemma near : ∀ᶠ y in 𝓝 p, ∀ t s, D.mov (t,s,y) = (pt y,std y) := by
  have cl := ((isCompact_closedBall (0 : Spatial k) D.R).image C.cy).isClosed
  have np : p ∉ C.Y '' closedBall 0 D.R := fun ⟨x,_,e⟩ => C.avoid x e
  filter_upwards [cl.isOpen_compl.mem_nhds np] with y h
  intro t s
  by_cases hy : y = p
  · subst y; exact D.pole t s
  have l : D.R ≤ ‖C.X y.val‖ := le_of_not_ge fun e =>
    h ⟨_,mem_closedBall_zero_iff.mpr e,C.YX hy⟩
  exact D.rawBase t s hy (D.sb _ _ _ (D.off _ _ l)) (D.far _ _ _ (.inl l))

lemma cm : Continuous D.mov := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have y : ContinuousAt (fun z : Dom k => z.2.2) z := continuous_snd.snd.continuousAt
  by_cases h : z.2.2 = p
  · have c : Continuous (fun y : S k => (pt y,std y)) :=
      (continuous_subtype_val.prodMk continuous_const).prodMk cs
    apply (c.continuousAt.comp y).congr
    filter_upwards [y.eventually (h.symm ▸ D.near : ∀ᶠ w in 𝓝 z.2.2,
      ∀ t s, D.mov (t,s,w) = (pt w,std w))] with w hw
    exact (hw w.1 w.2.1).symm
  have x : ContinuousAt (fun z : Dom k => C.X z.2.2.val) z :=
    (C.smX h).continuousAt.comp (f := fun z : Dom k => z.2.2.val) (by fun_prop)
  have s : ContinuousAt (fun z : Dom k => z.2.1) z := continuous_snd.fst.continuousAt
  have t : ContinuousAt (fun z : Dom k => z.1) z := continuous_fst.continuousAt
  have v := (base k).continuous.continuousAt.comp x
  have w : ContinuousAt (fun z : Dom k => D.slide z.1 z.2.1.val (C.X z.2.2.val)) z :=
    v.add ((continuous_subtype_val.continuousAt.comp t).smul
      ((D.smooth.continuous.continuousAt.comp ((continuous_subtype_val.continuousAt.comp s).prodMk x)).sub v))
  have j := D.H.continuous.continuousAt.comp
    ((cr.continuousAt.comp t).prodMk (s.prodMk x))
  have l : ContinuousAt (fun z : Dom k => D.raw z.1 z.2.1 z.2.2) z :=
    (C.smooth.continuous.continuousAt.comp w).prodMk
      ((C.cp.continuousAt.comp w).clm_comp ((continuous_subtype_val.continuousAt.comp j).clm_comp
        (((C.cb h).comp (f := fun z : Dom k => z.2.2) y).clm_comp (cproj.continuousAt.comp (f := fun z : Dom k => z.2.2) y))))
  apply l.congr
  filter_upwards [y.eventually (eventually_ne_nhds h)] with z hz
  exact (D.away _ _ hz).symm

lemma valid (t s y) : Good y (D.mov (t,s,y)).1 (D.mov (t,s,y)).2 := by
  by_cases hy : y = p
  · subst y; rw [D.pole]; exact gs _
  rw [D.away t s hy]
  let x := C.X y.val
  let w := D.slide t s.val x
  refine ⟨fun u => C.ptan w _,fun u hu he => ?_⟩
  have h := C.pinj w (he.trans (map_zero (C.push w)).symm)
  have g : C.B y (proj y u) = 0 :=
    (D.H (rev t,s,x)).property (h.trans (map_zero (D.H (rev t,s,x)).val).symm)
  rw [fixP hu] at g
  have e := C.AB hy hu
  rw [g,map_zero] at e
  exact e.symm

lemma size (t s y) : ‖(D.mov (t,s,y)).1.1‖ = 1 ∧ ‖(D.mov (t,s,y)).1.2‖ ≤ 1 := by
  by_cases hy : y = p
  · subst y; simp [pt]
  rw [D.away t s hy]
  let x := C.X y.val
  refine ⟨un _,?_⟩
  change ‖C.n (split k (D.slide t s.val x)).2‖ ≤ 1
  simp only [slide,map_add,map_smul,map_sub,sf,Prod.snd_add,zero_add]
  change ‖C.n (t.val • ((split k (D.F s.val x)).2 - 0))‖ ≤ 1
  rw [sub_zero,map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans (D.small _ _)

lemma initial (s y) : D.mov (0,s,y) = (pt y,std y) := by
  by_cases hy : y = p
  · subst y; exact D.pole _ _
  exact D.rawBase _ _ hy (D.s0 ..) (by rw [r0,D.start])

lemma edge (t s y) (hs : s ∈ EndZone D.b) : D.mov (t,s,y) = (pt y,std y) := by
  by_cases hy : y = p
  · subst y; exact D.pole _ _
  obtain ⟨_,ba,_,aq,hc,_⟩ := D.bounds
  have h := D.endF s.val (hs.imp_right (fun h => by linarith))
  exact D.rawBase _ _ hy (D.sb _ _ _ (congrFun h _)) (D.far _ _ _ (.inr hs))

lemma fixed (t s : Time) (y : S k) (hs : s.val ≤ D.b ∨ D.a-D.c ≤ s.val) :
    (D.mov (t,s,y)).1 = pt y := by
  by_cases hy : y = p
  · subst y; simp
  rw [D.away t s hy]
  simp only [raw,D.sb _ _ _ (congrFun (D.endF _ hs) _),out,sf,V,C.YX hy,map_zero,pt]

lemma lateEq (s : Time) (y) (hs : D.a ≤ s.val) :
    (D.mov (1,s,y)).2 = (I.K (1,s,y)).comp (proj y) := by
  by_cases hy : y = p
  · subst y
    rw [D.pole,I.pole.self_of_nhds s]
    exact ContinuousLinearMap.ext fun u => Prod.ext (fixP (orth p u)).symm rfl
  have hf := D.endF s.val (.inr (by linarith [D.bounds.2.2.2.2.1]))
  rw [D.away 1 s hy,raw]
  rw [r1,D.late s _ hs,D.s1,hf]
  apply ContinuousLinearMap.ext
  intro u
  let x := C.X y.val
  have ey : C.Y x = y := C.YX hy
  change C.push (base k x)
    (C.pull (C.Y x) (I.K (1,s,C.Y x) (C.A x (C.B y (proj y u))))) = _
  rw [ey,show C.A x (C.B y (proj y u)) = proj y u from C.AB hy (orth y u)]
  exact C.cancel hy ((I.good 1 s y).1 _)

def formula (z : ℝ × N k) := C.out (D.F z.1 (C.X (unitVec z.2)))
def plain (z : ℝ × N k) : T k := (unitVec z.2,0)
open Classical in
/-- Radial extension of the final center, flat near the pole. -/
def germ (z : ℝ × N k) := if unitVec z.2 = p.val then plain z else D.formula z
lemma uv (y : S k) : unitVec y.val = y.val := by simp [unitVec]
lemma germAway (s : ℝ) {y : S k} (hy : y ≠ p) :
    D.germ =ᶠ[𝓝 (s,y.val)] D.formula := by
  have n : unitVec y.val ≠ p.val := by rw [uv]; exact fun e => hy (Subtype.ext e)
  have ct : ContinuousAt (fun z : ℝ × N k => unitVec z.2) (s,y.val) :=
    (unitVec_smooth (MovieImmersion.radial_ne y)).continuousAt.comp (x := (s,y.val)) (f := @Prod.snd ℝ (N k)) continuous_snd.continuousAt
  filter_upwards [ct.eventually (eventually_ne_nhds n)] with z hz
  exact ite_eq_right hz

lemma germPole (s : ℝ) : D.germ =ᶠ[𝓝 (s,p.val)] plain := by
  have cl := ((isCompact_closedBall (0 : Spatial k) D.R).image C.smV.continuous).isClosed
  have np : unitVec p.val ∉ C.V '' closedBall 0 D.R := by
    rw [uv]
    exact fun ⟨x,_,e⟩ => C.avoid x (Subtype.ext e)
  have ct : ContinuousAt (fun z : ℝ × N k => unitVec z.2) (s,p.val) :=
    (unitVec_smooth (MovieImmersion.radial_ne p)).continuousAt.comp (x := (s,p.val)) (f := @Prod.snd ℝ (N k)) continuous_snd.continuousAt
  filter_upwards [ct.eventually (cl.isOpen_compl.mem_nhds np),
    (continuous_snd.tendsto (s,p.val)).eventually (eventually_ne_nhds (MovieImmersion.radial_ne p))]
    with z hz hn
  unfold germ
  split
  · rfl
  next h =>
    let y : S k := ⟨unitVec z.2,mem_sphere_zero_iff_norm.mpr (by
      simp [unitVec,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)])⟩
    have hy : y ≠ p := fun e => h (congrArg Subtype.val e)
    have eq : C.V (C.X (unitVec z.2)) = unitVec z.2 := congrArg Subtype.val (C.YX hy)
    have l : D.R ≤ ‖C.X (unitVec z.2)‖ := le_of_not_ge fun e =>
      hz ⟨_,mem_closedBall_zero_iff.mpr e,eq⟩
    simp [formula,D.off _ _ l,out,sf,eq,plain]

lemma sm (s : ℝ) (y : S k) : ContDiffAt ℝ ∞ D.germ (s,y.val) := by
  have q : ContDiffAt ℝ ∞ (fun z : ℝ × N k => unitVec z.2) (s,y.val) :=
    (unitVec_smooth (MovieImmersion.radial_ne y)).comp (s,y.val) (f := Prod.snd) contDiffAt_snd
  by_cases hy : y = p
  · subst y
    exact (show ContDiffAt ℝ ∞ (plain (k := k)) (s,p.val) from q.prodMk contDiffAt_const).congr_of_eventuallyEq (D.germPole s)
  have r : ContDiffAt ℝ ∞ C.X (unitVec y.val) := by rw [uv]; exact C.smX hy
  have x : ContDiffAt ℝ ∞ (fun z : ℝ × N k => C.X (unitVec z.2)) (s,y.val) :=
    r.comp (s,y.val) (f := fun z : ℝ × N k => unitVec z.2) q
  let g := fun z : ℝ × N k => (z.1,C.X (unitVec z.2))
  have cg : ContDiffAt ℝ ∞ g (s,y.val) := contDiffAt_fst.prodMk x
  have cf : ContDiffAt ℝ ∞ (Function.uncurry D.F ∘ g) (s,y.val) :=
    D.smooth.contDiffAt.comp (s,y.val) (f := g) cg
  have e : ContDiffAt ℝ ∞ D.formula (s,y.val) :=
    C.smooth.contDiffAt.comp (s,y.val) (f := Function.uncurry D.F ∘ g) cf
  exact e.congr_of_eventuallyEq (D.germAway s hy)

lemma endPt (s : Time) (y : S k) : (D.mov (1,s,y)).1 = D.germ (s.val,y.val) := by
  by_cases hy : y = p
  · subst y; rw [D.pole,(D.germPole s.val).eq_of_nhds]; simp [plain,uv,pt]
  rw [D.away _ _ hy,(D.germAway s.val hy).eq_of_nhds]
  simp [raw,formula,uv]

lemma actual (s : Time) (y : S k) (u : N k) (hu : inner ℝ y.val u = 0) (hs : s.val ≤ D.a) :
    (D.mov (1,s,y)).2 u = fderiv ℝ D.germ (s.val,y.val) (0,u) := by
  let j := fun z : N k => (s.val,z)
  have dj : HasFDerivAt j (inr ℝ ℝ (N k)) y.val := hasFDerivAt_prodMk_right ..
  have e := (((D.sm s.val y).differentiableAt (by simp)).hasFDerivAt.comp y.val dj).fderiv
  change _ = (fderiv ℝ D.germ (j y.val)).comp (inr ℝ ℝ (N k)) u
  rw [← e]
  have d := ((unitVec_smooth (MovieImmersion.radial_ne y)).differentiableAt (by simp)).hasFDerivAt
  by_cases hy : y = p
  · subst y
    have a : D.germ ∘ j =ᶠ[𝓝 p.val] plain ∘ j := (D.germPole s.val).comp_tendsto dj.continuousAt
    rw [a.fderiv_eq,D.pole]
    change std p u = fderiv ℝ (fun z : N k => (unitVec z,(0 : N k))) p.val u
    rw [(d.prodMk (hasFDerivAt_const (0 : N k) p.val)).fderiv]
    exact Prod.ext ((fixP hu).trans (unitVec_deriv p u hu).symm) rfl
  have a : D.germ ∘ j =ᶠ[𝓝 y.val] D.formula ∘ j := (D.germAway s.val hy).comp_tendsto dj.continuousAt
  have x : DifferentiableAt ℝ C.X (unitVec y.val) := by
    rw [uv]; exact (C.smX hy).differentiableAt (by simp)
  have f : Differentiable ℝ (D.F s.val) :=
    (D.smooth.comp (f := fun z => (s.val,z)) (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have l := x.hasFDerivAt.comp y.val d
  have m := (f _).hasFDerivAt.comp y.val l
  have n := (C.smooth.differentiable (by simp) _).hasFDerivAt.comp y.val m
  rw [a.fderiv_eq,D.away _ _ hy]
  change _ = fderiv ℝ (C.out ∘ D.F s.val ∘ C.X ∘ unitVec) y.val u
  rw [n.fderiv]
  simp only [raw,r1,s1,D.early s _ hs,comp_apply,fixP hu,Function.comp_apply,
    unitVec_deriv y u hu,uv,C.dout]
  rfl

def first (t : Time) : Time :=
  ⟨min (2*t.val) 1,le_min (by linarith [t.property.1]) zero_le_one,min_le_right ..⟩
lemma cf : Continuous first := by unfold first; fun_prop
@[simp] lemma f0 : first 0 = 0 := by ext; simp [first]
@[simp] lemma f1 : first 1 = 1 := by ext; norm_num [first]

def G : C(Dom k,T k) :=
  ⟨fun z => (D.mov (first z.1,z.2)).1,
    (D.cm.comp ((cf.comp continuous_fst).prodMk continuous_snd)).fst⟩

/-- The first half reverses H while sliding. During the second half the correction
replaces the projected K(1) by the projected K at the reverse time. On the insertion
interval the correction vanishes identically by the collar condition. -/
def J : C(Dom k,Op k) :=
  ⟨fun z => (D.mov (first z.1,z.2)).2 +
    (I.K (first (rev z.1),z.2) - I.K (1,z.2)).comp (proj z.2.2),
    (D.cm.comp ((cf.comp continuous_fst).prodMk continuous_snd)).snd.add
      (((I.K.continuous.comp ((cf.comp (cr.comp continuous_fst)).prodMk continuous_snd)).sub
        (I.K.continuous.comp (continuous_const.prodMk continuous_snd))).clm_comp
        (cproj.comp continuous_snd.snd))⟩

lemma js (t s y) (hs : s ∈ EndZone δ ∨ first (rev t) = 1) :
    D.J (t,s,y) = (D.mov (first t,s,y)).2 := by
  have e : I.K (first (rev t),s,y) = I.K (1,s,y) := by
    rcases hs with h|h
    · rw [I.edge _ _ h,I.edge _ _ h]
    · rw [h]
  change _ + (I.K (first (rev t),s,y) - I.K (1,s,y)).comp (proj y) = _
  rw [e,sub_self,zero_comp,add_zero]

lemma jl (t s : Time) (y) (ht : first t = 1) (hs : D.a ≤ s.val) :
    D.J (t,s,y) = (I.K (first (rev t),s,y)).comp (proj y) := by
  change (D.mov (first t,s,y)).2 + _ = _
  rw [ht,D.lateEq _ _ hs]
  apply ContinuousLinearMap.ext
  intro u
  simp

lemma good (t s : Time) (y) : Good y (D.G (t,s,y)) (D.J (t,s,y)) := by
  by_cases h : s ∈ EndZone δ ∨ first (rev t) = 1
  · rw [D.js _ _ _ h]
    exact D.valid ..
  have l : D.a ≤ s.val := le_trans D.bounds.2.2.1
    (le_of_not_ge fun e => h (.inl (.inl e)))
  have ht : first t = 1 := by
    apply Subtype.ext
    change min (2*t.val) 1 = 1
    apply min_eq_right
    by_contra! e
    apply h
    right
    exact Subtype.ext (min_eq_right (show 1 ≤ 2*(1-t.val) by linarith))
  rw [D.jl _ _ _ ht l]
  change Good y (D.mov (first t,s,y)).1 _
  rw [D.fixed _ _ _ (.inr (by linarith [D.bounds.2.2.2.2.1]))]
  have g := I.good (first (rev t)) s y
  refine ⟨fun u => g.1 _,fun u hu he => g.2 u hu ?_⟩
  rwa [comp_apply,fixP hu] at he

include D in
lemma finish : PatchData k δ
    ⟨fun z => I.K (0,z),I.K.continuous.comp (continuous_const.prodMk continuous_id)⟩ := by
  obtain ⟨hb,ba,ad,aq,hc,ca⟩ := D.bounds
  refine ⟨D.a,D.b,D.c,D.germ,D.G,D.J,hb,ba,ad,aq,hc,ca,fun s => D.sm s.val,?_,
    fun t s y => D.size (first t) s y,?_,?_,?_,
    fun t s y => (D.good t s y).1,fun t s y => (D.good t s y).2,?_,?_,?_,?_⟩
  · intro s y hs
    rw [← D.endPt]; exact D.fixed _ _ _ hs
  · intro s y
    change (D.mov (first 0,s,y)).1 = _
    rw [f0,D.initial]
  · intro s y
    change (D.mov (first 1,s,y)).1 = _
    rw [f1,D.endPt]
  · intro t s y hs
    exact D.fixed _ _ _ (hs.imp_right fun h => by linarith)
  · intro s y u
    rw [D.js _ _ _ (.inr (by simp)),f0,D.initial]
    rfl
  · intro t s y u hs
    have e : s ∈ EndZone δ := hs.imp (fun h => by linarith) (fun h => by linarith)
    rw [D.js _ _ _ (.inl e),D.edge _ _ _ hs]
    rfl
  · intro s y u hu hs
    rw [D.js _ _ _ (.inl (.inl (hs.trans ad))),f1]
    exact D.actual s y u hu hs
  · intro s y u hu hs
    rw [D.jl _ _ _ f1 hs,r1,f0,comp_apply,fixP hu]
    rfl

end Local
end Chart

theorem spherePatch : MovieSpherePatchSpec.spherePatch := by
  intro k hk eu δ hd p K tan inj edge pole
  obtain ⟨C⟩ := chartExists hk p
  let I : Chart.Input p δ :=
    ⟨K,fun t s y => ⟨tan t s y,inj t s y⟩,
      fun t s hs y => ContinuousLinearMap.ext (edge t s hs y),
      pole.mono fun _ h s => ContinuousLinearMap.ext (h s)⟩
  obtain ⟨D⟩ := C.build I eu hd
  exact D.finish

end IndexGeometry.TOP08.MovieSpherePatch
