import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Analysis.Convex.Contractible
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C2_10
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C2_9
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTorus
noncomputable section
namespace JointTopology.TorusExample
open DTorus CupPairing CountData SmoothManifolds TangentData
  TangentBundleData OrientationData P202Specs.CupProduct Filter Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 300000

variable {M : Manifold 2 .euclidean Y} {R : Type} [CommRing R]
  {G : Fundamental R M} {s t : Set Y} {p : s} {L : ℝ →L[ℝ] Plane}

lemma velocity (O : Origin M) {S : Sheet G s 1 1} (a : Axis S p L)
    (hp : p.val = 0) :
    ∃ h : p.val ∈ O.d.source,
      pair (O.K.equiv O.d O.hd _ h (S.N.differential p a.unit)) = L 1 := by
  have h : p.val ∈ O.d.source := hp.symm ▸ O.mem
  refine ⟨h,?_⟩
  let B := pair.symm.toContinuousLinearMap.comp (L.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0))
  have e : FiniteRegularityData.chartDerivative a.c O.d Subtype.val p = B := by
    refine FiniteRegularity.coordinateDerivative_eq a.c (fun x => (O.d x.val).val) p a.mem B
      ⟨B,B.hasFDerivAt,?_⟩
    have hc : ContinuousAt (fun x => (a.c x).val) p :=
      continuous_subtype_val.continuousAt.comp
        (a.c.continuousOn.continuousAt (a.c.open_source.mem_nhds a.mem))
    have ht : Tendsto (fun x => L ((a.c x).val 0)) (𝓝 p) (𝓝 0) := by
      have hc' := L.continuous.continuousAt.comp (f := fun x => (a.c x).val 0)
        ((continuous_apply 0).continuousAt.comp (f := fun x => (a.c x).val) hc)
      simpa [ContinuousAt,Function.comp_def,a.center] using hc'
    filter_upwards [a.branch, ht.eventually O.branch] with x hx hx'
    change pair.symm (L ((a.c x).val 0)) = (O.d x.val).val
    rw [hx]
    exact hx'.symm
  have eqn := FiniteRegularity.smooth_jacobian_coordinateDerivative S.M M Subtype.val S.emb.1
    p _ (S.N.isDifferential p) a.c O.d a.hc O.hd a.mem h _ _
    (a.K.isCoordinates a.c a.hc p a.mem) (O.K.isCoordinates O.d O.hd _ h) a.unit
  rw [eqn,e,Axis.unit,LinearEquiv.apply_symm_apply]
  exact pair.apply_symm_apply _

lemma hitX (x : horizontal) (h : x.val ∈ vertical) : x = x₀ :=
  Subtype.ext (Prod.ext h x.property)

lemma hitY (y : vertical) (h : y.val ∈ horizontal) : y = y₀ :=
  Subtype.ext (Prod.ext y.property h)

lemma finiteHit (S : Sheet G s 1 1) (T : Sheet G t 1 1) (hp : p.val ∈ t)
    (hit : ∀ x : s, x.val ∈ t → x = p)
    (span : LinearMap.range (S.N.differential p) ⊔
      LinearMap.range (T.N.differential ⟨p.val,hp⟩) = ⊤) :
    HasFiniteTransversePreimageValue S.M M T.M Subtype.val := by
  refine ⟨rfl,T.emb,S.emb.1,?_,(Set.finite_singleton p).subset (fun x hx =>
    Set.mem_singleton_iff.mpr (hit x hx))⟩
  intro x
  apply (DTransversality.p104At S.M M T.M Subtype.val S.emb.1 T.emb x).mpr
  intro hx
  obtain rfl := hit x hx
  intro A B hA hB
  rw [(differential_exists S.M M Subtype.val S.emb.1 x).unique hA (S.N.isDifferential x),
      (differential_exists T.M M Subtype.val T.emb.1 _).unique hB (T.N.isDifferential _)]
  exact span

lemma geometry (O : Origin M) {S : Sheet G horizontal 1 1} {T : Sheet G vertical 1 1}
    (a : Axis S x₀ ex) (b : Axis T y₀ ey) :
    O.coords (S.N.differential x₀ a.unit) = ex 1 ∧
    O.coords (T.N.differential y₀ b.unit) = ey 1 ∧
    HasFiniteTransversePreimageValue S.M M T.M Subtype.val ∧
    HasFiniteTransversePreimageValue T.M M S.M Subtype.val := by
  have ha : O.coords (S.N.differential x₀ a.unit) = ex 1 := (velocity O a rfl).choose_spec
  have hb : O.coords (T.N.differential y₀ b.unit) = ey 1 := (velocity O b rfl).choose_spec
  have span : LinearMap.range (S.N.differential x₀) ⊔
      LinearMap.range (T.N.differential y₀) = ⊤ := by
    apply top_unique
    intro z _
    apply Submodule.mem_sup.mpr
    refine ⟨_,LinearMap.mem_range_self _ ((O.coords z).1 • a.unit),
      _,LinearMap.mem_range_self _ ((O.coords z).2 • b.unit),O.coords.injective ?_⟩
    rw [map_add,map_smul,map_smul,map_smul,map_smul,ha,hb]
    ext <;> simp [ex,ey]
  exact ⟨ha,hb,finiteHit S T (p := x₀) rfl hitX span,
    finiteHit T S (p := y₀) rfl hitY ((sup_comm _ _).trans span)⟩

variable {F : Fundamental ℤ M} {S : Sheet F s 1 1} {T : Sheet F t 1 1}

lemma single (u : Signed S) (v : Signed T) (hp : p.val ∈ t)
    (hit : ∀ x : s, x.val ∈ t → x = p)
    (h : HasFiniteTransversePreimageValue S.M M T.M Subtype.val) :
    signedCountValue S.M M T.M u.v v.ν Subtype.val h =
      normalSignValue S.M M T.M u.v v.ν Subtype.val h.1 ⟨p,hp⟩ := by
  classical
  let := h.2.2.2.2.fintype
  exact Finset.sum_eq_single (s := Finset.univ)
    (f := normalSignValue S.M M T.M u.v v.ν Subtype.val h.1) ⟨p,hp⟩
    (fun x _ hn => (hn (Subtype.ext (hit _ x.property))).elim)
    (fun hn => (hn (Finset.mem_univ _)).elim)

lemma mod_single {G : Fundamental (ZMod 2) M} {S : Sheet G s 1 1} {T : Sheet G t 1 1}
    (hp : p.val ∈ t) (hit : ∀ x : s, x.val ∈ t → x = p)
    (h : HasFiniteTransversePreimageValue S.M M T.M Subtype.val) :
    modTwoCountValue S.M M T.M Subtype.val h = 1 := by
  classical
  have e : h.2.2.2.2.toFinset = {p} := by
    ext x
    rw [Set.Finite.mem_toFinset,Finset.mem_singleton]
    exact ⟨hit x,fun hx => hx.symm ▸ hp⟩
  simp [modTwoCountValue,e]

lemma count_lift (u : Signed S) (v : Signed T) (hp : p.val ∈ t)
    (hit : ∀ x : s, x.val ∈ t → x = p)
    (h : HasFiniteTransversePreimageValue S.M M T.M Subtype.val)
    (w : TangentData.TangentSpace S.M p) (hw : IsPositive (u.v.val p) (line w)) :
    let ε := signedCountValue S.M M T.M u.v v.ν Subtype.val h
    (ε = 1 ∨ ε = -1) ∧ positiveLift v ⟨p.val,hp⟩ ((ε : ℝ) • S.N.differential p w) := by
  rw [single u v hp hit h]
  obtain ⟨_,hs,ξ,hξ,hpos⟩ := Endpoint.normalDerivativeSign u.v v.ν h ⟨p,hp⟩
    (S.N.differential p) (S.N.isDifferential p)
  obtain ⟨r,hr,he⟩ := PullbackOrientation.scale_of_positive hw hξ
  refine ⟨hs,s,S.M,p,S.N.differential p,ξ,_,r,hr,?_,hpos⟩
  rw [he,map_smul,line,LinearEquiv.apply_symm_apply,map_smul,smul_comm]

lemma projected_vector : liftSound := by
  intro V W Q _ _ _ _ _ _ q o v f ξ c r hr he hp
  have eq : r • line (q v) = c • exteriorPower.map 1 (q.comp f) ξ := by
    apply (exteriorPower.oneEquiv ℝ Q).injective
    have h := LinearMap.congr_fun (exteriorPower.oneEquiv_naturality (q.comp f)) ξ
    rw [map_smul,line,LinearEquiv.apply_symm_apply,← map_smul,he,map_smul,map_smul]
    exact congrArg (c • ·) h.symm
  rw [← eq] at hp
  have h := PullbackOrientation.positive_scale hp (inv_pos.mpr hr)
  rwa [inv_smul_smul₀ hr.ne'] at h

theorem orderedCircles : TorusExample.result := by
  obtain ⟨hU,hY,_,_,axes,_,areaXY,areaYX,areaNY,_⟩ := DTorus.identification
  refine ⟨projected_vector,?_,hU,hY,axes,areaXY,areaNY,?_⟩
  · ext z
    exact ⟨fun h => Prod.ext h.2 h.1,fun h => by
      rw [Set.mem_singleton_iff.mp h]; exact ⟨rfl,rfl⟩⟩
  intro M O
  have closed : IsClosedManifold M := ⟨inferInstance,intrinsicBoundary_euclidean M⟩
  constructor
  · intro F S T a b u v hu hv
    obtain ⟨ha,hb,h,j⟩ := geometry O a b
    obtain ⟨hs,hn⟩ := count_lift u v (p := x₀) rfl hitX h _ hu.1
    obtain ⟨ht,hm⟩ := count_lift v u (p := y₀) rfl hitY j _ hv.1
    have f : signedCountValue S.M M T.M u.v v.ν Subtype.val h = 1 := by
      rcases hs with he|he
      · exact he
      rw [he] at hn
      have en : (((-1 : ℤ) : ℝ) • S.N.differential x₀ a.unit) =
          O.coords.symm (-(ex 1)) := by
        apply O.coords.injective
        rw [O.coords.apply_symm_apply,O.coords.map_smul,ha]
        simp
      rw [en] at hn
      have bad := hv.2 _ hn
      rw [O.coords.apply_symm_apply,hb] at bad
      norm_num [area,ex,ey] at bad
    have g : signedCountValue T.M M S.M v.v u.ν Subtype.val j = -1 := by
      rcases ht with he|he
      · rw [he,Int.cast_one,one_smul] at hm
        have bad := hu.2 _ hm
        rw [hb,ha,areaYX] at bad
        norm_num at bad
      exact he
    rw [f,Int.cast_one,one_smul,← O.coords.symm_apply_apply (S.N.differential x₀ a.unit),ha] at hn
    have en : (((-1 : ℤ) : ℝ) • T.N.differential y₀ b.unit) =
        O.coords.symm (-(ey 1)) := by
      apply O.coords.injective
      rw [O.coords.apply_symm_apply,O.coords.map_smul,hb]
      simp
    rw [g,en] at hm
    refine ⟨hn,hm,h,j,f,g,fun A => ?_⟩
    exact ⟨f ▸ ((CupPairing.pairing closed).1 S T u v h j A).1,
      g ▸ ((CupPairing.pairing closed).1 T S v u j h A).1⟩
  · intro F S T a b
    obtain ⟨_,_,h,j⟩ := geometry O a b
    have f := mod_single (S := S) (T := T) (p := x₀) rfl hitX h
    have g := mod_single (S := T) (T := S) (p := y₀) rfl hitY j
    exact ⟨h,j,f,g,fun A => ⟨f ▸ ((CupPairing.pairing closed).2 S T h j A).1,
      g ▸ ((CupPairing.pairing closed).2 T S j h A).1⟩⟩

end JointTopology.TorusExample

namespace JointTopology.TorusExample.Direct
open DTorus Topology
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

lemma fundamentalDomain (x : U) : ∃! t : ℝ, t ∈ Set.Ico 0 1 ∧ q t = x := by
  let u := AddCircle.equivIco (1 : ℝ) 0 x
  have e : q u = x := AddCircle.coe_equivIco
  refine ⟨u,⟨by simpa using u.property,e⟩,?_⟩
  intro y hy
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (by simpa using hy.1) u.property).mp
    (hy.2.trans e.symm)

lemma intervalCover (x : U) : ∃ t : I, q t = x := by
  obtain ⟨t,⟨ht,he⟩,_⟩ := fundamentalDomain x
  exact ⟨⟨t,ht.1,ht.2.le⟩,he⟩

lemma orientedSquare : triangulation := by
  have e : q 1 = 0 := AddCircle.coe_period 1
  refine ⟨?_,fundamentalDomain,?_,rfl,?_,rfl,?_,rfl,?_,?_,?_,?_⟩
  · have hc : Continuous (fun z : I × I => (q z.1,q z.2)) := by fun_prop
    apply hc.isClosedMap.isQuotientMap hc
    intro z
    obtain ⟨x,hx⟩ := intervalCover z.1
    obtain ⟨y,hy⟩ := intervalCover z.2
    exact ⟨(x,y),Prod.ext hx hy⟩
  · apply Set.eq_univ_of_forall
    intro z
    obtain ⟨x,hx⟩ := intervalCover z.1
    obtain ⟨y,hy⟩ := intervalCover z.2
    rcases le_total y.val x.val with h|h
    · exact Or.inl ⟨⟨(x,y),y.property.1,h,x.property.2⟩,Prod.ext hx hy⟩
    · exact Or.inr ⟨⟨(y,x),x.property.1,h,y.property.2⟩,Prod.ext hx hy⟩
  · exact ContinuousMap.ext fun _ => Prod.ext e rfl
  · exact ContinuousMap.ext fun _ => Prod.ext rfl e
  · ext z
    refine ⟨by rintro ⟨t,rfl⟩; rfl,fun hz => ?_⟩
    obtain ⟨x,hx⟩ := intervalCover z.1
    exact ⟨x,Prod.ext hx (Eq.symm hz)⟩
  · ext z
    refine ⟨by rintro ⟨t,rfl⟩; rfl,fun hz => ?_⟩
    obtain ⟨y,hy⟩ := intervalCover z.2
    exact ⟨y,Prod.ext (Eq.symm hz) hy⟩
  · exact Prod.ext e.symm rfl
  · exact Prod.ext rfl e.symm

lemma convexTriangle : Convex ℝ triangle := by
  rintro x ⟨hx,hx',hx''⟩ y ⟨hy,hy',hy''⟩ a b ha hb hab
  change 0 ≤ x.2 at hx
  change 0 ≤ a*x.2+b*y.2 ∧ a*x.2+b*y.2 ≤ a*x.1+b*y.1 ∧ a*x.1+b*y.1 ≤ 1
  exact ⟨add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy),
    add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb),
    by nlinarith⟩

def liftEdge (g : C(I,U)) : C(I,ℝ) :=
  (AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath g (AddCircle.equivIco 1 0 (g 0)).val
    AddCircle.coe_equivIco.symm

def turns (g : C(I,U)) : ℤ := ⌊liftEdge g 1⌋ - ⌊liftEdge g 0⌋

lemma turns_eq (g : C(I,U)) (f : C(I,ℝ)) (h : ∀ t, q (f t) = g t) :
    turns g = ⌊f 1⌋ - ⌊f 0⌋ := by
  have cov : IsCoveringMap unitProj := AddCircle.isCoveringMap_coe 1
  have hl : unitProj ∘ liftEdge g = g := cov.liftPath_lifts g _ _
  have hz : unitProj (liftEdge g 0 - f 0) = 0 := by
    rw [unitProj,AddCircle.coe_sub]
    exact sub_eq_zero.mpr ((congrFun hl 0).trans (h 0).symm)
  unfold unitProj at hz
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
  rw [zsmul_eq_mul,mul_one] at hn
  have he : ⇑(liftEdge g) = fun t => f t + (n : ℝ) := by
    refine cov.eq_of_comp_eq (liftEdge g).continuous (by fun_prop) ?_ 0 (by linarith)
    rw [hl]
    funext t
    change g t = unitProj (f t + (n : ℝ))
    rw [hn,unitProj,AddCircle.coe_add,hz,add_zero]
    exact (h t).symm
  unfold turns
  rw [he,Int.floor_add_intCast,Int.floor_add_intCast]
  ring

lemma turns_triangle (g : C(↥triangle,U)) :
    turns (g.comp e12) - turns (g.comp e02) + turns (g.comp e01) = 0 := by
  let a := e01 0
  let := convexTriangle.contractibleSpace ⟨a.val,a.property⟩
  let := convexTriangle.locallyPathConnectedSpace
  have cov : IsCoveringMap unitProj := AddCircle.isCoveringMap_coe 1
  obtain ⟨f,⟨_,hf⟩,_⟩ := cov.existsUnique_continuousMap_lifts g a
    (AddCircle.equivIco 1 0 (g a)).val AddCircle.coe_equivIco
  have h (e : C(I,↥triangle)) :
      turns (g.comp e) = ⌊f (e 1)⌋ - ⌊f (e 0)⌋ :=
    turns_eq _ (f.comp e) (fun t => congrFun hf (e t))
  rw [h,h,h,show e12 0 = e01 1 from rfl,show e02 1 = e12 1 from rfl,
    show e02 0 = e01 0 from rfl]
  ring

variable (D : Type) [CommRing D]
def winding (p : C(Y,U)) (g : Edge) : D := turns (p.comp g)

lemma closedWinding (p : C(Y,U)) : cocycle D (winding D p) := by
  intro f
  have h := congrArg (Int.cast : ℤ → D) (turns_triangle (p.comp f))
  rw [Int.cast_add,Int.cast_sub,Int.cast_zero] at h
  exact h

def px : C(Y,U) := ⟨Prod.fst,continuous_fst⟩
def py : C(Y,U) := ⟨Prod.snd,continuous_snd⟩

lemma winding_loop :
    winding D px loopX = 1 ∧ winding D px loopY = 0 ∧
    winding D py loopX = 0 ∧ winding D py loopY = 1 := by
  have h : turns (px.comp loopX) = 1 := by
    rw [turns_eq _ ⟨Subtype.val,continuous_subtype_val⟩ (fun _ => rfl)]
    change ⌊(1 : ℝ)⌋ - ⌊(0 : ℝ)⌋ = 1
    simp
  have k : turns (px.comp loopY) = 0 := by
    rw [turns_eq _ (ContinuousMap.const I 0) (fun _ => rfl)]
    exact sub_self _
  have h' : winding D px loopX = 1 := by rw [winding,h,Int.cast_one]
  have k' : winding D px loopY = 0 := by rw [winding,k,Int.cast_zero]
  exact ⟨h',k',k',h'⟩

lemma turns_vanish (g : C(I,U)) (h : ∀ t, g t ≠ 0) : turns g = 0 := by
  have cov : IsCoveringMap unitProj := AddCircle.isCoveringMap_coe 1
  have hl : unitProj ∘ liftEdge g = g := cov.liftPath_lifts g _ _
  have le (a b : I) : ⌊liftEdge g a⌋ ≤ ⌊liftEdge g b⌋ := by
    by_contra! bad
    obtain ⟨t,ht⟩ := intermediate_value_univ b a (liftEdge g).continuous
      (show (⌊liftEdge g a⌋ : ℝ) ∈ Set.Icc (liftEdge g b) (liftEdge g a) from
        ⟨(Int.floor_lt.mp bad).le,Int.floor_le _⟩)
    apply h t
    rw [← congrFun hl t,Function.comp_apply,ht]
    exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨_,by rw [zsmul_eq_mul,mul_one]⟩
  exact sub_eq_zero.mpr (le_antisymm (le 1 0) (le 0 1))

lemma capTest {a : Edge → D} {s : Edge} (ha : dualInHomology D a s)
    {b : Edge → D} (hb : cocycle D b) :
    a loopX * b loopY - a loopY * b loopX = b s := by
  obtain ⟨_,_,_,hx,hy,hy',hx',_⟩ := orientedSquare
  let L := Finsupp.linearCombination D b
  have h : Submodule.span D (Set.range (boundary D)) ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f,rfl⟩
    apply LinearMap.mem_ker.mpr
    simpa [L,boundary,Finsupp.linearCombination_single] using hb f
  have e := LinearMap.mem_ker.mp (h ha.2)
  simpa [L,cap,hx,hy,hx',hy',Finsupp.linearCombination_single,sub_eq_zero] using e

lemma everyDual : allDualEvaluations D := by
  intro a b ha hb
  obtain ⟨_,_,_,hx,hy,hy',hx',_⟩ := orientedSquare
  obtain ⟨xx,xy,yx,yy⟩ := winding_loop D
  have h₁ := capTest D ha (closedWinding D px)
  have h₂ := capTest D ha (closedWinding D py)
  have h₃ := capTest D hb (closedWinding D px)
  have h₄ := capTest D hb (closedWinding D py)
  simp [xx,xy,yx,yy,neg_eq_iff_eq_neg] at h₁ h₂ h₃ h₄
  simp [cup,hx,hy,hx',hy',h₁,h₂,h₃,h₄]

lemma normalSlices (x : U) (δ : ℝ) (h : 0 < δ) (k : δ < 1) :
    -winding D py (sliceS x δ) = 1 ∧ winding D px (sliceT x δ) = 1 := by
  have hp : ⌊δ⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨h.le,k⟩
  have hn : ⌊-δ⌋ = -1 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
  unfold winding
  rw [turns_eq _ ⟨fun t => (1 - 2*t.val)*δ,by fun_prop⟩ (fun _ => rfl),
      turns_eq _ ⟨fun t => (2*t.val - 1)*δ,by fun_prop⟩ (fun _ => rfl)]
  norm_num [hp,hn]

lemma evaluateSquare : evaluations D := by
  obtain ⟨_,_,_,hx,hy,hy',hx',hd,_⟩ := orientedSquare
  obtain ⟨xx,xy,yx,yy⟩ := winding_loop D
  refine ⟨everyDual D,?_,fun e => -winding D py e,winding D px,⟨?_,?_⟩,
    ⟨closedWinding D px,?_⟩,normalSlices D,?_,?_,xx,congrArg Neg.neg yy,?_,?_⟩
  · rw [boundary,boundary,hx,hy,hx',hy',hd]
    abel
  · intro f
    have h := closedWinding D py f
    rw [neg_sub_neg,← sub_eq_add_neg]
    linear_combination -h
  · simp [cap,hx,hy,hx',hy',yx,yy]
  · simp [cap,hx,hy,hx',hy',xx,xy]
  · intro g h
    simp only [winding, turns_vanish (py.comp g) h, Int.cast_zero, neg_zero]
  · intro g h
    simp only [winding, turns_vanish (px.comp g) h, Int.cast_zero]
  · simp [cup,hx,hy,hx',hy',xx,xy,yx,yy]
  · simp [cup,hx,hy,hx',hy',xx,xy,yx,yy]

lemma counts (h : horizontal ∩ vertical = {(0 : Y)}) :
    ∃ h : (horizontal ∩ vertical).Finite, ∃ j : (vertical ∩ horizontal).Finite,
    count (ex 1) (ey 1) horizontal vertical h = 1 ∧
    count (ey 1) (ex 1) vertical horizontal j = -1 ∧
    parity horizontal vertical h = 1 ∧ parity vertical horizontal j = 1 := by
  have k := (Set.inter_comm vertical horizontal).trans h
  have f : (horizontal ∩ vertical).Finite := h.symm ▸ Set.finite_singleton _
  have g : (vertical ∩ horizontal).Finite := k.symm ▸ Set.finite_singleton _
  have hf : f.toFinset = {0} := by ext; simp [h]
  have hg : g.toFinset = {0} := by ext; simp [k]
  refine ⟨f,g,?_⟩
  norm_num [count,parity,hf,hg,localIndex,normal,area,ex,ey]

lemma injHalf {x y : ℝ} (hx : x ∈ Set.Ico 0 1) (hy : y ∈ Set.Ico 0 1)
    (he : q x = q y) : x = y :=
  (fundamentalDomain (q y)).unique ⟨hx,he⟩ ⟨hy,rfl⟩

lemma facePartition : openFaces := by
  have h0 : (0 : ℝ) ∈ Set.Ico 0 1 := ⟨le_rfl,zero_lt_one⟩
  have bounds {z : ↥triangle} (h : inside z) :
      z.val.1 ∈ Set.Ico 0 1 ∧ z.val.2 ∈ Set.Ico 0 1 :=
    ⟨⟨z.property.1.trans z.property.2.1,h.2.2⟩,⟨z.property.1,h.2.1.trans h.2.2⟩⟩
  constructor
  · rintro ⟨b,z⟩ (hz : inside z)
    obtain ⟨hx,hy⟩ := bounds hz
    have h1 : q z.val.1 ≠ 0 := fun e => (hz.1.trans hz.2.1).ne' (injHalf hx h0 e)
    have h2 : q z.val.2 ≠ 0 := fun e => hz.1.ne' (injHalf hy h0 e)
    have h3 : q z.val.2 ≠ q z.val.1 := fun e => hz.2.1.ne (injHalf hy hx e)
    cases b
    · exact ⟨h2,h1,h3⟩
    · exact ⟨h1,h2,Ne.symm h3⟩
  constructor
  · rintro ⟨b,z⟩ (hz : inside z) ⟨c,w⟩ (hw : inside w) he
    obtain ⟨hx,hy⟩ := bounds hz
    obtain ⟨hu,hv⟩ := bounds hw
    have e := congrArg Prod.fst he
    have f := congrArg Prod.snd he
    have bad (a : z.val.1 = w.val.2) (d : z.val.2 = w.val.1) : False := by
      linarith [hz.2.1,hw.2.1]
    cases b <;> cases c
    · exact Prod.ext rfl (Subtype.ext (Prod.ext (injHalf hx hu f) (injHalf hy hv e)))
    · exact (bad (injHalf hx hv f) (injHalf hy hu e)).elim
    · exact (bad (injHalf hx hv e) (injHalf hy hu f)).elim
    · exact Prod.ext rfl (Subtype.ext (Prod.ext (injHalf hx hu e) (injHalf hy hv f)))
  · rintro z ⟨h1,h2,h3⟩
    obtain ⟨x,⟨hx,ex'⟩,_⟩ := fundamentalDomain z.1
    obtain ⟨y,⟨hy,ey'⟩,_⟩ := fundamentalDomain z.2
    have xy : x ≠ y := fun h => h3 (ex'.symm.trans ((congrArg q h).trans ey'))
    rcases lt_or_gt_of_ne xy with h|h
    · have pos : 0 < x := hx.1.lt_of_ne (by rintro rfl; exact h1 ex'.symm)
      exact ⟨(false,⟨(y,x),hx.1,h.le,hy.2.le⟩),⟨pos,h,hy.2⟩,Prod.ext ex' ey'⟩
    · have pos : 0 < y := hy.1.lt_of_ne (by rintro rfl; exact h2 ey'.symm)
      exact ⟨(true,⟨(x,y),hy.1,h.le,hx.2.le⟩),⟨pos,h,hx.2⟩,Prod.ext ex' ey'⟩

lemma assemble (prev : TorusExample.result) : computation := by
  obtain ⟨_,h,hU,hY,axes,xy,ny,_⟩ := prev
  refine ⟨h,facePartition,orientedSquare,hU,hY,axes,?_,xy,ny,?_,counts h,
    evaluateSquare ℤ,evaluateSquare (ZMod 2),by decide⟩
  · intro v
    simp [normal,area,ex,ey]
  · intro z
    exact ⟨z.1,z.2,by ext <;> simp [ex,ey]⟩

theorem quotientCircles : computation := assemble orderedCircles

end JointTopology.TorusExample.Direct
