import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SubdivisionTools
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SubdivisionTransport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SubdivisionProductTri

noncomputable section
namespace IndexGeometry.TOP08.Subdivision
open Set Structures SimpleSpec Filter Topology Classical
open scoped Manifold ContDiff unitInterval
open SmoothManifolds.ModelData
namespace Product
open Assembly Refinement Admissibility
set_option maxHeartbeats 1200000
open PolyMetric
section Strip
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def slab (E : Type) := (univ : Set E) ×ˢ Icc (0:ℝ) 1

/-- Reflect in the last coordinate, leaving the coordinates of the base fixed. -/
def upperSplit (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Reflection.Split (E × ℝ) := by
  let l := ContinuousLinearMap.snd ℝ E ℝ
  let B := l.smulRight ((0,1) : E × ℝ)
  let A := ContinuousLinearMap.id ℝ (E × ℝ) - B
  refine ⟨{x | 0 ≤ l x},{x | l x ≤ 0},isClosed_le continuous_const l.continuous,
    isClosed_le l.continuous continuous_const,uniqueDiffOn_convex
      (convex_halfSpace_ge l.isLinear 0) ?_,convex_halfSpace_le l.isLinear 0,?_,?_,A,B,
    sub_add_cancel _ _,?_,?_⟩
  · exact ⟨(0,1),mem_interior_iff_mem_nhds.mpr
      (l.continuous.continuousAt.preimage_mem_nhds (Ici_mem_nhds zero_lt_one))⟩
  · exact ⟨(0,-1),mem_interior_iff_mem_nhds.mpr
      (l.continuous.continuousAt.preimage_mem_nhds (Iic_mem_nhds neg_one_lt_zero))⟩
  · exact eq_univ_of_forall fun x => le_total 0 (l x)
  · intro j x hx
    change 0 ≤ l x - l x * 1 + Reflection.b j * (l x * 1)
    simp only [mul_one,sub_self,zero_add]
    exact mul_nonneg_of_nonpos_of_nonpos (by unfold Reflection.b; simp) hx
  · intro j x hx hy
    have z : l x = 0 := le_antisymm hy hx
    simp [A,B,z]

lemma lowerExtend {x : E × ℝ} {f : E × ℝ → F} (lt : x.2 < 1)
    (h : ∀ᶠ y in 𝓝[slab E] x, ContDiffWithinAt ℝ ∞ f (slab E) y) :
    ∃ p, ContDiff ℝ ∞ p ∧ p =ᶠ[𝓝[slab E] x] f := by
  let D := upperSplit E
  have m (z : E × ℝ) (hz : z.2 < 1) : slab E ∈ 𝓝[D.U] z := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (continuous_snd.continuousAt.preimage_mem_nhds (Iio_mem_nhds hz))] with w hw hw'
    exact ⟨trivial,hw,le_of_lt hw'⟩
  have c : ∀ᶠ y in 𝓝[D.U] x, ContDiffWithinAt ℝ ∞ f D.U y := by
    filter_upwards [h.filter_mono (nhdsWithin_le_of_mem (m x lt)),
      mem_nhdsWithin_of_mem_nhds (continuous_snd.continuousAt.preimage_mem_nhds
        (Iio_mem_nhds lt))] with y hy hy'
    exact hy.mono_of_mem_nhdsWithin (m _ hy')
  obtain ⟨p,cp,hp,ep⟩ := Reflection.localize c
  have a : Reflection.Good D p := ⟨cp,hp⟩
  refine ⟨Reflection.extend D 0 p,contDiff_infty.mpr (fun n => Reflection.smooth n a 0),?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds ep] with y hy he
  exact (Reflection.upper D 0 p hy.2.1).trans he

/-- Extend the germ along the closed strip. At the top, first reverse height. -/
lemma slabExtend {x : E × ℝ} {f : E × ℝ → F} (_hx : x ∈ slab E)
    (h : ∀ᶠ y in 𝓝[slab E] x, ContDiffWithinAt ℝ ∞ f (slab E) y) :
    ∃ p, ContDiff ℝ ∞ p ∧ p =ᶠ[𝓝[slab E] x] f := by
  by_cases lt : x.2 < 1
  · exact lowerExtend lt h
  let r := fun y : E × ℝ => (y.1,1-y.2)
  have rr (y) : r (r y) = y := by simp [r]
  have cr : ContDiff ℝ ∞ r := by unfold r; fun_prop
  have mr : MapsTo r (slab E) (slab E) :=
    fun y hy => ⟨trivial,sub_nonneg.mpr hy.2.2,sub_le_self _ hy.2.1⟩
  have tr (y) := (cr.continuous.continuousWithinAt (x := y)).tendsto_nhdsWithin mr
  have t := tr (r x)
  rw [rr] at t
  obtain ⟨p,cp,ep⟩ := lowerExtend (f := f ∘ r) (x := r x)
    (by change 1 - x.2 < 1; linarith) ((t.eventually h).mono fun y hy =>
      hy.comp y cr.contDiffAt.contDiffWithinAt mr)
  refine ⟨p ∘ r,cp.comp cr,?_⟩
  filter_upwards [(tr x).eventually ep] with y hy
  simpa [Function.comp,rr] using hy

omit [FiniteDimensional ℝ E] in
lemma slabInterior {x : E × ℝ} : x ∈ interior (slab E) ↔ x.2 ∈ Ioo (0:ℝ) 1 := by
  rw [slab,interior_prod_eq,interior_univ,interior_Icc]
  exact and_iff_right trivial
end Strip

section Inverse
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s : Set E} {t : Set F} {f : E → F} {g : F → E} {x : E}

/-- Differentiate a local left inverse on a set of unique differentiability. -/
lemma inverseDerivative (h : UniqueDiffWithinAt ℝ s x)
    (df : DifferentiableWithinAt ℝ f s x)
    (dg : DifferentiableWithinAt ℝ g t (f x))
    (m : MapsTo f s t) (e : g ∘ f =ᶠ[𝓝[s] x] id) (hx : x ∈ s) :
    Function.Injective (fderivWithin ℝ f s x) ∧ Function.Surjective (fderivWithin ℝ g t (f x)) := by
  have hd := dg.hasFDerivWithinAt.comp x df.hasFDerivWithinAt m
  have hid : HasFDerivWithinAt id (ContinuousLinearMap.id ℝ E) s x :=
    (hasFDerivAt_id _).hasFDerivWithinAt
  have eq := h.eq hd (hid.congr_of_eventuallyEq e (e.eq_of_nhdsWithin hx))
  have li : Function.LeftInverse (fderivWithin ℝ g t (f x)) (fderivWithin ℝ f s x) :=
    fun v => DFunLike.congr_fun eq v
  exact ⟨li.injective,li.surjective⟩

lemma interiorOfSurj (dt : DifferentiableWithinAt ℝ f s x)
    (m : MapsTo f s t) (sur : Function.Surjective (fderivWithin ℝ f s x))
    (cv : Convex ℝ t) (cl : IsClosed t) (ne : (interior t).Nonempty)
    (hx : x ∈ interior s) : f x ∈ interior t := by
  have nh := mem_interior_iff_mem_nhds.mp hx
  rw [fderivWithin_of_mem_nhds nh] at sur
  exact (dt.differentiableAt nh).mem_interior_convex_of_surjective_fderiv nh cv cl ne m sur
end Inverse

variable {B M : Geometry.Space}

/-- The given product identification and its inverse on the closed strip. -/
structure Cylinder (B M : Geometry.Space) where
  closed : Geometry.ClosedSpace B
  e : M ≃ₜ B × I
  forward : ContMDiff M.model (B.model.prod 𝓘(ℝ)) ∞ (fun x => ((e x).1,(e x).2.val))
  g : B × ℝ → M
  back : ContMDiffOn (B.model.prod 𝓘(ℝ)) M.model ∞ g (slab B)
  inv : ∀ x : B × I, g (x.1,x.2.val) = e.symm x

namespace Cylinder
variable (C : Cylinder B M)
def read (b : B) (x : M) : Euclidean B.dim × ℝ :=
  (extChartAt B.model b (C.e x).1,(C.e x).2.val)
def write (b : B) (z : Euclidean B.dim × ℝ) : M :=
  C.g ((extChartAt B.model b).symm z.1,z.2)

lemma recover (y : B × ℝ) (hy : y ∈ slab B) :
    C.e (C.g y) = (y.1,⟨y.2,hy.2⟩) := by
  rw [show C.g y = _ from C.inv (y.1,⟨y.2,hy.2⟩),C.e.apply_symm_apply]

lemma readSmooth (x : M) :
    ContMDiffAt M.model 𝓘(ℝ, Euclidean B.dim × ℝ) ∞ (C.read (C.e x).1) x :=
  ((contMDiffAt_extChartAt' («I» := B.model) (mem_chart_source _ (C.e x).1)).comp x
    (C.forward x).fst).prodMk_space (C.forward x).snd

lemma writeRead (x : M) :
    C.write (C.e x).1 ∘ C.read (C.e x).1 =ᶠ[𝓝 x] id := by
  let b := (C.e x).1
  filter_upwards [(C.e.continuous.fst.continuousAt (x := x)).preimage_mem_nhds
    (extChartAt_source_mem_nhds («I» := B.model) b)] with y hy
  change C.g ((extChartAt B.model b).symm (extChartAt B.model b (C.e y).1),(C.e y).2.val) = y
  rw [(extChartAt B.model b).left_inv hy,C.inv,C.e.symm_apply_apply]

include C in
lemma targetNhds (b : B) :
    (extChartAt B.model b).target ∈ 𝓝 (extChartAt B.model b b) := by
  apply mem_interior_iff_mem_nhds.mp
  rw [← ModelWithCorners.isInteriorPoint_iff,
    ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  change b ∉ B.model.boundary B
  rw [C.closed.2]
  simp

lemma writeSmooth (b : B) (z : Euclidean B.dim × ℝ)
    (hz : z.1 ∈ interior (extChartAt B.model b).target) (hs : z ∈ slab _) :
    ContMDiffWithinAt 𝓘(ℝ, Euclidean B.dim × ℝ) M.model ∞ (C.write b) (slab _) z := by
  have d : ContMDiffAt 𝓘(ℝ,Euclidean B.dim) B.model ∞ (extChartAt B.model b).symm z.1 :=
    (contMDiffOn_extChartAt_symm b).contMDiffAt (mem_interior_iff_mem_nhds.mp hz)
  have q : ContMDiffAt 𝓘(ℝ,Euclidean B.dim × ℝ) (B.model.prod 𝓘(ℝ)) ∞
      (fun w => ((extChartAt B.model b).symm w.1,w.2)) z :=
    (d.comp z (contDiffAt_fst.contMDiffAt)).prodMk contDiffAt_snd.contMDiffAt
  exact (C.back _ ⟨trivial,hs.2⟩).comp z q.contMDiffWithinAt (fun w hw => ⟨trivial,hw.2⟩)
end Cylinder

namespace Cylinder
variable (C : Cylinder B M)

/-- Compare the preferred chart with the base chart times height. The two relative
derivatives are inverses even at the ends. Surjectivity detects interior points,
and reflection gives the ambient smooth extension with the same derivative. -/
lemma chart (x : M) :
    let b := (C.e x).1
    let z := C.read b x
    (M.model.IsInteriorPoint x ↔ z.2 ∈ Ioo (0:ℝ) 1) ∧
    ∃ p : Euclidean B.dim × ℝ → Euclidean M.dim, ContDiff ℝ ∞ p ∧
      Function.Injective (fderiv ℝ p z) ∧
      p =ᶠ[𝓝[slab _] z] (extChartAt M.model x) ∘ C.write b := by
  intro b z
  let U := slab (Euclidean B.dim)
  let V := range M.model
  let a := extChartAt M.model x
  let c := extChartAt B.model b
  let f := a ∘ C.write b
  let g := C.read b ∘ a.symm
  have zu : z ∈ U := ⟨trivial,(C.e x).2.property⟩
  have w : C.write b z = x := (C.writeRead x).eq_of_nhds
  have h : f z = a x := congrArg a w
  have av : a x ∈ V := ⟨_,rfl⟩
  have ng : g (a x) = z := congrArg (C.read b) (a.left_inv (mem_extChartAt_source x))
  have n : ∀ᶠ y in 𝓝[U] z, y.1 ∈ interior c.target :=
    mem_nhdsWithin_of_mem_nhds (continuous_fst.continuousAt.preimage_mem_nhds
      (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr (C.targetNhds b))))
  have dz := C.writeSmooth b z (n.self_of_nhdsWithin zu) zu
  have ns : ∀ᶠ y in 𝓝[U] z, C.write b y ∈ (chartAt (TOP05.Collars.CSpace M) x).source :=
    dz.continuousWithinAt.preimage_mem_nhdsWithin
      ((chartAt _ x).open_source.mem_nhds (by rw [w]; exact mem_chart_source _ _))
  have df : ∀ᶠ y in 𝓝[U] z, ContDiffWithinAt ℝ ∞ f U y := by
    filter_upwards [n,ns,self_mem_nhdsWithin] with y hy sy my
    exact contMDiffWithinAt_iff_contDiffWithinAt.mp
      ((contMDiffAt_extChartAt' («I» := M.model) sy).comp_contMDiffWithinAt y
        (C.writeSmooth b y hy my))
  have dg : DifferentiableWithinAt ℝ g V (a x) :=
    (contMDiffWithinAt_iff_contDiffWithinAt.mp ((C.readSmooth x).comp_contMDiffWithinAt_of_eq
      (contMDiffWithinAt_extChartAt_symm_range x (a.map_source (mem_extChartAt_source x)))
      (a.left_inv (mem_extChartAt_source x)))).differentiableWithinAt (by simp)
  have mf : MapsTo f U V := fun _ _ => ⟨_,rfl⟩
  have mg : MapsTo g V U := fun _ _ => ⟨trivial,Subtype.property _⟩
  have gf : g ∘ f =ᶠ[𝓝[U] z] id := by
    filter_upwards [n,ns,self_mem_nhdsWithin] with y hy sy my
    have sy' : C.write b y ∈ a.source := by rw [extChartAt_source]; exact sy
    change C.read b (a.symm (a (C.write b y))) = y
    rw [a.left_inv sy']
    unfold read write
    rw [C.recover _ ⟨trivial,my.2⟩]
    exact Prod.ext (c.right_inv (interior_subset hy)) rfl
  have fg : f ∘ g =ᶠ[𝓝[V] (a x)] id := by
    change _ =ᶠ[𝓝[range M.model] (extChartAt M.model x x)] _
    rw [← map_extChartAt_nhds («I» := M.model) x]
    apply eventually_map.mpr
    filter_upwards [C.writeRead x,extChartAt_source_mem_nhds («I» := M.model) x] with y hy sy
    change a (C.write b (C.read b (a.symm (a y)))) = a y
    rw [a.left_inv sy]
    exact congrArg a hy
  have cv : Convex ℝ U := convex_univ.prod (convex_Icc _ _)
  have cl : IsClosed U := isClosed_univ.prod isClosed_Icc
  have ne : (interior U).Nonempty :=
    ⟨(0,1/2),slabInterior.mpr (by norm_num)⟩
  have du := uniqueDiffOn_convex cv ne z zu
  have dv := M.model.uniqueDiffOn _ av
  have d := (df.self_of_nhdsWithin zu).differentiableWithinAt (by simp)
  have one := inverseDerivative du d (show DifferentiableWithinAt ℝ g V (f z) by rwa [h]) mf gf zu
  have two := inverseDerivative dv dg (show DifferentiableWithinAt ℝ f U (g (a x)) by rwa [ng]) mg fg av
  rw [h] at one
  rw [ng] at two
  constructor
  · rw [← slabInterior]
    constructor
    · intro hi
      rw [← ng]
      exact interiorOfSurj dg mg one.2 cv cl ne hi
    · intro hi
      change a x ∈ interior V
      rw [← h]
      exact interiorOfSurj d mf two.2 M.model.convex_range M.model.isClosed_range
        M.model.nonempty_interior hi
  obtain ⟨p,cp,ep⟩ := slabExtend zu df
  refine ⟨p,cp,?_,ep⟩
  have eq : fderiv ℝ p z = fderivWithin ℝ f U z :=
    du.eq (((cp.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt).congr_of_eventuallyEq
      ep.symm (ep.symm.eq_of_nhdsWithin zu)) d.hasFDerivWithinAt
  rw [eq]; exact one.1

lemma ends : Ends M {x | (C.e x).2 = 0} := by
  have cl : IsClosed {x | (C.e x).2 = 0} := isClosed_eq C.e.continuous.snd continuous_const
  constructor
  · intro x hx
    change M.model.IsBoundaryPoint x
    rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint]
    intro h
    have t : 0 < (C.e x).2.val := ((C.chart x).1.mp h).1
    change (C.e x).2 = 0 at hx
    rw [hx] at t
    exact (lt_irrefl (0:ℝ)) t
  refine ⟨cl.preimage continuous_subtype_val,?_⟩
  have eq : (Subtype.val ⁻¹' {x | (C.e x).2 = 0} : Set ↥(M.model.boundary M)) =
      {x | (C.e x.val).2.val < 1} := by
    ext x
    change (C.e x.val).2 = 0 ↔ _
    constructor
    · intro h; simp [h]
    intro h
    apply Subtype.ext
    apply le_antisymm _ (C.e x.val).2.property.1
    by_contra! pos
    exact ((M.model.isBoundaryPoint_iff_not_isInteriorPoint x.val).mp x.property)
      ((C.chart x.val).1.mpr ⟨pos,h⟩)
  rw [eq]
  exact isOpen_lt (continuous_subtype_val.comp (C.e.continuous.snd.comp continuous_subtype_val))
    continuous_const

open TOP05.Collars in
/-- Change from preferred coordinates to a chart of the smooth atlas.
The derivative identity holds on the model range by unique differentiability. -/
lemma changePatch {a : Patch M (Euclidean M.dim)}
    (ha : a ∈ patches M.presentation.smoothStructure.val) {x : M} (hx : x ∈ a.dom) :
    ∃ k : Euclidean M.dim → Euclidean M.dim,
      (∀ᶠ y in 𝓝 (extChartAt M.model x x), ContDiffAt ℝ ∞ k y) ∧
      Function.Injective (fderiv ℝ k (extChartAt M.model x x)) ∧
      ∀ᶠ y in 𝓝 x, k (extChartAt M.model x y) = a.coord y := by
  obtain ⟨c,hc,rfl⟩ := ha
  let d := chartAt (CSpace M) x
  let e := extChartAt M.model x
  have hd := M.compatible (chart_mem_atlas _ x)
  have xd := mem_chart_source (CSpace M) x
  have t : Change e (TOP05.Collars.coords c) x := by
    rw [show ⇑e = TOP05.Collars.coords d from funext (ext_value x)]
    exact SmoothManifolds.chartContDiffAt_of_compatible
      (M.presentation.smoothStructure.property.1.2 d hd c hc) xd hx
  have s : Change (TOP05.Collars.coords c) e x := by
    rw [show ⇑e = TOP05.Collars.coords d from funext (ext_value x)]
    exact SmoothManifolds.chartContDiffAt_of_compatible
      (M.presentation.smoothStructure.property.1.2 c hc d hd) hx xd
  obtain ⟨U,ou,mu,k,ck,ek⟩ := t
  obtain ⟨T,ot,mt,q,cq,eq⟩ := s
  refine ⟨k,?_,?_,ek⟩
  · filter_upwards [ou.mem_nhds mu] with y hy
    exact ck.contDiffAt (ou.mem_nhds hy)
  have agree : q ∘ k =ᶠ[𝓝[range M.model] (e x)] id := by
    rw [← map_extChartAt_nhds («I» := M.model) x]
    apply eventually_map.mpr
    filter_upwards [ek,eq] with y hy hz
    exact (congrArg q hy).trans hz
  have dk := (ck.contDiffAt (ou.mem_nhds mu)).differentiableAt (by simp)
  have dq : DifferentiableAt ℝ q (k (e x)) := by
    rw [ek.eq_of_nhds]
    exact (cq.contDiffAt (ot.mem_nhds mt)).differentiableAt (by simp)
  have mem : e x ∈ range M.model := ⟨_,rfl⟩
  have der := (M.model.uniqueDiffOn _ mem).eq
    (dq.hasFDerivAt.comp (e x) dk.hasFDerivAt).hasFDerivWithinAt
    ((hasFDerivAt_id _).hasFDerivWithinAt.congr_of_eventuallyEq agree
      (agree.eq_of_nhdsWithin mem))
  exact Function.Injective.of_comp (f := fderiv ℝ q (k (e x)))
    (g := fderiv ℝ k (e x)) (show Function.Injective
      ((fderiv ℝ q (k (e x))).comp (fderiv ℝ k (e x))) by rw [der]; exact Function.injective_id)

lemma localPatch {a : Patch M (Euclidean M.dim)}
    (ha : a ∈ patches M.presentation.smoothStructure.val) {x : M} (hx : x ∈ a.dom) :
    let b := (C.e x).1
    let z := C.read b x
    ∃ p : Euclidean B.dim × ℝ → Euclidean M.dim,
      (∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ p y) ∧ Function.Injective (fderiv ℝ p z) ∧
      p =ᶠ[𝓝[slab _] z] a.coord ∘ C.write b := by
  intro b z
  obtain ⟨p,cp,ip,ep⟩ := (C.chart x).2
  obtain ⟨k,ck,ik,ek⟩ := changePatch ha hx
  have zu : z ∈ slab _ := ⟨trivial,(C.e x).2.property⟩
  have w : C.write b z = x := (C.writeRead x).eq_of_nhds
  have e : p z = extChartAt M.model x x :=
    (ep.eq_of_nhdsWithin zu).trans (congrArg _ w)
  rw [← e] at ck ik
  refine ⟨k ∘ p,?_,?_,?_⟩
  · filter_upwards [cp.continuous.continuousAt.eventually ck] with y hy
    exact hy.comp y cp.contDiffAt
  · rw [fderiv_comp z (ck.self_of_nhds.differentiableAt (by simp))
      (cp.differentiable (by simp) z)]
    exact ik.comp ip
  have d := (C.writeSmooth b z (mem_interior_iff_mem_nhds.mpr (C.targetNhds b)) zu).continuousWithinAt
  have dw : Tendsto (C.write b) (𝓝[slab _] z) (𝓝 x) := by rw [← w]; exact d
  filter_upwards [ep,dw.eventually ek] with y hy ey
  exact (congrArg k hy).trans ey
end Cylinder

variable {V : Type} {L : Structures.Complex V} {S s : Finset V}

def panel (S s : Finset V) := (coords S '' faceSet s) ×ˢ Icc (0:ℝ) 1
def block (L : Structures.Complex V) (S : Finset V) :=
  range (R (K := L) S) ×ˢ Icc (0:ℝ) 1

lemma crop {A : Set (↥S → ℝ)} (h : Refinement.Poly (A ×ˢ Icc (-1:ℝ) 1)) :
    Refinement.Poly (A ×ˢ Icc (0:ℝ) 1) := by
  have seg : Refinement.Poly (Icc (0:ℝ) 1) := by
    have t := poly_hull ({0,1} : Finset ℝ)
    simpa [hull,convexHull_pair,segment_eq_Icc zero_le_one] using t
  have pw : Piecewise (A ×ˢ Icc (-1:ℝ) 1) Prod.snd := by
    obtain ⟨T,ft,et⟩ := h
    exact ⟨T,ft,et,fun _ _ => ⟨(LinearMap.snd ℝ _ _).toAffineMap,fun _ _ => rfl⟩⟩
  have eq : (A ×ˢ Icc (-1:ℝ) 1) ∩ Prod.snd ⁻¹' Icc 0 1 = A ×ˢ Icc 0 1 :=
    Set.ext fun z => ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
      ⟨⟨h.1,le_trans (by norm_num) h.2.1,h.2.2⟩,h.2⟩⟩
  rw [← eq]
  exact inverseImage _ _ _ _ _ pw seg

/-- Refine the finite family of closed prisms together with the bottom.
The centroid determines a containing prism for each nonempty simplex. -/
lemma mesh (fin : L.faces.Finite) (S : Finset V) :
    ∃ K : Mesh (Plane S), space K = block L S ∧ Respects K (tube L S 0) ∧
      ∀ s ∈ K.faces, ∃ t ∈ L.faces, hull s ⊆ panel S t := by
  let D := insert (tube L S 0) (panel S '' L.faces)
  have fam : Family (block L S) D := by
    refine ⟨crop (tube_poly fin S zero_le_one),(fin.image _).insert _,?_⟩
    rintro _ (rfl|⟨t,ht,rfl⟩)
    · exact ⟨tube_poly fin S le_rfl,prod_mono Subset.rfl
        (Icc_subset_Icc (by simp) zero_le_one)⟩
    exact ⟨crop (prism_poly _ _ zero_le_one),prod_mono (by
      rintro _ ⟨v,hv,rfl⟩
      exact ⟨⟨v,mem_iUnion₂.mpr ⟨t,ht,hv⟩⟩,rfl⟩) Subset.rfl⟩
  obtain ⟨K,sk,res⟩ := common _ _ _ fam
  refine ⟨K,sk,(res _ (Or.inl rfl)).1,?_⟩
  intro s hs
  by_cases ne : s.Nonempty
  · have z := sk.subset (in_space hs (s.centroid_mem_convexHull ne))
    obtain ⟨y,hy⟩ := z.1
    obtain ⟨t,ht,yt⟩ := mem_iUnion₂.mp y.property
    exact ⟨t,ht,hull_of_centroid_mem (res _ (Or.inr ⟨t,ht,rfl⟩)).1 hs ne
      ⟨⟨y.val,yt,hy⟩,z.2⟩⟩
  · exact ⟨∅,L.empty,by simp [Finset.not_nonempty_iff_eq_empty.mp ne,hull]⟩

variable {b : Triangulation L B} {d : (↥S → ℝ) → ↥(realization L)}
  {z : Plane S}

lemma panelFace (hs : s ∈ L.faces) (sub : s ⊆ S) (left : Function.LeftInverse d (R S))
    (hz : z ∈ panel S s) :
    (d z.1).val ∈ faceSet s ∧ coords s (d z.1).val = cut sub z := by
  obtain ⟨v,hv,ev⟩ := hz.1
  let y : ↥(realization L) := ⟨v,mem_iUnion₂.mpr ⟨s,hs,hv⟩⟩
  have e : d z.1 = y := by rw [← ev]; exact left y
  rw [e]
  exact ⟨hv,funext fun i => congrFun ev ⟨i.val,sub i.property⟩⟩

/-- In the base chart times height the derivative separates into the differential
of the base simplex on mass-zero vectors and the identity on height. -/
lemma baseRank (reg : RegularTri B L b) (hs : s ∈ L.faces) (sub : s ⊆ S)
    (left : Function.LeftInverse d (R S)) (hz : z ∈ panel S s) :
    let c := extChartAt B.model (b (d z.1))
    ∃ q : Plane S → Euclidean B.dim × ℝ,
      (∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ q w) ∧ InjOn (fderiv ℝ q z) (directions (panel S s)) ∧
      ∀ᶠ w in 𝓝[panel S s] z, q w ∈ slab _ ∧ c.symm (q w).1 = b (d w.1) ∧
        (q w).2 = w.2 ∧ (q w).1 = c (b (d w.1)) := by
  intro c
  let x := b (d z.1)
  let a := chartAt (TOP05.Collars.CSpace B) x
  have face := fun {w} (hw : w ∈ panel S s) => panelFace hs sub left hw
  obtain ⟨U,ou,xu,k,dk,ik,ek⟩ := reg.2 s hs _
    ⟨a,B.compatible (chart_mem_atlas _ x),rfl⟩ _ (face hz).1 (mem_chart_source _ x)
  change coords s (d z.1).val ∈ U at xu
  change InjOn (fderiv ℝ k (coords s (d z.1).val)) _ at ik
  rw [(face hz).2] at xu ik
  let l := ContinuousLinearMap.snd ℝ (↥S → ℝ) ℝ
  let q := fun w => (k (cut sub w),l w)
  have near := (cut sub).continuous.continuousAt.preimage_mem_nhds (x := z) (ou.mem_nhds xu)
  refine ⟨q,?_,?_,?_⟩
  · filter_upwards [near] with w hw
    exact ((dk.contDiffAt (ou.mem_nhds hw)).comp w (cut sub).contDiff.contDiffAt).prodMk
      l.contDiff.contDiffAt
  · have kd := (dk.contDiffAt (ou.mem_nhds xu)).differentiableAt (by simp)
    have der : fderiv ℝ q z = ((fderiv ℝ k (cut sub z)).comp (cut sub)).prod l :=
      ((kd.hasFDerivAt.comp z (cut sub).hasFDerivAt).prodMk l.hasFDerivAt).fderiv
    have inc : panel S s ⊆ prism S s 1 :=
      prod_mono Subset.rfl (Icc_subset_Icc (by norm_num) le_rfl)
    rw [der]
    intro v hv w hw he
    obtain ⟨sv,v0⟩ := cut_dir sub (directions_mono inc hv)
    obtain ⟨sw,w0⟩ := cut_dir sub (directions_mono inc hw)
    have eq : cut sub v = cut sub w := ik sv sw (congrArg Prod.fst he)
    have h2 := congrArg Prod.snd he
    refine Prod.ext (funext fun i => ?_) h2
    by_cases hi : i.val ∈ s
    · exact congrFun eq ⟨i.val,hi⟩
    rw [v0 i hi,w0 i hi]
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds near] with w hw hu
  have m : coords s (d w.1).val ∈ U := by rwa [(face hw).2]
  obtain ⟨ma,e⟩ := ek _ (face hw).1 m
  have he : (q w).1 = c (b (d w.1)) := by
    change k (cut sub w) = _
    rw [← (face hw).2]
    exact e.trans (TOP05.Collars.ext_value x _).symm
  refine ⟨⟨trivial,hw.2⟩,?_,rfl,he⟩
  rw [he]
  exact c.left_inv (by rw [extChartAt_source]; exact ma)

/-- Compose the base parametrization with the ambient extension in the chosen chart. -/
lemma panelRank (C : Cylinder B M) (reg : RegularTri B L b) (hs : s ∈ L.faces) (sub : s ⊆ S)
    (left : Function.LeftInverse d (R S)) (hz : z ∈ panel S s)
    {a : Patch M (Euclidean M.dim)} (ha : a ∈ patches M.presentation.smoothStructure.val)
    (hx : param b C.g d z ∈ a.dom) :
    RegularAt (panel S s) (a.coord ∘ param b C.g d) z := by
  obtain ⟨q,dq,iq,eq⟩ := baseRank reg hs sub left hz
  let x := param b C.g d z
  have ex : C.e x = (b (d z.1),⟨z.2,hz.2⟩) := C.recover _ ⟨trivial,hz.2⟩
  have ez : C.read (C.e x).1 x = q z := by
    unfold Cylinder.read
    rw [ex]
    have h := eq.self_of_nhdsWithin hz
    exact Prod.ext h.2.2.2.symm h.2.2.1.symm
  obtain ⟨p,dp,ip,ep⟩ := C.localPatch ha (x := x) hx
  rw [ez] at dp ip ep
  have t : Tendsto q (𝓝[panel S s] z) (𝓝[slab _] (q z)) :=
    tendsto_nhdsWithin_iff.mpr ⟨dq.self_of_nhds.continuousAt.continuousWithinAt,
      eq.mono fun _ h => h.1⟩
  refine ⟨p ∘ q,⟨?_,?_⟩,?_⟩
  · filter_upwards [dq,dq.self_of_nhds.continuousAt.eventually dp] with w hw hp
    exact hp.comp w hw
  · filter_upwards [eq,t.eventually ep] with w hw he
    rw [Function.comp_apply,Function.comp_apply,he,Function.comp_apply,Cylinder.write,ex]
    exact congrArg a.coord (congrArg C.g (Prod.ext hw.2.1 hw.2.2.1)).symm
  rw [fderiv_comp _ (dp.self_of_nhds.differentiableAt (by simp))
    (dq.self_of_nhds.differentiableAt (by simp))]
  exact fun _ hv _ hw e => iq hv hw (ip e)

variable {K : Mesh (Plane S)}

lemma parametrization (C : Cylinder B M) (b : Triangulation L B)
    (left : Function.LeftInverse d (R S)) (emb : IsEmbedding (R (K := L) S))
    (sk : space K = block L S) :
    ContinuousOn (param b C.g d) (space K) ∧
    ∃ h : Triangulation K.toComplex M, ∀ x, h x = param b C.g d (eval K x.val) := by
  let f := param b C.g d
  let u := fun y : M => (R S (b.symm (C.e y).1),(C.e y).2.val)
  have uf (w : Plane S) (mw : w ∈ space K) : u (f w) = w := by
    have m := sk.subset mw
    unfold u f param
    rw [C.recover _ ⟨trivial,m.2⟩]
    exact Prod.ext ((congrArg (R S) (b.symm_apply_apply _)).trans
      (left.rightInvOn_range m.1)) rfl
  have fu (y : M) : f (u y) = y := by
    unfold f param u
    dsimp only
    rw [left _,b.apply_symm_apply,C.inv,C.e.symm_apply_apply]
  have cd : ContinuousOn (fun w : Plane S => d w.1) (space K) := by
    apply emb.isInducing.continuousOn_iff.mpr
    exact continuous_fst.continuousOn.congr (fun w hw => left.rightInvOn_range (sk.subset hw).1)
  have cf : ContinuousOn f (space K) :=
    C.back.continuousOn.comp ((b.continuous.comp_continuousOn cd).prodMk
      continuous_snd.continuousOn) (fun w hw => ⟨trivial,(sk.subset hw).2⟩)
  let q := fun x : ↥(realization K.toComplex) => f (eval K x.val)
  have mv (x : ↥(realization K.toComplex)) : eval K x.val ∈ space K :=
    (eval_space K).subset ⟨_,x.property,rfl⟩
  have bij : Function.Bijective q := by
    constructor
    · intro x y h
      have he := congrArg u h
      change u (f (eval K x.val)) = u (f (eval K y.val)) at he
      rw [uf _ (mv x),uf _ (mv y)] at he
      exact Subtype.ext (eval_inj K x.property y.property he)
    intro y
    have my : u y ∈ space K := sk.symm.subset ⟨mem_range_self _,(C.e y).2.property⟩
    obtain ⟨v,hv,ev⟩ := (eval_space K).symm.subset my
    exact ⟨⟨v,hv⟩,(congrArg f ev).trans (fu y)⟩
  have ce : Continuous (eval K) := by
    change Continuous (fun x => eval K x)
    simp only [eval,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply]
    fun_prop
  letI : CompactSpace ↥(realization K.toComplex) :=
    isCompact_iff_compactSpace.mp (compact_real K.fin)
  exact ⟨cf,Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective q bij)
    (cf.comp_continuous (ce.comp continuous_subtype_val) mv),fun _ => rfl⟩

/-- Pull the extensions on prisms back to simplex coordinates by barycentric evaluation. -/
lemma regular (C : Cylinder B M) (reg : RegularTri B L b)
    (sub : ∀ t ∈ L.faces, t ⊆ S) (left : Function.LeftInverse d (R S))
    (pan : ∀ s ∈ K.faces, ∃ t ∈ L.faces, hull s ⊆ panel S t)
    (cf : ContinuousOn (param b C.g d) (space K))
    {h : Triangulation K.toComplex M} (eh : ∀ x, h x = param b C.g d (eval K x.val)) :
    SmoothTriangulation (patches M.presentation.smoothStructure.val) K.toComplex h := by
  intro s hs a ha x hx ax
  let f := param b C.g d
  let z := eval K x.val
  have hz : z ∈ hull s := (eval_hull (K := K) hs).subset ⟨_,hx,rfl⟩
  obtain ⟨t,ht,inc⟩ := pan s hs
  rw [eh] at ax
  obtain ⟨p,⟨dp,ep⟩,ip⟩ := (panelRank C reg ht (sub t ht) left (inc hz) ha ax).restrict
    inc EventuallyEq.rfl
  have near : ∀ᶠ w in 𝓝[hull s] z, f w ∈ a.dom :=
    (cf.mono (in_space hs) _ hz).preimage_mem_nhdsWithin ((base_chart ha).1.mem_nhds ax)
  have nb : Tendsto (baryMap s) (𝓝 (coords s x.val)) (𝓝 z) := by
    unfold z
    rw [← bary_face hs hx]
    exact (baryMap s).continuous.continuousAt
  obtain ⟨U,hu,ou,mu⟩ := mem_nhds_iff.mp (nb.eventually
    (dp.and (eventually_nhdsWithin_iff.mp (near.and ep))))
  refine ⟨U,ou,mu,p ∘ baryMap s,?_,?_,?_⟩
  · exact fun w hw => ((hu hw).1.comp w (baryMap s).contDiff.contDiffAt).contDiffWithinAt
  · change InjOn (fderiv ℝ (p ∘ baryMap s) (coords s x.val)) _
    rw [fderiv_comp _ ((hu mu).1.differentiableAt (by simp)) (baryMap s).differentiableAt,
      (baryMap s).fderiv,bary_face hs hx]
    intro v hv w hw e
    have eq := ip (bary_dir s hv) (bary_dir s hw) e
    rw [bary_apply,bary_apply] at eq
    exact funext fun i => (K.indep s hs).eq_of_sum_eq_sum
      (show ∑ j, v j = ∑ j, w j from Eq.trans hv (Eq.symm hw)) eq i (Finset.mem_univ _)
  intro y hy uy
  have hy' : eval K y.val ∈ hull s := (eval_hull hs).subset ⟨_,hy,rfl⟩
  have H := (hu (show coords s y.val ∈ U from uy)).2
  rw [bary_face hs hy] at H
  change h y ∈ a.dom ∧ p (baryMap s (coords s y.val)) = a.coord (h y)
  rw [eh,bary_face hs hy]
  exact ⟨(H hy').1,(H hy').2.symm⟩

lemma bottom (C : Cylinder B M) (sk : space K = block L S) (res : Respects K (tube L S 0))
    {h : Triangulation K.toComplex M} (eh : ∀ x, h x = param b C.g d (eval K x.val))
    (x : ↥(realization K.toComplex)) :
    x.val ∈ realization (Assembly.subcomplex K (tube L S 0)) ↔ (C.e (h x)).2 = 0 := by
  have m := sk.subset ((eval_space K).subset ⟨_,x.property,rfl⟩)
  rw [mem_subcomplex res,eh,param,C.recover _ ⟨trivial,m.2⟩]
  constructor
  · intro hx
    exact Subtype.ext (le_antisymm hx.2.2 m.2.1)
  intro hx
  have eq : (eval K x.val).2 = 0 := congrArg Subtype.val hx
  exact ⟨m.1,by simp [eq]⟩

/-- Recover all base coordinates, including unused labels, and keep the actual height. -/
lemma affine (C : Cylinder B M) (sub : ∀ t ∈ L.faces, t ⊆ S)
    (left : Function.LeftInverse d (R S))
    (pan : ∀ s ∈ K.faces, ∃ t ∈ L.faces, hull s ⊆ panel S t)
    {h : Triangulation K.toComplex M} (eh : ∀ x, h x = param b C.g d (eval K x.val)) :
    ∀ s ∈ K.faces, ∃ t ∈ L.faces, ∃ a : (Plane S → ℝ) →ᵃ[ℝ] ((V → ℝ) × ℝ),
      ∀ y : M, (h.symm y).val ∈ faceSet s →
        (b.symm (C.e y).1).val ∈ faceSet t ∧
        a (h.symm y).val = ((b.symm (C.e y).1).val,(C.e y).2.val) := by
  intro s hs
  obtain ⟨t,ht,st⟩ := pan s hs
  refine ⟨t,ht,((unpack S).comp (eval K)).toAffineMap,?_⟩
  intro y hy
  let z := eval K (h.symm y).val
  have m : z ∈ panel S t := st ((eval_hull hs).subset ⟨_,hy,rfl⟩)
  obtain ⟨v,hv,ev⟩ := m.1
  let w : ↥(realization L) := ⟨v,mem_iUnion₂.mpr ⟨t,ht,hv⟩⟩
  have dw : d z.1 = w := by rw [← ev]; exact left w
  have ey : C.e y = (b w,⟨z.2,m.2⟩) := by
    have e : y = C.g (b (d z.1),z.2) := (h.apply_symm_apply y).symm.trans (eh _)
    exact (congrArg C.e e).trans (by rw [dw]; exact C.recover _ ⟨trivial,m.2⟩)
  change (b.symm (C.e y).1).val ∈ faceSet t ∧ unpack S z = _
  rw [ey]
  simp only [Homeomorph.symm_apply_apply]
  exact ⟨hv,(congrArg (unpack S) (show z = (coords S v,z.2) from
    Prod.ext ev.symm rfl)).trans (unpack_eq hv (sub t ht) _)⟩

lemma basePair (hb : Geometry.ClosedSpace B) : Nonempty (SmoothPair B ∅) := by
  obtain ⟨V,L,b,fin,sm⟩ := Assembly.closed B hb
  obtain ⟨cw,idx,hi⟩ := realizeTri L fin b
  obtain ⟨A,ha⟩ := carrierOfCells (∅ : Set B) isClosed_empty
    (fun _ _ h => by simp at h)
  exact ⟨⟨hb.1,V,L,fin,b,sm,cw,idx,hi,A,ha⟩⟩

end Product

open Product Assembly Refinement Admissibility in
theorem productTriangulationProof : productTriangulation := by
  intro B M hb e cm hf hg
  obtain ⟨g,dg,ig⟩ := hg
  let C : Product.Cylinder B M := ⟨hb,e,hf,g,dg,ig⟩
  obtain ⟨P⟩ := basePair hb
  refine ⟨C.ends,P,?_⟩
  cases isEmpty_or_nonempty B with
  | inl he =>
    letI : IsEmpty M := ⟨fun y => he.false (e y).1⟩
    letI : IsEmpty ↥(realization P.K) := ⟨fun x => he.false (P.h x)⟩
    let h : Triangulation P.K M := Homeomorph.empty
    obtain ⟨cw,idx,hi⟩ := realizeTri P.K P.finite h
    obtain ⟨A,ha⟩ := carrierOfCells (∅ : Set M) isClosed_empty
      (fun _ _ hm => by simp at hm)
    have bot : {y : M | (e y).2 = 0} = ∅ := Set.ext (fun y => isEmptyElim y)
    refine ⟨⟨cm,P.V,P.K,P.finite,h,fun _ _ _ _ x => isEmptyElim x,
      cw,idx,hi,A,ha.trans bot.symm⟩,?_⟩
    exact fun s hs => ⟨s,hs,0,fun y => isEmptyElim y⟩
  | inr hn =>
    letI : Nonempty ↥(realization P.K) := hn.map P.h.symm
    letI : CompactSpace ↥(realization P.K) := isCompact_iff_compactSpace.mp (compact_real P.finite)
    obtain ⟨S,sub,emb⟩ := finite_coordinates P.finite
    obtain ⟨K,sk,res,pan⟩ := mesh P.finite S
    have left := Function.leftInverse_invFun emb.injective
    obtain ⟨cf,h,eh⟩ := parametrization C P.h left emb sk
    have sm := regular C (show RegularTri B P.K P.h from ⟨P.finite,P.smooth⟩)
      sub left pan cf eh
    obtain ⟨cw,idx,hi⟩ := realizeTri K.toComplex K.fin h
    let T : Tri M := ⟨_,K.toComplex,K.fin,h,idx,hi⟩
    let D := {y : M | (e y).2 = 0}
    have cl : IsClosed D := isClosed_eq e.continuous.snd continuous_const
    have full : (Subtype.val ⁻¹' D : Set ↥D) = univ :=
      eq_univ_of_forall fun y => y.property
    obtain ⟨A,ha⟩ := T.subcomplex D cl _ (bottom C sk res eh) D Subset.rfl
      (by rw [full]; exact isClopen_univ)
    exact ⟨⟨cm,_,K.toComplex,K.fin,h,sm,cw,idx,hi,A,ha⟩,Product.affine C sub left pan eh⟩

end IndexGeometry.TOP08.Subdivision
