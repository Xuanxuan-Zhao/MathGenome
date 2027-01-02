import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.CompactnessExtension
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CompactnessExterior
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD02_04
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
namespace IndexGeometry.GEO12.Concentration
open BoundaryHodge _root_.IndexGeometry.GEO12.Geometry Gauge GaugeCompact Support.CompactnessEquation
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {r : ℕ} {g : RiemannianMetric M} {G : StructureGroup r}
  {S : ℕ → Solution g G} {I : Type} {C : I → LocalChart M}
  {q : ∀ i, GaugeSequence S (C i)} {H : AtlasLimit q}
  {E : Exterior H} {F : Finset M} {x : M}

namespace Extension

/-- Local solution together with its frame in every exterior chart. -/
structure Patch (E : Exterior H) (F : Finset M) (x : M) where
  U : Set M
  op : IsOpen U
  mem : x ∈ U
  isolated : ∀ y ∈ U, y ∈ F → y = x
  A : Gauge.Form M r 1
  B : Gauge.Form M r 2
  reg : SmoothOnForm U A
  lie : ∀ y ∈ U, ∀ v, part A y v ∈ G.lie
  curv : Curvature U A B
  ym : YangMillsOn U g A
  asd : ∀ d : M.dim = 4, ∀ o : Orientation M, (∀ n, (S n).asd d o) →
    ∀ y ∈ U, hodgeStar g o y (show 2+2 = M.dim from d.symm) (B y) (-B y)
  u : I → M → Mat r
  smooth : ∀ i, SmoothMatrix ((C i).e.target ∩ U) (u i)
  group : ∀ i y, y ∈ (C i).e.target ∩ U → u i y ∈ G.carrier
  change : ∀ i y, y ∈ (C i).e.target ∩ U → ∀ v,
    part A y v = transform (E.A i) (u i) y v
  compat : ∀ i j y, y ∈ (C i).e.target ∩ (C j).e.target ∩ U →
    E.t i j y * u j y = u i y

variable (cover : (⋃ i, (C i).e.target) = (F : Set M)ᶜ)
include cover in
lemma outside (i : I) (hx : x ∈ (C i).e.target) : x ∉ F := by
  have h : x ∈ ⋃ i, (C i).e.target := mem_iUnion.mpr ⟨i,hx⟩
  rw [cover] at h
  exact h

def old (E : Exterior H) (h : (⋃ i, (C i).e.target) = (F : Set M)ᶜ)
    (j : I) (hx : x ∈ (C j).e.target) : Patch E F x where
  U := (C j).e.target
  op := (C j).e.open_target
  mem := hx
  isolated _ hy f := (outside h j hy f).elim
  A := E.A j
  B := E.F j
  reg := E.regular j
  lie := E.lie j
  curv := E.curvature j
  ym := E.ym j
  asd d o ha := E.asd d o ha j
  u i := E.t i j
  smooth i := E.smooth i j
  group i := E.group i j
  change i := E.change i j
  compat i k := E.cocycle i k j

variable (P : ∀ a, Patch E F a) {a b : M}
open Classical in
def tr (a b y : M) : Mat r :=
  if a = b then 1 else
    if h : ∃ i, y ∈ (C i).e.target then
      ((P a).u h.choose y)ᴴ * (P b).u h.choose y
    else 1

lemma diag (a y : M) : tr P a a y = 1 := by simp [tr]

lemma relate (i : I) (hi : x ∈ (C i).e.target) (ha : x ∈ (P a).U)
    (hb : x ∈ (P b).U) : (P a).u i x * tr P a b x = (P b).u i x := by
  classical
  by_cases h : a = b
  · subst b
    rw [diag,mul_one]
  have ex : ∃ j, x ∈ (C j).e.target := ⟨i,hi⟩
  rw [tr,ite_eq_right h,dite_eq_left ex,← (P a).compat i ex.choose x ⟨⟨hi,ex.choose_spec⟩,ha⟩,
    ← mul_assoc, mul_assoc (E.t _ _ x), (G.unitary _ ((P a).group _ x ⟨ex.choose_spec,ha⟩)).2,
    mul_one,(P b).compat i ex.choose x ⟨⟨hi,ex.choose_spec⟩,hb⟩]

lemma formula (i : I) (hi : x ∈ (C i).e.target) (ha : x ∈ (P a).U)
    (hb : x ∈ (P b).U) : tr P a b x = ((P a).u i x)ᴴ * (P b).u i x := by
  rw [← relate P i hi ha hb,← mul_assoc,(G.unitary _ ((P a).group _ x ⟨hi,ha⟩)).1,one_mul]

include cover in
lemma common (ha : x ∈ (P a).U) (hb : x ∈ (P b).U) (ne : a ≠ b) :
    ∃ i, x ∈ (C i).e.target := by
  rw [← mem_iUnion, cover]
  exact fun f => ne (((P a).isolated x ha f).symm.trans ((P b).isolated x hb f))

lemma regularFrame (a : M) (i : I) (hi : x ∈ (C i).e.target) (ha : x ∈ (P a).U) :
    C601.S x ((P a).u i) :=
  fun k l => ((P a).smooth i k l).contMDiffAt
    (((C i).e.open_target.inter (P a).op).mem_nhds ⟨hi,ha⟩)

include cover in
lemma smoothTr (ha : x ∈ (P a).U) (hb : x ∈ (P b).U) : C601.S x (tr P a b) := by
  by_cases ne : a = b
  · subst b
    intro k l
    simp only [diag]
    exact contMDiffAt_const
  obtain ⟨i,hi⟩ := common cover P ha hb ne
  intro k l
  apply ((regularFrame P a i hi ha).star.times (regularFrame P b i hi hb) k l).congr_of_eventuallyEq
  filter_upwards [(C i).e.open_target.mem_nhds hi,(P a).op.mem_nhds ha,
    (P b).op.mem_nhds hb] with y hy hya hyb
  exact congrArg (fun m : Mat r => m k l) (formula P i hy hya hyb)

def bundle (h : (⋃ i, (C i).e.target) = (F : Set M)ᶜ) : Principal M G where
  patch a := (P a).U
  opened a := (P a).op
  covers a := (P a).mem
  t := tr P
  smooth a b k l x hx := (smoothTr h P hx.1 hx.2 k l).contMDiffWithinAt
  group a b x hx := by
    by_cases ne : a = b
    · subst b
      rw [diag]
      exact G.one
    obtain ⟨i,hi⟩ := common h P hx.1 hx.2 ne
    rw [formula P i hi hx.1 hx.2]
    exact G.mul _ (G.inv _ ((P a).group i x ⟨hi,hx.1⟩)) _ ((P b).group i x ⟨hi,hx.2⟩)
  diagonal a x _ := diag P a x
  cocycle a b c x hx := by
    by_cases ne : a = b
    · subst b
      rw [diag,one_mul]
    obtain ⟨i,hi⟩ := common h P hx.1.1 hx.1.2 ne
    rw [formula P i hi hx.1.1 hx.1.2,mul_assoc,relate P i hi hx.1.2 hx.2,
      ← formula P i hi hx.1.1 hx.2]

lemma transport {A B : Gauge.Form M r 1} {u : M → Mat r} (hu : Unitary (u x))
    (v : Tangent M x) :
    part B x v = transform A u x v ↔
    u x * part B x v = part A x v * u x + Gauge.diff u x v := by
  constructor
  · intro h
    rw [h,transform,mul_add,← mul_assoc,← mul_assoc,← mul_assoc,hu.2,one_mul,one_mul]
  · intro h
    have e := congrArg ((u x)ᴴ * ·) h
    simpa only [transform,mul_add,← mul_assoc,hu.1,one_mul] using e

lemma product {u t w : M → Mat r} (hu : C601.S x u) (ht : C601.S x t)
    (eq : u*t =ᶠ[𝓝 x] w) (v : Tangent M x) :
    Gauge.diff u x v * t x + u x * Gauge.diff t x v = Gauge.diff w x v := by
  have h := C601.dir_congr (X := Geometry.extend x v) eq
  rw [C601.dir_mul hu ht] at h
  simpa only [C601.dir,C601.ext_self] using h

include cover in
lemma changeTr (ha : x ∈ (P a).U) (hb : x ∈ (P b).U) (v : Tangent M x) :
    part (P b).A x v = transform (P a).A (tr P a b) x v := by
  by_cases ne : a = b
  · subst b
    have z : Gauge.diff (tr P a a) x v = 0 := by
      ext i j
      rw [show tr P a a = fun _ => 1 from funext (diag P a)]
      exact DFunLike.congr_fun (mvfderiv_const (I := M.model) (x := x) ((1 : Mat r) i j)) v
    rw [transform,z,diag,Matrix.conjTranspose_one,one_mul,mul_one,mul_zero,add_zero]
  obtain ⟨i,hi⟩ := common cover P ha hb ne
  have hu := G.unitary _ ((P a).group i x ⟨hi,ha⟩)
  have hv := G.unitary _ ((P b).group i x ⟨hi,hb⟩)
  have ht : Unitary (tr P a b x) := G.unitary _ ((bundle P cover).group a b x ⟨ha,hb⟩)
  have k := (transport hu v).mp ((P a).change i x ⟨hi,ha⟩ v)
  have l := (transport hv v).mp ((P b).change i x ⟨hi,hb⟩ v)
  have e : (P a).u i * tr P a b =ᶠ[𝓝 x] (P b).u i := by
    filter_upwards [(C i).e.open_target.mem_nhds hi,(P a).op.mem_nhds ha,
      (P b).op.mem_nhds hb] with y hy hya hyb
    exact relate P i hy hya hyb
  have d := product (regularFrame P a i hi ha) (smoothTr cover P ha hb) e v
  apply (transport ht v).mpr
  apply_fun (fun m => (P a).u i x * m)
  · dsimp only
    rw [← mul_assoc,relate P i hi ha hb,l,mul_add,← mul_assoc,k,add_mul,
      mul_assoc,relate P i hi ha hb,add_assoc,d]
  · intro m n h
    simpa only [← mul_assoc,hu.1,one_mul] using congrArg (((P a).u i x)ᴴ * ·) h

def glue (h : (⋃ i, (C i).e.target) = (F : Set M)ᶜ) : Solution g G where
  B := bundle P h
  A a := (P a).A
  F a := (P a).B
  curvature a := (P a).curv
  ym := ⟨⟨fun a => ⟨(P a).reg,(P a).lie⟩,
    fun _ _ _ hx => changeTr h P hx.1 hx.2⟩,fun a => (P a).ym⟩

include cover in
lemma assemble (E : Exterior H) (dim : M.dim = 4)
    (new : ∀ x ∈ F, Nonempty (Patch E F x)) :
    ∃ L : Solution g G, Nonempty (Realizes H F L) ∧
      ∀ o : Orientation M, (∀ n, (S n).asd dim o) → L.asd dim o := by
  classical
  have ex (x : M) (hx : x ∉ F) : ∃ i, x ∈ (C i).e.target := by
    rw [← mem_iUnion,cover]
    exact hx
  choose idx center using ex
  let Q : ∀ x, Patch E F x := fun x =>
    if hx : x ∈ F then (new x hx).some else old E cover (idx x hx) (center x hx)
  have eq (x : M) (hx : x ∉ F) : Q x = old E cover (idx x hx) (center x hx) :=
    dite_eq_right hx
  refine ⟨glue Q cover, ⟨⟨idx,center,?_,?_⟩⟩,fun o h a => (Q a).asd dim o h⟩
  · intro x hx
    change (C (idx x hx)).e.target ⊆ (Q x).U ∧ ∀ z ∈ (C (idx x hx)).e.source, ∀ v,
      part (Q x).A ((C (idx x hx)).e z)
        (mfderiv 𝓘(ℝ,X) M.model (C (idx x hx)).e z v) = H.A (idx x hx) z v
    rw [eq x hx]
    exact ⟨Subset.rfl,E.pull _⟩
  · intro x hx y hy z hz
    let i := idx x hx
    let j := idx y hy
    have hi := (C i).e.map_source hz.1
    have hj : (C i).e z ∈ (C j).e.target := hz.2
    have ha : (C i).e z ∈ (Q x).U := by rw [eq x hx]; exact hi
    have hb : (C i).e z ∈ (Q y).U := by rw [eq y hy]; exact hj
    change tr Q x y ((C i).e z) = H.t i j z
    rw [formula Q i hi ha hb,eq x hx,eq y hy]
    change (E.t i i ((C i).e z))ᴴ * E.t i j ((C i).e z) = _
    rw [E.diagonal i _ hi,Matrix.conjTranspose_one,one_mul,E.transition i j ⟨hi,hj⟩,
      Function.comp_apply,(C i).e.left_inv hz.1]

open BoundaryHodge
private noncomputable def reindex (n : ℕ) (d : n = 4) : X ≃L[ℝ] (Fin n → ℝ) := by
  subst n
  exact PiLp.continuousLinearEquiv 2 ℝ (fun _ : D => ℝ)
private theorem chartAtPoint (hc : Closed M) (dim : M.dim = 4) (x : M) :
    ∃ c : LocalChart M, x ∈ c.e.target := by
  let L := reindex M.dim dim
  let e := extChartAt M.model x
  let W := e.source ∩ e ⁻¹' interior e.target
  have hv : IsOpen W := (continuousOn_extChartAt x).isOpen_inter_preimage
    (isOpen_extChartAt_source x) isOpen_interior
  have hs : ContMDiffOn M.model 𝓘(ℝ,Model M) ∞ e e.source := by
    unfold e
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt
  have he : ContMDiffOn 𝓘(ℝ,X) M.model ∞ (e.symm ∘ L) (L ⁻¹' interior e.target) :=
    (contMDiffOn_extChartAt_symm x).comp L.contDiff.contMDiff.contMDiffOn
      (fun z h => (show L z ∈ e.target from interior_subset (show L z ∈ interior e.target from h)))
  have hi : ContMDiffOn M.model 𝓘(ℝ,X) ∞ (L.symm ∘ e) W :=
    L.symm.contDiff.contMDiff.comp_contMDiffOn (hs.mono inter_subset_left)
  let E : OpenPartialHomeomorph X M := {
    toFun := e.symm ∘ L
    invFun := L.symm ∘ e
    source := L ⁻¹' interior e.target
    target := W
    open_source := isOpen_interior.preimage L.continuous
    open_target := hv
    continuousOn_toFun := he.continuousOn
    continuousOn_invFun := hi.continuousOn
    map_source' := by
      intro z hz
      have h : L z ∈ interior e.target := hz
      refine ⟨e.map_target (interior_subset h),?_⟩
      change e (e.symm (L z)) ∈ interior e.target
      rwa [e.right_inv (interior_subset h)]
    map_target' := fun y hy => show L (L.symm (e y)) ∈ interior e.target by
      rw [L.apply_symm_apply]; exact hy.2
    left_inv' := fun z hz => by
      change L.symm (e (e.symm (L z))) = z
      rw [e.right_inv (interior_subset (show L z ∈ interior e.target from hz)),L.symm_apply_apply]
    right_inv' := fun y hy => by
      change e.symm (L (L.symm (e y))) = y
      rw [L.apply_symm_apply,e.left_inv hy.1] }
  refine ⟨⟨E,he,hi⟩,mem_extChartAt_source x,?_⟩
  apply ModelWithCorners.isInteriorPoint_iff.mp
  apply (M.model.isInteriorPoint_iff_not_isBoundaryPoint x).mpr
  exact fun h => (show x ∉ M.model.boundary M by rw [hc.2]; simp) h

private lemma unitChart (c : LocalChart M)
    (y : X) {R : ℝ} (hr : 0 < R) (hs : ∀ z ∈ (ball : Set X), y + R • z ∈ c.e.source) :
    ∃ b : LocalChart M, b.e.source = (ball : Set X) ∧
      (∀ z, b.e z = c.e (y + R • z)) ∧ ∀ z ∈ b.e.source, ∀ (n : ℕ) (A : Gauge.Form M n 1) (v : X),
        part A (b.e z) (mfderiv 𝓘(ℝ,X) M.model b.e z v) =
        part A (c.e (y + R • z)) (mfderiv 𝓘(ℝ,X) M.model c.e (y + R • z) (R • v)) := by
  let f : X → X := fun z => y + R • z
  let h : X → X := fun z => R⁻¹ • (z - y)
  have hf : ContDiff ℝ ∞ f := by unfold f; fun_prop
  have hh : ContDiff ℝ ∞ h := by unfold h; fun_prop
  let e : X ≃ₜ X := {
    toFun := f
    invFun := h
    continuous_toFun := hf.continuous
    continuous_invFun := hh.continuous
    left_inv := fun z => by simp [h,f,inv_smul_smul₀ hr.ne']
    right_inv := fun z => by simp [h,f,smul_inv_smul₀ hr.ne'] }
  let a := (e.toOpenPartialHomeomorph.trans c.e).restrOpen ball ball.isOpen
  have src : a.source = (ball : Set X) :=
    inter_eq_self_of_subset_right (fun z hz => ⟨trivial,hs z hz⟩)
  let b : LocalChart M := {
    e := a
    smooth := c.smooth.comp hf.contMDiff.contMDiffOn (fun z hz => hs z (src.subset hz))
    inverse := hh.contMDiff.comp_contMDiffOn
      (c.inverse.mono (fun _ hx => hx.1.1)) }
  refine ⟨b,src,fun _ => rfl,?_⟩
  intro z hz
  let D : X →L[ℝ] X := R • ContinuousLinearMap.id ℝ X
  have d : HasFDerivAt f D z := D.hasFDerivAt.const_add y
  have hmd := (c.smooth.contMDiffAt (c.e.open_source.mem_nhds (hs z (src.subset hz)))).mdifferentiableAt
    (by simp)
  intro n A v
  have k := mfderiv_comp_apply z hmd d.differentiableAt.mdifferentiableAt v
  rw [mfderiv_eq_fderiv,d.fderiv] at k
  exact congrArg (part A (c.e (f z))) k

lemma centered (hc : Closed M) (dim : M.dim = 4) {V : Set M} (ho : IsOpen V)
    (hx : x ∈ V) : ∃ b : LocalChart M, b.e.source = Metric.ball 0 1 ∧
      b.e 0 = x ∧ b.e.target ⊆ V := by
  obtain ⟨c,hc⟩ := chartAtPoint hc dim x
  let y := c.e.symm x
  have e : c.e y = x := c.e.right_inv hc
  have o := c.e.continuousOn.isOpen_inter_preimage c.e.open_source ho
  obtain ⟨R,hR,h⟩ := Metric.isOpen_iff.mp o y ⟨c.e.map_target hc,show c.e y ∈ V by rwa [e]⟩
  have sub (z : X) (hz : z ∈ (ball : Set X)) : y + R • z ∈ Metric.ball y R := by
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hR]
    exact mul_lt_of_lt_one_right hR (show ‖z‖ < 1 by simpa [ball,Metric.mem_ball] using hz)
  obtain ⟨b,s,t,_⟩ := unitChart c y hR (fun z hz => (h (sub z hz)).1)
  refine ⟨b,s,by simpa using (t 0).trans (by simpa using e),?_⟩
  intro p hp
  obtain ⟨z,hz,rfl⟩ := b.e.image_source_eq_target.symm.subset hp
  rw [t]
  exact (h (sub z (s.subset hz))).2

section Frames
variable {b : Frame M x} {V : Set M}

lemma orthogonalize (hb : orthonormal g x b) (o : IsOpen V) (hx : x ∈ V)
    (Y : Fin M.dim → TangentField M) (s : Finset (Fin M.dim))
    (sm : ∀ i ∈ s, VectorFieldOn M V (Y i)) (atx : ∀ i ∈ s, Y i x = b i)
    (onV : ∀ i ∈ s, ∀ j ∈ s, ∀ y ∈ V, g.g y (Y i y) (Y j y) = if i = j then 1 else 0)
    (k : Fin M.dim) (hk : k ∉ s) (Z : TangentField M) (hz : VectorFieldOn M V Z)
    (hZ : Z x = b k) :
    ∃ W : TangentField M, VectorFieldOn M V W ∧ W x = b k ∧
      ∀ i ∈ s, ∀ y ∈ V, g.g y (Y i y) (W y) = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Z,hz,hZ,by simp⟩
  | @insert i s hi ih =>
    have sub := Finset.subset_insert i s
    obtain ⟨W,hw,we,perp⟩ := ih (fun j hj => sm j (sub hj)) (fun j hj => atx j (sub hj))
      (fun j hj l hl => onV j (sub hj) l (sub hl)) (fun h => hk (sub h))
    have m := Finset.mem_insert_self i s
    let a : M → ℝ := fun y => g.g y (Y i y) (W y)
    have h : ScalarOn M V a := g.smooth V o _ _ (sm i m) hw
    refine ⟨W - a • Y i,hw.sub_section (h.smul_section (sm i m)),?_,?_⟩
    · have e : a x = 0 := by
        unfold a
        rw [atx i m,we]
        change gram g x b i k = _
        rw [hb,Matrix.one_apply,ite_eq_right (show i ≠ k from fun e => hk (e ▸ m))]
      simp [e,we]
    · intro j hj y hy
      change g.g y (Y j y) (W y - a y • Y i y) = 0
      rw [map_sub,map_smul,smul_eq_mul,onV j hj i m y hy]
      by_cases ji : j = i
      · subst j
        simp [a]
      · simp [ji,perp j ((Finset.mem_insert.mp hj).resolve_left ji) y hy]

lemma fields (hb : orthonormal g x b) (s : Finset (Fin M.dim)) :
    ∃ (V : Set M) (Y : Fin M.dim → TangentField M), IsOpen V ∧ x ∈ V ∧
      (∀ i ∈ s, VectorFieldOn M V (Y i)) ∧ (∀ i ∈ s, Y i x = b i) ∧
      ∀ i ∈ s, ∀ j ∈ s, ∀ y ∈ V, g.g y (Y i y) (Y j y) = if i = j then 1 else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨univ,0,isOpen_univ,mem_univ _,by simp⟩
  | @insert k s hk ih =>
    obtain ⟨V,Y,o,hx,sm,atx,onV⟩ := ih
    obtain ⟨D,hD,od,xd⟩ := mem_nhds_iff.mp (inter_mem (o.mem_nhds hx) (C601.extVF (b k)))
    have sub : D ⊆ V := fun _ h => (hD h).1
    obtain ⟨W,hw,we,perp⟩ := orthogonalize hb od xd Y s
      (fun j hj => (sm j hj).mono sub) atx
      (fun i hi j hj y hy => onV i hi j hj y (sub hy)) k hk (Geometry.extend x (b k))
      (fun _ h => (hD h).2.contMDiffWithinAt) (C601.ext_self _)
    let f := fun y => g.g y (W y) (W y)
    have hf : ScalarOn M D f := g.smooth D od W W hw hw
    have e : f x = 1 := by
      unfold f
      rw [we]
      change gram g x b k k = _
      rw [hb,Matrix.one_apply,ite_eq_left rfl]
    let U := D ∩ f ⁻¹' Ioi 0
    have ou : IsOpen U := hf.continuousOn.isOpen_inter_preimage od isOpen_Ioi
    have pos (y) (hy : y ∈ U) : 0 < f y := hy.2
    let a := fun y => (Real.sqrt (f y))⁻¹
    have ha : ScalarOn M U a := by
      intro y hy
      exact (((Real.contDiffAt_sqrt (n := ∞) (pos y hy).ne').contMDiffAt.comp y
        (hf.contMDiffAt (od.mem_nhds hy.1))).inv₀ (Real.sqrt_pos.mpr (pos y hy)).ne').contMDiffWithinAt
    let Z : TangentField M := fun y => a y • W y
    have norm (y) (hy : y ∈ U) : g.g y (Z y) (Z y) = 1 := by
      unfold Z
      rw [map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
      change a y * (a y * f y) = _
      rw [← mul_assoc,← sq,show a y ^ 2 = (f y)⁻¹ by
        rw [show a y = (Real.sqrt (f y))⁻¹ from rfl,inv_pow,Real.sq_sqrt (pos y hy).le],
        inv_mul_cancel₀ (pos y hy).ne']
    refine ⟨U,fun i => if i = k then Z else Y i,ou,⟨xd,show 0 < f x by simp [e]⟩,?_,?_,?_⟩
    · intro i hi
      dsimp only
      split
      · exact ha.smul_section (hw.mono inter_subset_left)
      · next h => exact (sm i ((Finset.mem_insert.mp hi).resolve_left h)).mono (inter_subset_left.trans sub)
    · intro i hi
      dsimp only
      split
      · next h => subst i; simp [Z,a,e,we]
      · next h => exact atx i ((Finset.mem_insert.mp hi).resolve_left h)
    · intro i hi j hj y hy
      have p (l) (hl : l ∈ s) : g.g y (Y l y) (Z y) = 0 := by
        unfold Z
        rw [map_smul,perp l hl y hy.1,smul_zero]
      by_cases ik : i = k <;> by_cases jk : j = k
      · subst i; subst j; simp [norm y hy]
      · subst i
        simp [jk,Ne.symm jk,g.symm y (Z y),p j ((Finset.mem_insert.mp hj).resolve_left jk)]
      · subst j
        simp [ik,p i ((Finset.mem_insert.mp hi).resolve_left ik)]
      · simp only [ik,jk,↓reduceIte]
        exact onV i ((Finset.mem_insert.mp hi).resolve_left ik) j
          ((Finset.mem_insert.mp hj).resolve_left jk) y (sub hy.1)

lemma frameAround (dim : M.dim = 4) (hb : orthonormal g x b) :
    ∃ (V : Set M) (B : ∀ y, Frame M y), IsOpen V ∧ x ∈ V ∧ FrameOn M V B ∧
      B x = b ∧ ∀ y ∈ V, orthonormal g y (B y) := by
  classical
  obtain ⟨V,Y,o,hx,sm,atx,onV⟩ := fields hb Finset.univ
  have : Nonempty (Fin M.dim) := by rw [dim]; infer_instance
  have ex (y : M) (hy : y ∈ V) : ∃ B : Frame M y, ∀ i, B i = Y i y := by
    have li : LinearIndependent ℝ (fun i => Y i y) := by
      apply Fintype.linearIndependent_iff.mpr
      intro c h i
      have q := congrArg (g.g y (Y i y)) h
      rw [map_sum,map_zero] at q
      simpa only [map_smul,smul_eq_mul,onV i (Finset.mem_univ _) _ (Finset.mem_univ _) y hy,
        mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte] using q
    refine ⟨basisOfLinearIndependentOfCardEqFinrank li (Module.finrank_eq_card_basis (basis y)).symm,?_⟩
    intro i
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  let B := fun y => if h : y ∈ V then (ex y h).choose else basis y
  have ev (y) (hy : y ∈ V) (i) : B y i = Y i y := by
    unfold B
    rw [dite_eq_left hy]
    exact (ex y hy).choose_spec i
  refine ⟨V,B,o,hx,?_,?_,?_⟩
  · intro i
    apply (sm i (Finset.mem_univ _)).congr
    intro y hy
    simp only [ev y hy]
  · exact DFunLike.ext _ _ fun i => (ev x hx i).trans (atx i (Finset.mem_univ _))
  · intro y hy
    unfold orthonormal
    ext i j
    rw [gram,Matrix.of_apply,ev y hy,ev y hy,Matrix.one_apply]
    exact onV i (Finset.mem_univ _) j (Finset.mem_univ _) y hy
end Frames

open YM.CurvatureEstimate
open private curvature_change adjoint_change from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.PunctureOriginal
open private descend descend_smooth descend_pull from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CompactnessExterior
open private md from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CompactnessEquation

section Continuity
variable {U : Set M} {A : Gauge.Form M r 1} {B : Gauge.Form M r 2}
  {l : Filter M} [l.NeBot]

lemma smoothCont {f : M → Mat r} (h : C601.S x f) : ContinuousAt f x :=
  tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => (h i j).continuousAt

lemma extendASD (d : M.dim = 4) (o : Orientation M) (op : IsOpen U)
    (s : SmoothOnForm U B) (hx : x ∈ U) (le : l ≤ 𝓝 x)
    (h : ∀ᶠ y in l, hodgeStar g o y (show 2+2 = M.dim from d.symm) (B y) (-B y)) :
    hodgeStar g o x (show 2+2 = M.dim from d.symm) (B x) (-B x) := by
  intro b hb
  obtain ⟨V,Y,ov,hv,sm,eq,onV⟩ := frameAround d hb
  let W := U ∩ V
  have ow := op.inter ov
  have hw : x ∈ W := ⟨hx,hv⟩
  have ct (k : Fin 2 → Fin M.dim) :
      ContinuousAt (fun y => B y (fun j => Y y (k j))) x :=
    smoothCont fun i j => (s W ow inter_subset_left (fun j y => Y y (k j))
      (fun j => (sm (k j)).mono inter_subset_right) i j).contMDiffAt (ow.mem_nhds hw)
  have cs := (o.continuous V ov Y sm).continuousAt (ov.mem_nhds hv)
  let t : 2+2 = M.dim := d.symm
  let k := fun j : Fin 2 => Fin.cast t (Fin.natAdd 2 j)
  let m := fun j : Fin 2 => Fin.cast t (Fin.castAdd 2 j)
  subst b
  apply tendsto_nhds_unique_of_eventuallyEq ((ct k).neg.tendsto.mono_left le)
    ((cs.smul (ct m)).tendsto.mono_left le)
  filter_upwards [h,le (ov.mem_nhds hv)] with y hy hyv
  exact hy (Y y) (onV y hyv)

lemma extendYM (d : M.dim = 4) (op : IsOpen U)
    (s : SmoothOnForm U A) (t : SmoothOnForm U B) (hx : x ∈ U) (le : l ≤ 𝓝 x)
    (h : ∀ᶠ y in l, ∀ w, adjointTwo g A B y w = 0) (w : Tangent M x) :
    adjointTwo g A B x w = 0 := by
  obtain ⟨b,hb⟩ := frame_exists g x
  obtain ⟨V,Y,ov,hv,sm,_,onV⟩ := frameAround d hb
  obtain ⟨W,sub,ow,hw⟩ := mem_nhds_iff.mp
    (inter_mem ((op.inter ov).mem_nhds (show x ∈ U ∩ V from ⟨hx,hv⟩)) (C601.extVF w))
  let Z := Geometry.extend x w
  have sz : VectorFieldOn M W Z := fun _ hy => (sub hy).2.contMDiffWithinAt
  let f := fun i y => YM.first g A B y (Y y i) (Y y i) (Z y)
  have ct (i) : ContinuousAt (f i) x := by
    have si : VectorFieldOn M W (fun y => Y y i) := (sm i).mono fun _ hy => (sub hy).1.2
    have sw : SmoothOnForm W A := fun D od hd => s D od fun _ h => (sub (hd h)).1.1
    have tw : SmoothOnForm W B := fun D od hd => t D od fun _ h => (sub (hd h)).1.1
    exact smoothCont (first_smooth g ow sw tw hw si si sz)
  have et (y) (hy : y ∈ W) : adjointTwo g A B y (Z y) = -(∑ i, f i y) :=
    congrArg Neg.neg (trace_mat g (onV y (sub hy).1.2)
      (fun u v => YM.first g A B y u v (Z y))
      (fun v => direction_linear g A B v (Z y))
      (fun u => slot_linear g op t (sub hy).1.1 A u (Z y)))
  have e := et x hw
  rw [show Z x = w from C601.ext_self w] at e
  rw [e]
  apply tendsto_nhds_unique_of_eventuallyEq
    ((tendsto_finsetSum _ fun i _ => (ct i).tendsto).neg.mono_left le) tendsto_const_nhds
  filter_upwards [h,le (ow.mem_nhds hw)] with y hy hyw
  exact (et y hyw).symm.trans (hy _)
end Continuity

include cover in
lemma makePatch (dim : M.dim = 4) (E : Exterior H) (hx : x ∈ F)
    (c : LocalChart M) (hs : c.e.source = Metric.ball 0 1) (hc : c.e 0 = x)
    (iso : ∀ y ∈ c.e.target, y ∈ F → y = x)
    (A : Gauge.Form M r 1) (sa : SmoothOnForm c.e.target A)
    (la : ∀ y ∈ c.e.target, ∀ v, part A y v ∈ G.lie)
    (u : I → M → Mat r)
    (su : ∀ i, SmoothMatrix ((C i).e.target ∩ c.e.target) (u i))
    (gu : ∀ i y, y ∈ (C i).e.target ∩ c.e.target → u i y ∈ G.carrier)
    (ch : ∀ i y, y ∈ (C i).e.target ∩ c.e.target → ∀ v,
      part A y v = transform (E.A i) (u i) y v)
    (comp : ∀ i j y, y ∈ (C i).e.target ∩ (C j).e.target ∩ c.e.target →
      E.t i j y * u j y = u i y) : Nonempty (Patch E F x) := by
  let B := C601.F c.e.open_target sa
  have cb : Curvature c.e.target A B := canonicalCurvature c.e.open_target sa
  have zero : (0 : X) ∈ c.e.source := by rw [hs]; exact Metric.mem_ball_self one_pos
  have mem : x ∈ c.e.target := hc ▸ c.e.map_source zero
  have away (y) (hy : y ∈ c.e.target) (ne : y ≠ x) :
      (∀ w, adjointTwo g A B y w = 0) ∧
      ∀ d : M.dim = 4, ∀ o : Orientation M, (∀ n, (S n).asd d o) →
        hodgeStar g o y (show 2+2 = M.dim from d.symm) (B y) (-B y) := by
    have ex : y ∈ ⋃ i, (C i).e.target := by
      rw [cover]
      exact fun f => ne (iso y hy f)
    obtain ⟨i,hi⟩ := mem_iUnion.mp ex
    let U := (C i).e.target ∩ c.e.target
    have o := (C i).e.open_target.inter c.e.open_target
    have m : y ∈ U := ⟨hi,hy⟩
    have h : FrameChange U (u i) := ⟨su i,fun z hz => G.unitary _ (gu i z hz)⟩
    have s : SmoothOnForm U (E.A i) := fun V ov hv => E.regular i V ov (hv.trans inter_subset_left)
    have k : Curvature U A B := ⟨fun V ov hv => cb.1 V ov (hv.trans inter_subset_right),
      fun _ hz => cb.2 _ hz.2⟩
    have restrict (D : Gauge.Form M r 2) (cd : Curvature (C i).e.target (E.A i) D) :
        Curvature U (E.A i) D := ⟨fun V ov hv => cd.1 V ov (hv.trans inter_subset_left),
          fun _ hz => cd.2 _ hz.1⟩
    constructor
    · obtain ⟨D,cd,ym⟩ := E.ym i
      intro w
      have e := adjoint_change g o s (restrict D cd) k h (ch i) m w
      rw [ym y hi,zero_mul] at e
      simpa only [← mul_assoc,(h.2 y m).1,one_mul,mul_zero] using congrArg ((u i y)ᴴ * ·) e
    · intro d O ha b hb
      have eq (v) : B y v = (u i y)ᴴ * E.F i y v * u i y := by
        have e := curvature_change o s (restrict _ (E.curvature i)) k h (ch i) m v
        simpa only [← mul_assoc,(h.2 y m).1,one_mul] using congrArg ((u i y)ᴴ * ·) e
      have e := E.asd d O ha i y hi b hb
      simp only [AlternatingMap.neg_apply] at e ⊢
      rw [eq,eq,← smul_mul_assoc,← mul_smul_comm,← e,mul_neg,neg_mul]
  let l := Filter.map c.e (𝓝[≠] (0 : X))
  have le : l ≤ 𝓝 x := by
    rw [← hc]
    exact (c.e.continuousOn.continuousAt (c.e.open_source.mem_nhds zero)).tendsto.mono_left
      nhdsWithin_le_nhds
  have ev : ∀ᶠ y in l, y ∈ c.e.target ∧ y ≠ x := by
    apply eventually_map.mpr
    filter_upwards [mem_nhdsWithin_of_mem_nhds (c.e.open_source.mem_nhds zero),
      self_mem_nhdsWithin] with z hz nz
    exact ⟨c.e.map_source hz,fun e => nz (c.e.injOn hz zero (e.trans hc.symm))⟩
  refine ⟨⟨c.e.target,c.e.open_target,mem,iso,A,B,sa,la,cb,⟨B,cb,?_⟩,?_,u,su,gu,ch,comp⟩⟩
  · intro y hy
    by_cases h : y = x
    · subst y
      exact extendYM dim c.e.open_target sa cb.1 mem le (ev.mono fun z hz => (away z hz.1 hz.2).1)
    exact (away y hy h).1
  · intro d o ha y hy
    by_cases h : y = x
    · subst y
      exact extendASD d o c.e.open_target cb.1 mem le
        (ev.mono fun z hz => (away z hz.1 hz.2).2 d o ha)
    exact (away y hy h).2 d o ha

open YM.CurvatureRegularityD0202 (unitVec)
open YM.Puncture.Limit (shell)

def linearize (r : ℕ) : (D → Mat r) →L[ℝ] One r :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (unitVec.constr ℝ (M' := Mat r)).toLinearMap).toContinuousLinearMap

lemma linearize_eval (b : D → Mat r) (i : D) : linearize r b (unitVec i) = b i :=
  unitVec.constr_basis ℝ b i

lemma linearize_lie (b : D → Mat r) (hb : ∀ i, b i ∈ G.lie) (v : X) :
    linearize r b v ∈ G.lie := by
  rw [← unitVec.sum_repr v,map_sum]
  exact G.lie.sum_mem fun i _ => by
    rw [map_smul,linearize_eval]
    exact G.lie.smul_mem _ (hb i)

lemma gaugeProduct {u t : M → Mat r} {A B K : Gauge.Form M r 1}
    (su : C601.S x u) (st : C601.S x t)
    (hu : Unitary (u x)) (ht : Unitary (t x))
    (h : ∀ v, part B x v = transform A u x v)
    (k : ∀ v, part K x v = transform B t x v) (v : Tangent M x) :
    part K x v = transform A (u*t) x v := by
  have h1 := (transport hu v).mp (h v)
  have h2 := (transport ht v).mp (k v)
  have h3 : Unitary ((u*t) x) := by
    simp only [Unitary,Pi.mul_apply,Matrix.conjTranspose_mul]
    constructor
    · rw [mul_assoc,← mul_assoc (u x)ᴴ,hu.1,one_mul,ht.1]
    · rw [mul_assoc,← mul_assoc (t x),ht.2,one_mul,hu.2]
  apply (transport h3 v).mpr
  rw [← product su st (EventuallyEq.refl _ _) v,Pi.mul_apply,mul_assoc,h2,mul_add,
    ← mul_assoc,h1,add_mul,mul_assoc,add_assoc]

lemma gaugePull (c : LocalChart M) (s : c.e.source = Metric.ball 0 1)
    (w : X → Mat r) (sw : ∀ i j, ContDiffOn ℝ ∞ (fun z => w z i j) (shell 0 1))
    {z : X} (hz : z ∈ shell 0 1) :
    C601.S (c.e z) (w ∘ c.e.symm) ∧
    ∀ i, Gauge.diff (w ∘ c.e.symm) (c.e z) (mfderiv 𝓘(ℝ,X) M.model c.e z (unitVec i)) =
      GaugeSpaces.dTest w i z := by
  have m : z ∈ c.e.source := by rw [s,Metric.mem_ball,dist_zero_right]; exact hz.2
  have sm : C601.S (c.e z) (w ∘ c.e.symm) := by
    intro i j
    have h := (sw i j).contDiffAt ((shell 0 1).isOpen.mem_nhds hz)
    rw [← c.e.left_inv m] at h
    exact h.contMDiffAt.comp _ (c.inverse.contMDiffAt
      (c.e.open_target.mem_nhds (c.e.map_source m)))
  refine ⟨sm,?_⟩
  intro i
  ext a b
  have e := mfderiv_comp_apply z (sm.md a b) ((md c).mdifferentiableAt m) (unitVec i)
  rw [mfderiv_eq_fderiv] at e
  have eq : (fun y => (w ∘ c.e.symm) y a b) ∘ c.e =ᶠ[𝓝 z] fun t => w t a b := by
    filter_upwards [c.e.open_source.mem_nhds m] with y hy
    simp [c.e.left_inv hy]
  rw [eq.fderiv_eq (𝕜 := ℝ)] at e
  change _ = fderiv ℝ (fun t => w t a b) z (EuclideanSpace.single i 1)
  rw [← show unitVec i = EuclideanSpace.single i 1 by simp [unitVec]]
  exact e.symm

lemma equation (c : LocalChart M) (s : c.e.source = Metric.ball 0 1)
    (A : Gauge.Form M r 1) (b : X → D → Mat r) (w : X → Mat r)
    (sw : ∀ i j, ContDiffOn ℝ ∞ (fun z => w z i j) (shell 0 1))
    (gw : ∀ z ∈ shell 0 1, w z ∈ G.carrier)
    (de : ∀ z ∈ shell 0 1, ∀ i, GaugeSpaces.dTest w i z = w z * b z i -
      part A (c.e z) (mfderiv 𝓘(ℝ,X) M.model c.e z (unitVec i)) * w z)
    {z : X} (hz : z ∈ shell 0 1) (v : Tangent M (c.e z)) :
    part (descend c (linearize r ∘ b)) (c.e z) v =
      transform A (w ∘ c.e.symm) (c.e z) v := by
  have m : z ∈ c.e.source := by rw [s,Metric.mem_ball,dist_zero_right]; exact hz.2
  let J := (mfderiv 𝓘(ℝ,X) M.model c.e z).toLinearMap
  let K := descend c (linearize r ∘ b)
  let T := C601.transformed A (w ∘ c.e.symm)
  have h : (C601.L K (c.e z)).comp J = (C601.L T (c.e z)).comp J := by
    apply unitVec.ext
    intro i
    change part K (c.e z) (mfderiv 𝓘(ℝ,X) M.model c.e z (unitVec i)) =
      transform A (w ∘ c.e.symm) (c.e z) (mfderiv 𝓘(ℝ,X) M.model c.e z (unitVec i))
    have ht : Unitary ((w ∘ c.e.symm) (c.e z)) := by
      rw [Function.comp_apply,c.e.left_inv m]
      exact G.unitary _ (gw z hz)
    apply (transport ht _).mpr
    unfold K
    rw [← descend_pull c _ z m,(gaugePull c s w sw hz).2,Function.comp_apply,
      c.e.left_inv m,Function.comp_apply,linearize_eval,de z hz,add_sub_cancel]
  obtain ⟨a,rfl⟩ := (md c).mfderiv_surjective m v
  exact DFunLike.congr_fun h a

include cover in
lemma fromGauge (dim : M.dim = 4) (E : Exterior H) (hx : x ∈ F)
    (c : LocalChart M) (s : c.e.source = Metric.ball 0 1) (hc : c.e 0 = x)
    (iso : ∀ y ∈ c.e.target, y ∈ F → y = x)
    (A : Gauge.Form M r 1) (u : I → M → Mat r)
    (su : ∀ i, SmoothMatrix ((C i).e.target ∩ c.e.target) (u i))
    (gu : ∀ i y, y ∈ (C i).e.target ∩ c.e.target → u i y ∈ G.carrier ∧
      ∀ v, part A y v = transform (E.A i) (u i) y v)
    (comp : ∀ i j y, y ∈ (C i).e.target ∩ (C j).e.target ∩ c.e.target →
      E.t i j y * u j y = u i y)
    (b : X → D → Mat r) (w : X → Mat r)
    (sb : ContDiffOn ℝ ∞ b (Metric.ball 0 1))
    (lb : ∀ z ∈ Metric.ball (0 : X) 1, ∀ i, b z i ∈ G.lie)
    (sw : ∀ i j, ContDiffOn ℝ ∞ (fun z => w z i j) (shell 0 1))
    (gw : ∀ z ∈ shell 0 1, w z ∈ G.carrier)
    (de : ∀ z ∈ shell 0 1, ∀ i, GaugeSpaces.dTest w i z = w z * b z i -
      part A (c.e z) (mfderiv 𝓘(ℝ,X) M.model c.e z (unitVec i)) * w z) :
    Nonempty (Patch E F x) := by
  let t := w ∘ c.e.symm
  let K := descend c (linearize r ∘ b)
  have sa : ContDiffOn ℝ ∞ (linearize r ∘ b) c.e.source := by
    rw [s]
    exact (linearize r).contDiff.comp_contDiffOn sb
  have la (y) (hy : y ∈ c.e.target) (v : Tangent M y) : part K y v ∈ G.lie :=
    linearize_lie _ (lb _ (s.subset (c.e.map_target hy)))
      (mfderiv M.model 𝓘(ℝ,X) c.e.symm y v)
  have reg (i) (y) (hy : y ∈ (C i).e.target ∩ c.e.target) :
      C601.S y (u i) ∧ C601.S y t ∧ t y ∈ G.carrier ∧
      ∀ v, part K y v = transform A t y v := by
    obtain ⟨z,hz,rfl⟩ := c.e.image_source_eq_target.symm.subset hy.2
    have ne : z ≠ 0 := fun e => outside cover i hy.1 (by rw [e,hc]; exact hx)
    have m : z ∈ shell 0 1 := ⟨norm_pos_iff.mpr ne,by
      simpa [Metric.mem_ball] using s.subset hz⟩
    refine ⟨fun a b => (su i a b).contMDiffAt
      (((C i).e.open_target.inter c.e.open_target).mem_nhds hy),
      (gaugePull c s w sw m).1,?_,equation c s A b w sw gw de m⟩
    unfold t
    rw [Function.comp_apply,c.e.left_inv hz]
    exact gw z m
  refine makePatch cover dim E hx c s hc iso K (descend_smooth sa) la
    (fun i => u i * t) ?_ ?_ ?_ ?_
  · intro i a b y hy
    obtain ⟨h,k,_⟩ := reg i y hy
    exact (h.times k a b).contMDiffWithinAt
  · intro i y hy
    exact G.mul _ (gu i y hy).1 _ (reg i y hy).2.2.1
  · intro i y hy
    obtain ⟨h,k,m,e⟩ := reg i y hy
    exact gaugeProduct h k (G.unitary _ (gu i y hy).1) (G.unitary _ m) (gu i y hy).2 e
  · intro i j y hy
    rw [Pi.mul_apply,Pi.mul_apply,← mul_assoc,comp i j y hy]

/- Removal uses the operator norm. Pass through scalar entries to use
the elementwise matrix norm of the compactness charts. -/
open scoped Matrix.Norms.Operator in
private lemma operatorEntries {b : X → D → Mat r}
    (h : ContDiffOn ℝ ∞ b (Metric.ball 0 1)) (i : D) (j k : Fin r) :
    ContDiffOn ℝ ∞ (fun z => b z i j k) (Metric.ball 0 1) :=
  Removal.entries (V := ball) (f := fun z => b z i) (k := ∞) (contDiffOn_pi.mp h i) j k

set_option maxHeartbeats 2200000 in
lemma removeOne (dim : M.dim = 4) (E : Exterior H)
    (p : LocalChart M) (src : p.e.source = Metric.ball 0 1)
    (inside : Disjoint p.e.target (M.model.boundary M))
    (hx : x ∈ F) (center : p.e 0 = x)
    (iso : ∀ y ∈ p.e.target, y ∈ F → y = p.e 0)
    (en : IntegrableOn (restrictExterior E F cover dim p 1 one_pos src inside iso).energy
      (Metric.ball 0 1 \ {0})) : Nonempty (Patch E F x) := by
  let d := restrictExterior E F cover dim p 1 one_pos src inside iso
  obtain ⟨e,R,hr,sub,target,orig,se,si,h⟩ := removablePunctureOnBall d en
  obtain ⟨A,u,_,su,gu,comp,b,w,sb,lb,sw,gw,de⟩ := h
  let a : LocalChart M := ⟨e,se,si⟩
  have scale (z : X) (hz : z ∈ (ball : Set X)) : R • z ∈ Metric.ball (0 : X) R := by
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact mul_lt_of_lt_one_right hr (by simpa [ball,Metric.mem_ball] using hz)
  obtain ⟨c,s,eq,der⟩ := unitChart a 0 hr (fun z hz => by
    rw [zero_add]
    exact sub (scale z hz))
  have ec (z : X) : c.e z = e (R • z) := by rw [eq,zero_add]
  have hc : c.e 0 = x := by rw [ec,smul_zero,orig]; exact center
  have into : c.e.target ⊆ p.e.target := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := c.e.image_source_eq_target.symm.subset hy
    rw [ec]
    exact target (e.map_source (sub (scale z (s.subset hz))))
  let W : Set M := e '' (Metric.ball 0 R \ {0})
  have incl (i : I) : (C i).e.target ∩ c.e.target ⊆ d.U i ∩ W := by
    intro y hy
    have ne : y ≠ x := fun he => outside cover i hy.1 (he.symm ▸ hx)
    constructor
    · refine ⟨hy.1,?_⟩
      obtain ⟨z,hz,rfl⟩ := p.e.image_source_eq_target.symm.subset (into hy.2)
      exact ⟨z,⟨src.subset hz,fun h => ne (by rw [show z = 0 from h,center])⟩,rfl⟩
    · obtain ⟨z,hz,rfl⟩ := c.e.image_source_eq_target.symm.subset hy.2
      refine ⟨R • z,⟨scale z (s.subset hz),?_⟩,(ec z).symm⟩
      intro he
      apply ne
      rw [ec,show R • z = 0 from he,orig]
      exact center
  have iso' (y) (hy : y ∈ c.e.target) (fy : y ∈ F) := (iso y (into hy) fy).trans center
  refine fromGauge cover dim E hx c s hc iso' A u
    (fun i k l => (su i k l).mono (incl i)) (fun i y hy => gu i y (incl i hy))
    (fun i j y hy => comp i j y ⟨⟨(incl i ⟨hy.1.1,hy.2⟩).1,
      (incl j ⟨hy.1.2,hy.2⟩).1⟩,(incl i ⟨hy.1.1,hy.2⟩).2⟩)
    b w (by
      apply contDiffOn_pi.mpr
      intro i
      let L : (Fin r → Fin r → ℂ) ≃L[ℝ] Mat r :=
        (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
      exact L.contDiff.comp_contDiffOn (f := fun z j k => b z i j k)
        (contDiffOn_pi.mpr fun j => contDiffOn_pi.mpr (operatorEntries sb i j))) lb sw gw ?_
  intro z hz i
  have m : z ∈ c.e.source := s.symm.subset (show z ∈ Metric.ball (0 : X) 1 by
    rw [Metric.mem_ball,dist_zero_right]; exact hz.2)
  rw [der z m r A (unitVec i),zero_add]
  exact de z hz i

end Extension

open Extension in
theorem extendExterior : Specs.IndexGeometry.GEO12.extendExteriorType := by
  intro M hc dim g r G S I C q H E F cover energy
  obtain ⟨V,hV,dis⟩ := F.finite_toSet.t2_separation
  apply assemble cover E dim
  intro x hx
  obtain ⟨p,src,center,sub⟩ := centered hc dim (hV x).2 (hV x).1
  have inside : Disjoint p.e.target (M.model.boundary M) := by simp [hc.2]
  have iso (y) (hy : y ∈ p.e.target) (fy : y ∈ F) : y = p.e 0 := by
    rw [center]
    by_contra ne
    exact Set.disjoint_left.mp (dis fy hx ne) (hV y).1 (sub hy)
  exact removeOne cover dim E p src inside hx center iso
    (energy p 1 one_pos src inside (center.symm ▸ hx) iso)

end IndexGeometry.GEO12.Concentration
