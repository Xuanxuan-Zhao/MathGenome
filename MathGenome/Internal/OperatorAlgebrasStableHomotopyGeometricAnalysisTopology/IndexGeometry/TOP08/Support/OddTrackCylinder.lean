import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Collars
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.OddTrackCylinder
/-!
## Cylinders for OddTrackRealization

Use `OddTrackCylinder.source S S' e j hr hj hk` and `OddTrackCylinder.target M u`
to obtain the `OddTrackCylinderSpec.Source` and `OddTrackCylinderSpec.Target`
witnesses. On either witness, `C.Z` is the ambient space, `C.base` goes to
the interval times the spatial base and `C.ori` uses physical time first.
`C.chart` gives spatial coordinates followed by the inward time coordinate.
`split_eq` identifies `split` with `OddTrackCylinderSpec.velocity`, forgetting
the interior membership proof in the target. Use `split.symm` to insert vectors.

Use `D.Q`, `D.mark`, `D.full`, `D.ori` and `D.induced` for DoubleTrace.Data.
The two inclusions into the marked boundary are `D.face.symm ∘ Sum.inl`
and `D.face.symm ∘ Sum.inr`. Their composites with the marking are specified
by `D.left` and `D.right`. At a point x, `incoming x` and `outgoing x`
each give the signed chart comparison and the germ in that summand.
-/

noncomputable section
namespace IndexGeometry.TOP08.OddTrackCylinder
open Geometry GEO12 IntersectionSpec FramedSumSpec OddCoreUniquenessSpec OddTrackCylinderSpec Set Filter
open scoped Manifold Topology Classical ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {P P' : Space}

private theorem radial_det {n m : ℕ} (e : n = m)
    (u : E (n+1)) (v : Fin n → E (n+1)) :
    (Matrix.of fun i j : Fin (m+1) =>
      (Fin.cons (α := fun _ => E (m+1)) (radialTransport e u)
        (fun k => radialTransport e (v (Fin.cast e.symm k))) j) i).det =
    (Matrix.of fun i j : Fin (n+1) =>
      (Fin.cons (α := fun _ => E (n+1)) u v j) i).det := by
  subst m
  rfl

private theorem radial_D {n m : ℕ} (e : n = m) (f : P → E (n+1)) (x : P)
    (v : Tangent P x) :
    NormalSpec.derivative P (radialTransport e ∘ f) x v =
      radialTransport e (NormalSpec.derivative P f x v) := by
  subst m
  rfl

theorem radial_sign (S : Sphere P) (S' : Sphere P') (e : P.dim = P'.dim)
    (j : P ≃ₜ P') (hr : ∀ x, S'.radial (j x) = radialTransport e (S.radial x))
    (hj : GEO12.Smooth P P' j) (x : P) (a : Frame P x) (b : Frame P' (j x))
    (hb : ∀ k, b k = mfderiv P.model P'.model j x (a (Fin.cast e.symm k))) :
    S'.u.sign (j x) b = S.u.sign x a := by
  have hd (k) : NormalSpec.derivative P' S'.radial (j x) (b k) =
      radialTransport e (NormalSpec.derivative P S.radial x (a (Fin.cast e.symm k))) := by
    rw [hb, ← radial_D]
    have h := mfderiv_comp x ((S'.smooth (j x)).mdifferentiableAt (by simp))
      ((hj x).mdifferentiableAt (by simp))
    rw [show S'.radial ∘ j = radialTransport e ∘ S.radial from funext hr] at h
    exact DFunLike.congr_fun h.symm _
  rw [S'.positive, S.positive, hr, funext hd]
  exact congrArg NormalSpec.polarity (radial_det e (S.radial x) (fun l => NormalSpec.derivative P S.radial x (a l)))

open TOP05.Collars SmoothManifolds.ModelData SmoothManifolds.AtlasData

section Build
variable {n : ℕ} {k : SmoothManifolds.ModelKind}
  {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]

/-- Build the presentation by maximal extension while retaining the prescribed chart at each point. -/
def preferred (I : ModelWithCorners ℝ (Euclidean n) (ModelSpace n k))
    (inc : ∀ x, I x = x.val) (c : X → ModelChart n k X)
    (hc : ∀ x, x ∈ (c x).source)
    (ht : ∀ a b x, x ∈ (c a).source → x ∈ (c b).source → ExtendsAt (c a) (c b) x) :
    Space := by
  have hs := atlas_of_extends (range c) (fun x => ⟨c x,mem_range_self _,hc x⟩)
    (by rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩; exact ht a b)
  letI : ChartedSpace (ModelSpace n k) X :=
    ⟨range c,c,hc,fun _ => mem_range_self _⟩
  exact {
    dim := n
    kind := k
    carrier := X
    presentation := (fromAtlas I inc (range c) hs).presentation
    model := I
    inclusion := inc
    compatible := SmoothManifolds.subset_maximalExtension hs
    regular := @isManifold_of_contDiffOn ℝ _ _ _ _ _ _ I ∞ X _ _ (fun e e' he he' =>
      transition_smooth inc (hs.2 e he e' he').1) }
end Build

/-- Restrict the target of a preferred chart to its Euclidean interior. -/
def spatial (a : P) : OpenPartialHomeomorph P (E P.dim) where
  toPartialEquiv := (extChartAt P.model a).symm.restr (interior (extChartAt P.model a).target) |>.symm
  open_source := by
    exact (continuousOn_extChartAt a).isOpen_inter_preimage (isOpen_extChartAt_source _) isOpen_interior
  open_target := by
    change IsOpen ((extChartAt P.model a).target ∩ interior (extChartAt P.model a).target)
    rw [inter_eq_right.mpr interior_subset]
    exact isOpen_interior
  continuousOn_toFun := (continuousOn_extChartAt a).mono inter_subset_left
  continuousOn_invFun := (continuousOn_extChartAt_symm a).mono inter_subset_left

variable {X : Type} [TopologicalSpace X] {i : X → P}

structure Patch (i : X → P) : Prop where
  emb : Topology.IsOpenEmbedding i
  inside : ∀ x, P.model.IsInteriorPoint (i x)

def Patch.chart (h : Patch i) (a : X) : OpenPartialHomeomorph X (E P.dim) :=
  letI : Nonempty X := ⟨a⟩
  (h.emb.toOpenPartialHomeomorph i).trans (spatial (i a))

theorem Patch.mem (h : Patch i) (a : X) : a ∈ (h.chart a).source :=
  ⟨trivial,mem_extChartAt_source (i a),ModelWithCorners.isInteriorPoint_iff.mp (h.inside a)⟩

theorem Patch.change (h : Patch i) {a b x : X}
    (ha : x ∈ (h.chart a).source) (hb : x ∈ (h.chart b).source) :
    Change (h.chart a) (h.chart b) x := by
  refine Change.pull (u := extChartAt P.model (i a)) (v := extChartAt P.model (i b)) (f := i) (x := i x) ?_ h.emb.continuous.continuousAt rfl
  exact change_of_smooth (A := P) (z := i a) (f := extChartAt P.model (i b)) ha.2.1
    (h.inside x) (by
      filter_upwards [extChartAt_source_mem_nhds' (I := P.model) (x := i b)
        (show i x ∈ (extChartAt P.model (i b)).source from hb.2.1)] with y hy
      exact contMDiffAt_extChartAt' (by rwa [← extChartAt_source P.model]))

abbrev Ray := ↥(Ici (0 : ℝ))

def lower : OpenPartialHomeomorph unitInterval Ray where
  toFun t := ⟨t.val,t.property.1⟩
  invFun t := ⟨min t.val 1,le_min t.property zero_le_one,min_le_right _ _⟩
  source := {t | t.val < 1}
  target := {t | t.val < 1}
  map_source' _ h := h
  map_target' t h := show min t.val 1 < (1:ℝ) from lt_of_le_of_lt (min_le_left _ _) h
  left_inv' _ h := Subtype.ext (min_eq_left (le_of_lt h))
  right_inv' _ h := Subtype.ext (min_eq_left (le_of_lt h))
  open_source := isOpen_lt continuous_subtype_val continuous_const
  open_target := isOpen_lt continuous_subtype_val continuous_const
  continuousOn_toFun := (continuous_subtype_val.subtype_mk _).continuousOn
  continuousOn_invFun := ((continuous_subtype_val.min continuous_const).subtype_mk _).continuousOn

def timeChart (t : unitInterval) : OpenPartialHomeomorph unitInterval Ray :=
  if t = 1 then unitInterval.symmHomeomorph.toOpenPartialHomeomorph.trans lower else lower

theorem timeChart_val (t s : unitInterval) : (timeChart t s).val = clock t s.val := by
  unfold timeChart clock
  split <;> rfl

theorem timeChart_mem (t : unitInterval) : t ∈ (timeChart t).source := by
  unfold timeChart
  split
  · subst t
    exact ⟨trivial,show (1:ℝ) - 1 < 1 by norm_num⟩
  · exact lt_of_le_of_ne t.property.2 (fun h => by exact ‹t ≠ 1› (Subtype.ext h))


def pack (n : ℕ) : Ray × E n ≃ₜ Half n where
  toFun z := ⟨joinTime (z.2,z.1.val),by
    change 0 ≤ joinTime (z.2,z.1.val) (Fin.last n)
    simp [joinTime]⟩
  invFun z := (⟨z.val (Fin.last n),z.property⟩,Fin.init z.val)
  left_inv := by rintro ⟨⟨t,ht⟩,u⟩; simp [joinTime]
  right_inv z := Subtype.ext (Fin.snoc_init_self z.val)
  continuous_toFun := ((joinHomeo n).continuous.comp
    (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))).subtype_mk _
  continuous_invFun := (((continuous_apply _).comp continuous_subtype_val).subtype_mk _).prodMk
    (continuous_pi fun j => (continuous_apply j.castSucc).comp continuous_subtype_val)

def Patch.cyl (h : Patch i) (a : unitInterval × X) :
    ModelChart (P.dim+1) .halfSpace (unitInterval × X) :=
  ((timeChart a.1).prod (h.chart a.2)).trans (pack P.dim).toOpenPartialHomeomorph

theorem Patch.cyl_val (h : Patch i) (a x : unitInterval × X) :
    (h.cyl a x).val = joinTime (h.chart a.2 x.2,clock a.1 x.1.val) := by
  rw [← timeChart_val]
  rfl

theorem Patch.cyl_mem (h : Patch i) (a : unitInterval × X) : a ∈ (h.cyl a).source :=
  ⟨⟨timeChart_mem _,h.mem _⟩,trivial⟩

theorem Patch.cyl_change (h : Patch i) (a b x : unitInterval × X)
    (ha : x ∈ (h.cyl a).source) (hb : x ∈ (h.cyl b).source) :
    ExtendsAt (h.cyl a) (h.cyl b) x := by
  obtain ⟨U,ho,hx,g,hg,he⟩ := h.change (a := a.2) (b := b.2) (x := x.2) ha.1.2 hb.1.2
  let f : E (P.dim+1) → E P.dim := fun z j => z j.castSucc
  have hf : ContDiff ℝ ∞ f := contDiff_pi.mpr fun j => by unfold f; fun_prop
  let r := fun z : E (P.dim+1) => clock b.1 (clock a.1 (z (Fin.last P.dim)))
  have hr : ContDiff ℝ ∞ r := by
    unfold r clock
    split <;> split <;> fun_prop
  refine ⟨f ⁻¹' U, ho.preimage hf.continuous, ?_,
    fun z => joinTime (g (f z),r z), (joinTime_smooth _).comp_contDiffOn
      ((hg.comp hf.contDiffOn (mapsTo_preimage _ _)).prodMk hr.contDiffOn), ?_⟩
  · rw [h.cyl_val]
    simpa [f,joinTime,mem_preimage,Fin.init] using hx
  · filter_upwards [(continuous_snd.continuousAt (x := x)).eventually he] with y hy
    rw [h.cyl_val,h.cyl_val]
    have hf' (z : E P.dim) (t : ℝ) : f (joinTime (z,t)) = z := by
      funext j; simp [f,joinTime]
    rw [hf',hy]
    unfold r
    simp only [joinTime, Fin.snoc_last]
    unfold clock
    split <;> split <;> simp

variable [T2Space X] [SecondCountableTopology X]

def Patch.space (h : Patch i) : Space :=
  preferred (lastModel P.dim) (lastModel_val _) h.cyl h.cyl_mem h.cyl_change

theorem Patch.ext (h : Patch i) (a x : unitInterval × X) :
    extChartAt (M := h.space) h.space.model (a : h.space) x =
      joinTime (extChartAt P.model (i a.2) (i x.2),clock a.1 x.1.val) :=
  h.cyl_val a x

theorem Patch.boundary (h : Patch i) (x : unitInterval × X) :
    x ∈ h.space.model.boundary h.space ↔ x.1 = 0 ∨ x.1 = 1 := by
  change h.space.model.IsBoundaryPoint (M := h.space) x ↔ _
  rw [ModelWithCorners.isBoundaryPoint_iff,h.ext]
  let f : E (P.dim+1) → ℝ := Function.eval (Fin.last P.dim)
  have ho : IsOpenMap f := isOpenMap_eval _
  have he : range h.space.model = f ⁻¹' Ici 0 := by
    exact (lastModel P.dim).range_eq_target
  rw [he, ← ho.preimage_frontier_eq_frontier_preimage (continuous_apply _), frontier_Ici]
  change joinTime _ (Fin.last P.dim) = 0 ↔ _
  simp only [joinTime,Fin.snoc_last,clock]
  split
  · simp_all
  · rename_i hn
    simp [hn]

abbrev Whole (n : ℕ) := ModelSpace n .euclidean

def whole (n : ℕ) : E n ≃ₜ Whole n := (Homeomorph.Set.univ (E n)).symm

def model (n : ℕ) : ModelWithCorners ℝ (E n) (Whole n) :=
  ModelWithCorners.ofTargetUniv ℝ (whole n).symm.toOpenPartialHomeomorph.toPartialEquiv
    rfl rfl (whole n).symm.continuous (whole n).continuous

instance (n : ℕ) : Nonempty (Whole n) := ⟨whole n 0⟩

def reindex {n m : ℕ} (e : n = m) : E n ≃ₜ E m := e ▸ Homeomorph.refl _

section Faces
variable {Y : Type} [TopologicalSpace Y] {l : X → Y}

def face (h : Patch i) {n : ℕ} (e : P.dim = n) (hl : Topology.IsOpenEmbedding l)
    (a : X) : ModelChart n .euclidean Y :=
  ((h.chart a).trans ((reindex e).trans (whole n)).toOpenPartialHomeomorph).lift_openEmbedding hl

omit [T2Space X] [SecondCountableTopology X] in
theorem face_src (h : Patch i) {n : ℕ} (e : P.dim = n) (hl : Topology.IsOpenEmbedding l)
    (a : X) : (face h e hl a).source = l '' (h.chart a).source := by
  unfold face
  rw [OpenPartialHomeomorph.lift_openEmbedding_source]
  simp

omit [T2Space X] [SecondCountableTopology X] in
theorem face_val (h : Patch i) {n : ℕ} (e : P.dim = n) (hl : Topology.IsOpenEmbedding l)
    (a x : X) : (face h e hl a (l x)).val = reindex e (h.chart a x) := by
  unfold face
  rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
  rfl

omit [T2Space X] [SecondCountableTopology X] in
theorem face_change (h : Patch i) {n : ℕ} (e : P.dim = n) (hl : Topology.IsOpenEmbedding l)
    (a b : X) (y : Y) (ha : y ∈ (face h e hl a).source) (hb : y ∈ (face h e hl b).source) :
    ExtendsAt (face h e hl a) (face h e hl b) y := by
  subst n
  rw [face_src] at ha hb
  obtain ⟨x,hx,rfl⟩ := ha
  obtain ⟨z,hz,he⟩ := hb
  obtain rfl := hl.injective he
  obtain ⟨U,hu,hm,g,hg,he⟩ := h.change hx hz
  refine ⟨U,hu,by rw [face_val]; exact hm,g,hg,?_⟩
  rw [← hl.map_nhds_eq]
  apply eventually_map.mpr
  filter_upwards [he] with z hez
  rw [face_val,face_val]
  exact hez
end Faces

section Sum
variable {Y : Type} [TopologicalSpace Y] {j : Y → P'}
  (h : Patch i) (k : Patch j) (e : P.dim = P'.dim)

def sumChart : X ⊕ Y → ModelChart P.dim .euclidean (X ⊕ Y) :=
  Sum.elim (face h rfl .inl) (face k e.symm .inr)

omit [T2Space X] [SecondCountableTopology X] in
theorem sum_mem (z : X ⊕ Y) : z ∈ (sumChart h k e z).source := by
  cases z with
  | inl x => simp only [sumChart,Sum.elim_inl,face_src]; exact ⟨x,h.mem x,rfl⟩
  | inr y => simp only [sumChart,Sum.elim_inr,face_src]; exact ⟨y,k.mem y,rfl⟩

omit [T2Space X] [SecondCountableTopology X] in
theorem sum_change (a b z : X ⊕ Y) (ha : z ∈ (sumChart h k e a).source)
    (hb : z ∈ (sumChart h k e b).source) :
    ExtendsAt (sumChart h k e a) (sumChart h k e b) z := by
  cases a <;> cases b
  · exact face_change h rfl .inl _ _ _ ha hb
  · cases z <;> simp [sumChart,face_src] at ha hb
  · cases z <;> simp [sumChart,face_src] at ha hb
  · exact face_change k e.symm .inr _ _ _ ha hb

variable [T2Space Y] [SecondCountableTopology Y]

def rim : Space :=
  preferred (model P.dim) (fun _ => rfl) (sumChart h k e) (sum_mem h k e) (sum_change h k e)

theorem rim_closed : (rim h k e).model.boundary (rim h k e) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro z
  have he : range (rim h k e).model = univ := (model P.dim).range_eq_target
  change ¬ (rim h k e).model.IsBoundaryPoint z
  rw [ModelWithCorners.isBoundaryPoint_iff,he,frontier_univ]
  exact notMem_empty _

theorem rim_left (x z : X) :
    extChartAt (M := rim h k e) (rim h k e).model (.inl x) (.inl z) =
    extChartAt P.model (i x) (i z) :=
  face_val h rfl (Topology.IsOpenEmbedding.inl (Y := Y)) x z

theorem rim_right (y z : Y) :
    extChartAt (M := rim h k e) (rim h k e).model (.inr y) (.inr z) =
    reindex e.symm (extChartAt P'.model (j y) (j z)) :=
  face_val k e.symm (Topology.IsOpenEmbedding.inr (X := X)) y z
end Sum

abbrev loc (M : Space) (a : M) := trivializationAt (E M.dim) (TangentSpace M.model) a
def readV (M : Space) (a : M) (v : TB M) : E M.dim := (loc M a v).2

theorem read_eq (M : Space) (a : M) (v : TB M)
    (hv : v.1 ∈ (extChartAt M.model a).source) :
    readV M a v = mfderiv M.model 𝓘(ℝ,E M.dim) (extChartAt M.model a) v.1 v.2 := by
  have hd := (contMDiffAt_extChartAt' (I := M.model) (x := a) (n := ∞)
    (x' := v.1) (by rwa [← extChartAt_source M.model])).mdifferentiableAt (by simp)
  rw [mfderiv, ite_eq_left hd]
  rfl

def initL (n : ℕ) : E (n+1) →L[ℝ] E n :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj j.castSucc

def lastL (n : ℕ) : E (n+1) →L[ℝ] ℝ := ContinuousLinearMap.proj (Fin.last n)

namespace Patch
variable (h : Patch i)

def sp : h.space → P := fun z : unitInterval × X => i z.2
def time : h.space → ℝ := fun z : unitInterval × X => z.1.val

theorem init_eq (a : unitInterval × X) :
    extChartAt P.model (i a.2) ∘ h.sp =
    initL P.dim ∘ extChartAt (M := h.space) h.space.model a := by
  funext x j
  simp only [Function.comp_apply,h.ext,initL,ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.proj_apply,joinTime,Fin.snoc_castSucc]
  rfl

theorem last_eq (a : unitInterval × X) :
    clock a.1 ∘ h.time = lastL P.dim ∘ extChartAt (M := h.space) h.space.model a := by
  funext x
  simp only [Function.comp_apply,h.ext,lastL,ContinuousLinearMap.proj_apply,joinTime,Fin.snoc_last]
  rfl

theorem smooth_sp : SmoothMap h.space P h.sp := by
  intro x
  rw [contMDiffAt_iff_target]
  refine ⟨(h.emb.continuous.comp continuous_snd).continuousAt,?_⟩
  rw [show h.sp x = i (Prod.snd (x : unitInterval × X)) from rfl,h.init_eq]
  exact (initL P.dim).contDiff.contDiffAt.contMDiffAt.comp _ contMDiffAt_extChartAt

theorem Dsp (x : h.space) (v : Tangent h.space x) :
    mfderiv h.space.model P.model h.sp x v = initL P.dim v := by
  have : IsManifold h.space.model 1 h.space := h.space.regular.of_le (by simp)
  have H := mfderiv_comp x (g := extChartAt P.model (h.sp x))
    (contMDiffAt_extChartAt (n := ∞) |>.mdifferentiableAt (by simp))
    ((h.smooth_sp x).mdifferentiableAt (by simp))
  rw [mfderiv_extChartAt_self,ContinuousLinearMap.id_comp] at H
  rw [← H,show extChartAt P.model (h.sp x) ∘ h.sp = _ from h.init_eq x,
    mfderiv_comp _ (initL P.dim).differentiableAt.mdifferentiableAt
      (contMDiffAt_extChartAt (n := ∞) |>.mdifferentiableAt (by simp)),
    mfderiv_extChartAt_self,mfderiv_eq_fderiv,ContinuousLinearMap.fderiv]
  rfl

theorem read_sp (a : unitInterval × X) (v : TB h.space)
    (hv : v.1 ∈ (extChartAt (M := h.space) h.space.model a).source)
    (hs : h.sp v.1 ∈ (extChartAt P.model (i a.2)).source) :
    readV P (i a.2) ⟨h.sp v.1,initL P.dim v.2⟩ = initL P.dim (readV h.space a v) := by
  have hd := (contMDiffAt_extChartAt' (I := P.model) (x := i a.2) (n := ∞)
    (x' := h.sp v.1) (by rwa [← extChartAt_source P.model])).mdifferentiableAt (by simp)
  have hz := (contMDiffAt_extChartAt' (M := h.space) (I := h.space.model) (x := (a : h.space)) (n := ∞)
    (x' := v.1) (by rwa [← extChartAt_source (M := h.space) h.space.model])).mdifferentiableAt (by simp)
  have H := mfderiv_comp v.1 hd ((h.smooth_sp v.1).mdifferentiableAt (by simp))
  rw [h.init_eq, mfderiv_comp _ (initL P.dim).differentiableAt.mdifferentiableAt hz,
    mfderiv_eq_fderiv,ContinuousLinearMap.fderiv] at H
  rw [read_eq _ _ _ hs,read_eq _ _ _ hv]
  exact (congrArg (mfderiv P.model 𝓘(ℝ,E P.dim) (extChartAt P.model (i a.2)) (h.sp v.1))
    (h.Dsp v.1 v.2).symm).trans (DFunLike.congr_fun H.symm _)

theorem clock_smooth (t : unitInterval) : ContDiff ℝ ∞ (clock t) := by
  unfold clock; split <;> fun_prop

theorem clock_D (t : unitInterval) (r v : ℝ) : fderiv ℝ (clock t) r v = speed t v := by
  unfold clock speed
  split
  · have hh := (hasFDerivAt_const (𝕜 := ℝ) (1:ℝ) r).sub (hasFDerivAt_id (𝕜 := ℝ) r)
    exact (DFunLike.congr_fun hh.fderiv v).trans (by simp)
  · simp

theorem speed_inv (t : unitInterval) (v : ℝ) : speed t (speed t v) = v := by
  unfold speed; split <;> simp

theorem physical (a : unitInterval × X) (v : TB h.space)
    (hv : v.1 ∈ (extChartAt (M := h.space) h.space.model a).source) :
    mfderiv h.space.model 𝓘(ℝ,ℝ) h.time v.1 v.2 =
      speed a.1 (lastL P.dim (readV h.space a v)) := by
  have hz := (contMDiffAt_extChartAt' (M := h.space) (I := h.space.model) (x := a) (n := ∞)
    (x' := v.1) (by rwa [← extChartAt_source (M := h.space) h.space.model])).mdifferentiableAt (by simp)
  have he : h.time = clock a.1 ∘ (lastL P.dim ∘ extChartAt (M := h.space) h.space.model a) := by
    rw [← h.last_eq]
    funext z
    simp only [Function.comp_apply,clock]
    split <;> simp
  have hl := (lastL P.dim).differentiableAt.mdifferentiableAt (x := extChartAt (M := h.space) h.space.model a v.1)
  rw [he,mfderiv_comp _ (((clock_smooth a.1).differentiable (by simp) _).mdifferentiableAt)
    (hl.comp _ hz),mfderiv_comp _ hl hz,mfderiv_eq_fderiv,mfderiv_eq_fderiv,
    (lastL P.dim).fderiv,read_eq _ _ _ hv]
  exact clock_D _ _ _

def tm (z : h.space) := (z : unitInterval × X).1

theorem read_time (a : unitInterval × X) (v : TB h.space)
    (hv : v.1 ∈ (extChartAt (M := h.space) h.space.model a).source) :
    speed (h.tm v.1) (lastL P.dim v.2) = speed a.1 (lastL P.dim (readV h.space a v)) := by
  have H := h.physical v.1 v (mem_extChartAt_source (I := h.space.model) v.1)
  rw [read_eq _ _ _ (mem_extChartAt_source _),mfderiv_extChartAt_self] at H
  exact H.symm.trans (h.physical a v hv)

def spatialV (v : TB h.space) : TB P := ⟨h.sp v.1,initL P.dim v.2⟩
def timeV (v : TB h.space) := speed (h.tm v.1) (lastL P.dim v.2)

/-- Test tangent continuity in a fixed chart to account for the switch of time coordinate at 1. -/
theorem continuous_iff {Y : Type} [TopologicalSpace Y] (f : Y → TB h.space) :
    Continuous f ↔ Continuous (fun y => h.tm (f y).1) ∧ Continuous (h.timeV ∘ f) ∧
      Continuous (h.spatialV ∘ f) := by
  simp only [continuous_iff_continuousAt, ← forall_and]
  apply forall_congr'
  intro y
  rw [FiberBundle.continuousAt_totalSpace,FiberBundle.continuousAt_totalSpace]
  let a : unitInterval × X := (f y).1
  have base : ContinuousAt (fun z => (f z).1) y ↔
      ContinuousAt (fun z => h.tm (f z).1) y ∧ ContinuousAt (fun z => (h.spatialV (f z)).1) y := by
    rw [show (fun z => (h.spatialV (f z)).1) = i ∘ (fun z => ((f z).1 : unitInterval × X).2) from rfl,
      ← h.emb.isEmbedding.continuousAt_iff]
    exact ⟨fun (hc : ContinuousAt (fun z => ((f z).1 : unitInterval × X)) y) => ⟨hc.fst,hc.snd⟩,fun p => p.1.prodMk p.2⟩
  have aux (hb : ContinuousAt (fun z => (f z).1) y) :
      ContinuousAt (fun z => readV h.space a (f z)) y ↔
      ContinuousAt (h.timeV ∘ f) y ∧
      ContinuousAt (fun z => readV P (i a.2) (h.spatialV (f z))) y := by
    let g := fun z => readV h.space a (f z)
    have hc : Continuous (speed a.1) := by unfold speed; split <;> fun_prop
    have ht : h.timeV ∘ f =ᶠ[𝓝 y] fun z => speed a.1 (lastL P.dim (g z)) := by
      filter_upwards [hb.preimage_mem_nhds (extChartAt_source_mem_nhds (I := h.space.model)
        (f y).1)] with z hz
      exact h.read_time a (f z) hz
    have hs : (fun z => readV P (i a.2) (h.spatialV (f z))) =ᶠ[𝓝 y] fun z => initL P.dim (g z) := by
      filter_upwards [hb.preimage_mem_nhds (extChartAt_source_mem_nhds (I := h.space.model)
        (f y).1), (base.mp hb).2.preimage_mem_nhds
        (extChartAt_source_mem_nhds (I := P.model) (i a.2))] with z hz hz'
      exact h.read_sp a (f z) hz hz'
    have cong {Z : Type} [TopologicalSpace Z] {u v : Y → Z} (e : u =ᶠ[𝓝 y] v) : ContinuousAt u y ↔ ContinuousAt v y := ⟨fun c => c.congr e, fun c => c.congr e.symm⟩
    rw [cong ht,cong hs]
    constructor
    · intro hg
      exact ⟨hc.continuousAt.comp ((lastL P.dim).continuous.continuousAt.comp hg),
        (initL P.dim).continuous.continuousAt.comp hg⟩
    · rintro ⟨ht',hs'⟩
      have hl := hc.continuousAt.comp ht'
      simp only [Function.comp_def,speed_inv] at hl
      have H := (joinHomeo P.dim).continuous.continuousAt.comp (hs'.prodMk hl)
      change ContinuousAt (fun z => Fin.snoc (Fin.init (g z)) (g z (Fin.last P.dim))) y at H
      simpa only [Fin.snoc_init_self] using H
  constructor
  · rintro ⟨hb,hg⟩
    exact ⟨(base.mp hb).1,((aux hb).mp hg).1,(base.mp hb).2,((aux hb).mp hg).2⟩
  · rintro ⟨ht,hv,hs,hw⟩
    exact ⟨base.mpr ⟨ht,hs⟩,(aux (base.mpr ⟨ht,hs⟩)).mpr ⟨hv,hw⟩⟩

def bundle (v : TB h.space) := (h.tm v.1,h.timeV v,h.spatialV v)

def combine (t : unitInterval) (s : ℝ) (x : X) (v : E P.dim) : TB h.space :=
  ⟨(t,x),joinTime (v,speed t s)⟩

theorem combine_bundle (v : TB h.space) :
    h.combine (h.tm v.1) (h.timeV v) ((v.1 : unitInterval × X).2) (initL P.dim v.2) = v := by
  rcases v with ⟨z,v⟩
  change (⟨z, joinTime (Fin.init v, speed (h.tm z) (speed (h.tm z) (v (Fin.last P.dim))))⟩ :
    TB h.space) = _
  rw [speed_inv]
  simp [joinTime]

theorem bundle_combine (t : unitInterval) (s : ℝ) (x : X) (v : E P.dim) :
    h.bundle (h.combine t s x v) = (t,s,(⟨i x,v⟩ : TB P)) := by
  change (t,speed t (joinTime (v,speed t s) (Fin.last P.dim)),
    (⟨i x,Fin.init (joinTime (v,speed t s))⟩ : TB P)) = _
  simp [joinTime,speed_inv]

theorem cont_bundle {Y : Type} [TopologicalSpace Y] (f : Y → TB h.space) :
    Continuous f ↔ Continuous (h.bundle ∘ f) := by
  rw [h.continuous_iff]
  exact ⟨fun p => p.1.prodMk (p.2.1.prodMk p.2.2),fun p => ⟨p.fst,p.snd.fst,p.snd.snd⟩⟩

def cylinder (o : GEO12.Orientation h.space) : Cylinder P i where
  Z := h.space
  dim := rfl
  base := Homeomorph.refl _
  boundary := h.boundary
  chart z := Eventually.of_forall fun w => h.ext z w
  ori := o
end Patch

theorem closedPatch (S : Sphere P) : Patch (id : P → P) where
  emb := .id
  inside x := by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    change x ∉ P.model.boundary P
    simp [S.closed.2]

theorem openPatch (M : Space) : Patch (Subtype.val : Inside M → M) where
  emb := (ModelWithCorners.isOpen_interior (I := M.model) (n := ∞) (by simp)).isOpenEmbedding_subtypeVal
  inside x := x.property

def closedSplit (S : Sphere P) :
    TB (closedPatch S).space ≃ₜ unitInterval × ℝ × TB P where
  toFun := (closedPatch S).bundle
  invFun v := (closedPatch S).combine v.1 v.2.1 v.2.2.1 v.2.2.2
  left_inv := (closedPatch S).combine_bundle
  right_inv v := (closedPatch S).bundle_combine _ _ _ _
  continuous_toFun := ((closedPatch S).cont_bundle id).mp continuous_id
  continuous_invFun := by
    apply ((closedPatch S).cont_bundle _).mpr
    convert continuous_id using 1
    funext v
    exact (closedPatch S).bundle_combine _ _ _ _

def openSplit (M : Space) :
    TB (openPatch M).space ≃ₜ unitInterval × ℝ × InsideTB M where
  toFun v := ((openPatch M).tm v.1,(openPatch M).timeV v,
    ⟨(openPatch M).spatialV v,((v.1 : unitInterval × Inside M).2).property⟩)
  invFun v := (openPatch M).combine v.1 v.2.1 ⟨v.2.2.val.1,v.2.2.property⟩ v.2.2.val.2
  left_inv := (openPatch M).combine_bundle
  right_inv v := by
    have H := (openPatch M).bundle_combine v.1 v.2.1 ⟨v.2.2.val.1,v.2.2.property⟩ v.2.2.val.2
    exact Prod.ext rfl (Prod.ext (congrArg (fun p => p.2.1) H)
      (Subtype.ext (congrArg (fun p => p.2.2) H)))
  continuous_toFun := by
    have H := ((openPatch M).cont_bundle id).mp continuous_id
    exact H.fst.prodMk (H.snd.fst.prodMk (H.snd.snd.subtype_mk _))
  continuous_invFun := by
    apply ((openPatch M).cont_bundle _).mpr
    convert (show Continuous (fun v : unitInterval × ℝ × InsideTB M =>
      (v.1,v.2.1,v.2.2.val)) by fun_prop) using 1
    funext v
    exact (openPatch M).bundle_combine _ _ _ _

section Signs
def pol (r : ℝ) : ℝ := if 0 < r then 1 else -1

theorem pol_mul {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) : pol (a*b) = pol a * pol b := by
  rcases ha.lt_or_gt with h|h <;> rcases hb.lt_or_gt with k|k <;>
    unfold pol <;> split_ifs <;> nlinarith

theorem det_nz {n : ℕ} (a b : Module.Basis (Fin n) ℝ (E n)) :
    (a.toMatrix b).det ≠ 0 := (a.isUnit_det b).ne_zero

theorem pol_change {n : ℕ} (a b c : Module.Basis (Fin n) ℝ (E n)) :
    pol (a.toMatrix c).det = pol (a.toMatrix b).det * pol (b.toMatrix c).det := by
  rw [← a.toMatrix_mul_toMatrix b c,Matrix.det_mul,pol_mul (det_nz _ _) (det_nz _ _)]

def std (M : Space) (x : M) : Frame M x := Pi.basisFun ℝ _

variable {M : Space}
def localB (M : Space) (a x : M) : Frame M x :=
  if h : x ∈ (loc M a).baseSet then
    (loc M a).basisAt (Pi.basisFun ℝ (Fin M.dim)) h else std M x

theorem localB_smooth (M : Space) (a : M) :
    FrameOn M (loc M a).baseSet (localB M a) := by
  intro i
  apply ((loc M a).contMDiffOn_localFrame_baseSet (I := M.model)
    (Pi.basisFun ℝ (Fin M.dim)) i (n := ∞)).congr
  intro x hx
  simp only [localB, dite_eq_left hx, Bundle.Trivialization.localFrame_apply_of_mem_baseSet _ _ hx]

theorem localB_coord (M : Space) (a x : M) (hx : x ∈ (loc M a).baseSet)
    (v : Tangent M x) (j : Fin M.dim) :
    (localB M a x).repr v j = readV M a ⟨x,v⟩ j := by
  rw [localB,dite_eq_left hx]
  simp [Bundle.Trivialization.basisAt,readV]

theorem pol_cont {Y : Type} [TopologicalSpace Y] {y : Y} {f : Y → ℝ}
    (hf : ContinuousAt f y) (hn : f y ≠ 0) : ContinuousAt (fun z => pol (f z)) y := by
  rcases hn.lt_or_gt with h|h
  · apply (continuousAt_const (y := (-1:ℝ))).congr
    filter_upwards [hf.eventually (gt_mem_nhds h)] with z hz
    simp [pol,not_lt.mpr (le_of_lt hz)]
  · apply (continuousAt_const (y := (1:ℝ))).congr
    filter_upwards [hf.eventually (lt_mem_nhds h)] with z hz
    simp [pol,hz]

theorem matrix_cont {Y : Type} [TopologicalSpace Y] {y : Y} {n : ℕ}
    {f : Y → Matrix (Fin n) (Fin n) ℝ}
    (hf : ∀ j k, ContinuousAt (fun z => f z j k) y) (hn : (f y).det ≠ 0) :
    ContinuousAt (fun z => pol (f z).det) y := by
  have H : ContinuousAt f y := continuousAt_pi.mpr fun j => continuousAt_pi.mpr (hf j)
  exact pol_cont ((continuous_id.matrix_det).continuousAt.comp H) hn

theorem coord_cont {Y : Type} [TopologicalSpace Y] {y : Y} {f : Y → M}
    {v : ∀ z, Tangent M (f z)}
    (hv : ContinuousAt (fun z => (⟨f z,v z⟩ : TB M)) y) (j : Fin M.dim) :
    ContinuousAt (fun z => (localB M (f y) (f z)).repr (v z) j) y := by
  obtain ⟨hc,hd⟩ := (FiberBundle.continuousAt_totalSpace _ _).mp hv
  apply ((continuous_apply j).continuousAt.comp hd).congr
  filter_upwards [hc.preimage_mem_nhds ((loc M (f y)).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt _ _ _))] with z hz
  exact (localB_coord M _ _ hz (v z) j).symm

theorem ori_cont {Y : Type} [TopologicalSpace Y] (o : GEO12.Orientation M)
    {y : Y} {f : Y → M} (hf : ContinuousAt f y) :
    ContinuousAt (fun z => o.sign (f z) (localB M (f y) (f z))) y :=
  ((o.continuous _ (loc M (f y)).open_baseSet _ (localB_smooth M (f y))).continuousAt
    ((loc M (f y)).open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt _ _ _))).comp hf

theorem ori_frames {Y : Type} [TopologicalSpace Y] (o : GEO12.Orientation M)
    {y : Y} {f : Y → M} (hf : ContinuousAt f y) (b : ∀ z, Frame M (f z))
    (hb : ∀ j, ContinuousAt (fun z => (⟨f z,b z j⟩ : TB M)) y) :
    ContinuousAt (fun z => o.sign (f z) (b z)) y := by
  let a := fun z => localB M (f y) (f z)
  have H := matrix_cont (f := fun z => (a z).toMatrix (b z))
    (fun j k => coord_cont (f := f) (v := fun z => b z k) (hb k) j) (det_nz _ _)
  exact (H.mul (ori_cont o hf)).congr (Eventually.of_forall fun z => (o.change _ (a z) _).symm)

end Signs

section Lift
abbrev Basis (n : ℕ) := Module.Basis (Fin n) ℝ (E n)

variable {n : ℕ}
/-- Read a tangent vector in physical time first, then in the given spatial frame. -/
def axes (t : unitInterval) (a : Basis n) : E (n+1) ≃ₗ[ℝ] E (n+1) where
  toFun v := Fin.cons (speed t (lastL n v)) (a.equivFun (initL n v))
  invFun w := joinTime (a.equivFun.symm (Fin.tail w),speed t (w 0))
  left_inv v := by
    simp only [Fin.tail_cons,Fin.cons_zero,LinearEquiv.symm_apply_apply,Patch.speed_inv]
    exact Fin.snoc_init_self v
  right_inv w := by
    have he (v : E n) (r : ℝ) : initL n (joinTime (v,r)) = v := by
      funext j; simp [joinTime,initL]
    dsimp only
    rw [he,LinearEquiv.apply_symm_apply]
    simp [lastL,joinTime,Patch.speed_inv]
  map_add' v w := by
    funext j
    cases j using Fin.cases <;> simp [speed]; split <;> ring
  map_smul' r v := by
    funext j
    cases j using Fin.cases <;> simp [speed]

def lifted (t : unitInterval) (a : Basis n) : Basis (n+1) :=
  Module.Basis.ofEquivFun (axes t a)

theorem row0 (t : unitInterval) (a : Basis n) (v : E (n+1)) :
    (lifted t a).repr v 0 = speed t (lastL n v) := by
  rw [← Module.Basis.equivFun_apply, lifted,Module.Basis.equivFun_ofEquivFun]
  simp [axes]

theorem rowS (t : unitInterval) (a : Basis n) (v : E (n+1)) (j : Fin n) :
    (lifted t a).repr v j.succ = a.repr (initL n v) j := by
  rw [← Module.Basis.equivFun_apply, lifted,Module.Basis.equivFun_ofEquivFun]
  simp [axes,Module.Basis.equivFun_apply]

theorem row_det (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (h : ∀ j : Fin n, A 0 j.succ = 0) :
    A.det = A 0 0 * (A.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ]
  simp [h]

theorem lifted_det (t : unitInterval) (a b : Basis n) :
    ((lifted t a).toMatrix (lifted t b)).det = (a.toMatrix b).det := by
  have ht (j) : speed t (lastL n (lifted t b j)) = if j = 0 then 1 else 0 := by
    rw [← row0 t b, Module.Basis.repr_self]
    simp [Finsupp.single_apply]
  have hs (j : Fin n) : initL n (lifted t b j.succ) = b j := by
    apply b.repr.injective
    ext k
    rw [← rowS t b,Module.Basis.repr_self,Module.Basis.repr_self]
    simp [Finsupp.single_apply]
  rw [row_det _ (by intro j; simp [Module.Basis.toMatrix_apply,row0,ht])]
  simp only [Module.Basis.toMatrix_apply,row0,ht,ite_true,one_mul]
  congr 1
  ext j k
  simp [Module.Basis.toMatrix_apply,rowS,hs]
end Lift

namespace Patch
variable (h : Patch i) (u : GEO12.Orientation P)

def sgn (x : h.space) (b : Frame h.space x) :=
  pol ((lifted (h.tm x) (std P (h.sp x))).toMatrix b).det * u.sign (h.sp x) (std P (h.sp x))

theorem sgn_eq (x : h.space) (b : Frame h.space x) (a : Frame P (h.sp x)) :
    h.sgn u x b = pol ((lifted (h.tm x) a).toMatrix b).det * u.sign (h.sp x) a := by
  unfold sgn
  erw [pol_change (lifted (h.tm x) (std P (h.sp x))) (lifted (h.tm x) a) b,lifted_det,u.change _ (std P _) a]
  unfold pol
  exact (mul_assoc _ _ _).trans (mul_left_comm _ _ _)

def orientation : GEO12.Orientation h.space where
  sign := h.sgn u
  unit x b := by unfold sgn pol; rw [abs_mul,u.unit]; split <;> norm_num
  change x b c := by
    unfold sgn
    erw [pol_change (lifted (h.tm x) (std P (h.sp x))) b c]
    unfold pol
    exact (mul_assoc _ _ _).trans (mul_left_comm _ _ _)
  continuous U ho b hb := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    let a := fun z => localB P (h.sp x) (h.sp z)
    have hc (k) : ContinuousAt (fun z => (⟨z,b z k⟩ : TB h.space)) x :=
      (hb k).continuousOn.continuousAt (ho.mem_nhds hx)
    have ht := (h.continuous_iff id).mp continuous_id
    have hm : ContinuousAt (fun z => pol ((lifted (h.tm z) (a z)).toMatrix (b z)).det) x := by
      refine matrix_cont (f := fun z => (lifted (h.tm z) (a z)).toMatrix (b z)) ?_ (det_nz _ _)
      intro j k
      cases j using Fin.cases with
      | zero =>
        simp only [Module.Basis.toMatrix_apply,row0]
        exact ht.2.1.continuousAt.comp (hc k)
      | succ j =>
        simp only [Module.Basis.toMatrix_apply,rowS]
        exact coord_cont (f := h.sp) (v := fun z => initL P.dim (b z k))
          (ht.2.2.continuousAt.comp (hc k)) j
    have hs := (ContMDiff.continuous h.smooth_sp).continuousAt (x := x)
    exact (hm.mul (ori_cont u hs)).congr
      (Eventually.of_forall fun z => (h.sgn_eq u z (b z) (a z)).symm)
end Patch

section Mark
variable {M Q : Space}

theorem chart_linear {f : Q → M} (x : Q) (hc : ContinuousAt f x)
    (L : E Q.dim →L[ℝ] E M.dim)
    (he : (extChartAt M.model (f x)) ∘ f =ᶠ[𝓝 x] L ∘ extChartAt Q.model x) :
    ContMDiffAt Q.model M.model ∞ f x ∧
      ∀ v, mfderiv Q.model M.model f x v = L v := by
  have hs := (L.contDiff (n := ∞)).contDiffAt.contMDiffAt.comp x
    (contMDiffAt_extChartAt (I := Q.model) (x := x))
  have hf := contMDiffAt_iff_target.mpr ⟨hc,hs.congr_of_eventuallyEq he⟩
  refine ⟨hf,fun v => ?_⟩
  have H := mfderiv_comp x (g := extChartAt M.model (f x))
    (contMDiffAt_extChartAt (n := ∞) |>.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp))
  rw [he.mfderiv_eq, mfderiv_comp _ L.differentiableAt.mdifferentiableAt
    (contMDiffAt_extChartAt (n := ∞) |>.mdifferentiableAt (by simp)),
    mfderiv_extChartAt_self,mfderiv_extChartAt_self,mfderiv_eq_fderiv,L.fderiv] at H
  exact DFunLike.congr_fun H.symm v

def castL {n m : ℕ} (e : n = m) : E n ≃L[ℝ] E m := e ▸ ContinuousLinearEquiv.refl ℝ _
theorem castL_val {n m : ℕ} (e : n = m) (v : E n) (j : Fin m) :
    castL e v j = v (Fin.cast e.symm j) := by subst m; rfl

theorem castL_std {n m : ℕ} (e : n = m) (j : Fin m) :
    castL e (Pi.basisFun ℝ _ (Fin.cast e.symm j)) = Pi.basisFun ℝ _ j := by subst m; rfl

theorem pull_chart (e : Q.dim = M.dim) {f : Q → M} (x : Q) (hc : ContinuousAt f x)
    (he : extChartAt Q.model x =ᶠ[𝓝 x] reindex e.symm ∘ extChartAt M.model (f x) ∘ f) :
    ContMDiffAt Q.model M.model ∞ f x ∧
      ∀ v, mfderiv Q.model M.model f x v = castL e v := by
  apply chart_linear x hc (castL e).toContinuousLinearMap
  filter_upwards [he] with z hz
  simp only [Function.comp_apply, hz]
  exact (show ∀ {n m} (d : n = m) (v : E m), v = castL d (reindex d.symm v) by
    intro n m d; subst m; intro; rfl) e _

def D (Q M : Space) (f : Q → M) (x : Q) : E Q.dim →L[ℝ] E M.dim :=
  mfderiv Q.model M.model f x

structure Good (Q M : Space) (p : Q → M) : Prop where
  smooth : SmoothMap Q M p
  bij : ∀ x, Function.Bijective (D Q M p x)

def Good.iso {p : Q → M} (g : Good Q M p) (x : Q) : Tangent Q x ≃ₗ[ℝ] Tangent M (p x) :=
  LinearEquiv.ofBijective (mfderiv Q.model M.model p x).toLinearMap (g.bij x)

theorem Good.comp {p : Q → M} {f : M → P} (g : Good Q M p) (k : Good M P f) :
    Good Q P (f ∘ p) := by
  refine ⟨(ContMDiff.comp k.smooth g.smooth),fun x => ?_⟩
  unfold D
  rw [mfderiv_comp _ ((k.smooth _).mdifferentiableAt (by simp))
    ((g.smooth _).mdifferentiableAt (by simp))]
  exact (k.bij _).comp (g.bij _)

def Good.frame {p : Q → M} (g : Good Q M p) (e : Q.dim = M.dim)
    (x : Q) (b : Frame Q x) : Frame M (p x) :=
  (b.map (g.iso x)).reindex (finCongr e)

theorem Good.frame_apply {p : Q → M} (g : Good Q M p) (e : Q.dim = M.dim)
    (x : Q) (b : Frame Q x) (j : Fin M.dim) :
    g.frame e x b j = D Q M p x (b (Fin.cast e.symm j)) := by
  rw [frame,Module.Basis.reindex_apply,Module.Basis.map_apply]
  rfl

def Good.pull {p : Q → M} (g : Good Q M p) (e : Q.dim = M.dim)
    (u : GEO12.Orientation M) (s : Q → ℝ) (hs : Continuous s) (hu : ∀ x, |s x| = 1) :
    GEO12.Orientation Q where
  sign x b := s x * u.sign (p x) (g.frame e x b)
  unit x b := by rw [abs_mul,hu,u.unit,mul_one]
  change x b c := by
    have he : ((g.frame e x b).toMatrix (g.frame e x c)).det = (b.toMatrix c).det := by
      have aux {n m : ℕ} (e : n = m) (b c : Basis n) (L : E n ≃ₗ[ℝ] E m) :
          (((b.map L).reindex (finCongr e)).toMatrix ((c.map L).reindex (finCongr e))).det = (b.toMatrix c).det := by
        subst m
        have hh (a : Basis n) : a.reindex (finCongr (rfl : n = n)) = a := by
          ext j; rw [Module.Basis.reindex_apply]; rfl
        rw [hh,hh]
        rw [Module.Basis.toMatrix_map]
        simp [Function.comp_def]
      exact aux e b c (g.iso x)
    rw [u.change _ (g.frame e x b),he,mul_left_comm]
  continuous U ho b hb := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    apply hs.continuousAt.mul
    refine ori_frames u (ContMDiff.continuous g.smooth).continuousAt
      (fun z => g.frame e z (b z)) ?_
    intro j
    simp only [frame_apply]
    exact (ContMDiff.continuous_tangentMap g.smooth (by simp)).continuousAt.comp
      ((hb (Fin.cast e.symm j)).continuousOn.continuousAt (ho.mem_nhds hx))

theorem sideD {Y : Type} [TopologicalSpace Y] {l : Y → Q} (hl : Topology.IsOpenEmbedding l)
    {j : Y → P'} (hj : Continuous j) (d : Q.dim = P'.dim)
    (c : ∀ y z, extChartAt Q.model (l y) (l z) = reindex d.symm (extChartAt P'.model (j y) (j z)))
    {p : Q → P} {f : P' → P} (g : Good P' P f) (hp : ∀ y, p (l y) = f (j y)) (y : Y) :
    ContMDiffAt Q.model P.model ∞ p (l y) ∧
      ∀ v, D Q P p (l y) v = D P' P f (j y) (castL d v) := by
  have : Nonempty Y := ⟨y⟩
  let r := j ∘ Function.invFun l
  have hr (z) : r (l z) = j z := by simp [r,Function.leftInverse_invFun hl.injective z]
  have hc : ContinuousAt r (l y) := by
    rw [ContinuousAt,← hl.map_nhds_eq,tendsto_map'_iff,hr,show r ∘ l = j from funext hr]
    exact hj.continuousAt
  have he : extChartAt Q.model (l y) =ᶠ[𝓝 (l y)]
      reindex d.symm ∘ extChartAt P'.model (r (l y)) ∘ r := by
    rw [← hl.map_nhds_eq]
    apply eventually_map.mpr
    exact Eventually.of_forall (fun z => by simp only [Function.comp_apply,hr,c])
  obtain ⟨hm,hd⟩ := pull_chart d _ hc he
  have eq : p =ᶠ[𝓝 (l y)] f ∘ r := by
    rw [← hl.map_nhds_eq]
    apply eventually_map.mpr
    exact Eventually.of_forall (fun z => by simp [hp,hr])
  refine ⟨((g.smooth _).comp _ hm).congr_of_eventuallyEq eq,fun v => ?_⟩
  unfold D
  rw [eq.mfderiv_eq,mfderiv_comp _ ((g.smooth _).mdifferentiableAt (by simp))
    (hm.mdifferentiableAt (by simp))]
  change D P' P f (r (l y)) (mfderiv Q.model P'.model r (l y) v) = _
  rw [hd,hr]
  rfl

theorem good_id (P : Space) : Good P P id := by
  refine ⟨contMDiff_id,fun x => ?_⟩
  unfold D
  rw [mfderiv_id]
  exact Function.bijective_id

theorem good_homeo (j : P ≃ₜ P') (e : P.dim = P'.dim)
    (hj : SmoothMap P P' j) (hk : SmoothMap P' P j.symm) : Good P P' j := by
  refine ⟨hj,fun x => ?_⟩
  have h : (D P' P j.symm (j x)).comp (D P P' j x) = ContinuousLinearMap.id ℝ _ := by
    have hd := mfderiv_comp x ((hk _).mdifferentiableAt (by simp))
      ((hj _).mdifferentiableAt (by simp))
    rw [show j.symm ∘ j = id from funext j.symm_apply_apply,mfderiv_id] at hd
    exact hd.symm
  have hi : Function.Injective (D P P' j x) := by
    intro v w hv
    have H := congrArg (D P' P j.symm (j x)) hv
    change ((D P' P j.symm (j x)).comp (D P P' j x)) v = ((D P' P j.symm (j x)).comp (D P P' j x)) w at H
    rw [h] at H
    exact H
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (D P P' j x).toLinearMap) (by simp [E,e])).mp hi⟩

end Mark

section Assembly
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
  [SecondCountableTopology X] [SecondCountableTopology Y] {i : X → P} {j : Y → P'}

structure Setup (i : X → P) (j : Y → P') where
  h : Patch i
  k : Patch j
  e : P.dim = P'.dim
  r : Y ≃ₜ X
  f : P' → P
  good : Good P' P f
  eq : ∀ y, i (r y) = f (j y)

namespace Setup
variable (s : Setup i j)
abbrev Q := rim s.h s.k s.e
abbrev Z := s.h.space
def enter : s.Q → s.Z := Sum.elim (fun x => (0,x)) (fun y => (1,s.r y))
def p : s.Q → P := s.h.sp ∘ s.enter

theorem enter_emb : Topology.IsEmbedding s.enter := by
  have cl (t : unitInterval) : Topology.IsClosedEmbedding (fun x : X => (t,x)) := by
    refine ⟨isEmbedding_prodMkRight t,?_⟩
    have eq : range (fun x : X => (t,x)) = Prod.fst ⁻¹' ({t} : Set unitInterval) := by
      ext ⟨a,b⟩; simp [eq_comm]
    rw [eq]
    exact isClosed_singleton.preimage continuous_fst
  apply (Topology.IsClosedEmbedding.sumElim (cl 0) ((cl 1).comp s.r.isClosedEmbedding) _).isEmbedding
  rintro (x|y) (z|w) <;> simp

theorem p_left (x : X) :
    ContMDiffAt s.Q.model P.model ∞ s.p (Sum.inl x) ∧
    ∀ v, D s.Q P s.p (Sum.inl x) v = v := by
  have H := sideD (Q := s.Q) (p := s.p) (l := Sum.inl) .inl s.h.emb.continuous rfl
    (rim_left s.h s.k s.e) (good_id P) (fun _ => rfl) x
  refine ⟨H.1,fun v => ?_⟩
  rw [H.2]
  unfold D
  rw [mfderiv_id]
  rfl

theorem p_right (y : Y) :
    ContMDiffAt s.Q.model P.model ∞ s.p (Sum.inr y) ∧
    ∀ v, D s.Q P s.p (Sum.inr y) v = D P' P s.f (j y) (castL s.e v) :=
  sideD (Q := s.Q) (p := s.p) (l := Sum.inr) .inr s.k.emb.continuous s.e
    (rim_right s.h s.k s.e) s.good s.eq y

theorem gp : Good s.Q P s.p := by
  constructor
  · rintro (x|y)
    · exact (s.p_left x).1
    · exact (s.p_right y).1
  · rintro (x|y)
    · rw [funext (s.p_left x).2]
      exact Function.bijective_id
    · rw [funext (s.p_right y).2]
      exact (s.good.bij _).comp (castL s.e).bijective

theorem full : range s.enter = s.Z.model.boundary s.Z := by
  ext z
  refine Iff.trans ?_ (s.h.boundary z).symm
  constructor
  · rintro ⟨x|y,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · let x := (z : unitInterval × X).2
    rintro (ht|ht)
    · exact ⟨.inl x,Prod.ext ht.symm rfl⟩
    · exact ⟨.inr (s.r.symm x),Prod.ext ht.symm (s.r.apply_symm_apply _)⟩

theorem flat (z : s.Q) : ∀ᶠ w in 𝓝 z, s.h.tm (s.enter w) = s.h.tm (s.enter z) := by
  cases z with
  | inl x =>
    change ∀ᶠ w in 𝓝 (Sum.inl x : X ⊕ Y), _
    rw [← Topology.IsOpenEmbedding.inl.map_nhds_eq]
    exact eventually_map.mpr (Eventually.of_forall fun _ => rfl)
  | inr y =>
    change ∀ᶠ w in 𝓝 (Sum.inr y : X ⊕ Y), _
    rw [← Topology.IsOpenEmbedding.inr.map_nhds_eq]
    exact eventually_map.mpr (Eventually.of_forall fun _ => rfl)

theorem enter_smooth : SmoothMap s.Q s.Z s.enter := by
  intro z
  rw [contMDiffAt_iff_target]
  refine ⟨s.enter_emb.continuous.continuousAt,?_⟩
  have hp := (contMDiffAt_iff_target.mp (s.gp.smooth z)).2
  let t := s.h.tm (s.enter z)
  have hc : ContMDiffAt s.Q.model 𝓘(ℝ,ℝ) ∞ (fun _ => clock t t.val) z := contMDiffAt_const
  have hg := (joinTime_smooth P.dim).contDiffAt.contMDiffAt.comp z (hp.prodMk_space hc)
  apply hg.congr_of_eventuallyEq
  filter_upwards [s.flat z] with w hw
  simp only [Function.comp_apply]
  erw [s.h.ext]
  change joinTime (_,clock t (s.h.tm (s.enter w)).val) = _
  rw [hw]
  rfl

theorem horizontal (x : s.Q) (v : E s.Q.dim) :
    initL P.dim (D s.Q s.Z s.enter x v) = D s.Q P s.p x v := by
  have H := mfderiv_comp x ((s.h.smooth_sp _).mdifferentiableAt (by simp))
    ((s.enter_smooth _).mdifferentiableAt (by simp))
  exact (s.h.Dsp _ _).symm.trans (DFunLike.congr_fun H.symm v)

theorem vertical (x : s.Q) (v : E s.Q.dim) :
    lastL P.dim (D s.Q s.Z s.enter x v) = 0 := by
  let z := s.enter x
  let L := lastL P.dim
  have eq : (L ∘ extChartAt s.Z.model z) ∘ s.enter =ᶠ[𝓝 x]
      fun _ => clock (s.h.tm z) (s.h.tm z).val := by
    filter_upwards [s.flat x] with y hy
    erw [← Function.comp_assoc, ← s.h.last_eq]
    change clock (s.h.tm z) (s.h.tm (s.enter y)).val = _
    rw [hy]
  have he := (contMDiffAt_extChartAt (M := s.Z) (I := s.Z.model) (x := z)
    (n := ∞)).mdifferentiableAt (by simp)
  have hl := L.differentiableAt.mdifferentiableAt (x := extChartAt s.Z.model z z)
  have H := mfderiv_comp (f := s.enter) (I := s.Q.model) (I' := s.Z.model) x (hl.comp _ he) ((s.enter_smooth _).mdifferentiableAt (by simp))
  erw [eq.mfderiv_eq,mfderiv_const,mfderiv_comp _ hl he,mfderiv_extChartAt_self,
    mfderiv_eq_fderiv,L.fderiv] at H
  exact DFunLike.congr_fun H.symm v

def mark : BoundaryMarking s.Q s.Z where
  dim := rfl
  noBoundary := rim_closed s.h s.k s.e
  incl := s.enter
  embedding := ⟨⟨s.enter_smooth,fun x v w hv => (s.gp.bij x).1 <|
    (s.horizontal x v).symm.trans ((congrArg (initL P.dim) hv).trans (s.horizontal x w))⟩,
    s.enter_emb⟩
  face := ⟨univ,isOpen_univ,by rw [univ_inter,s.full]⟩

def side : s.Q → ℝ := Sum.elim (fun _ => -1) (fun _ => 1)

def edgeOri (u : GEO12.Orientation P) : GEO12.Orientation s.Q :=
  s.gp.pull rfl u s.side (continuous_const.sumElim continuous_const)
    (by rintro (x|y) <;> simp [side])

def columns (x : s.Q) (b : Frame s.Q x) (v : E (P.dim+1)) :
    Fin (P.dim+1) → E (P.dim+1) :=
  Fin.cons v (fun j => D s.Q s.Z s.enter x (b j))

/-- Expansion along the time row removes all spatial components of the outward vector. -/
theorem col_det (x : s.Q) (b : Frame s.Q x) (v : E (P.dim+1)) :
    ((lifted (s.h.tm (s.enter x)) (s.gp.frame rfl x b)).toMatrix
      (s.columns x b v)).det = speed (s.h.tm (s.enter x)) (lastL P.dim v) := by
  let t := s.h.tm (s.enter x)
  let a := s.gp.frame rfl x b
  let A := (lifted t a).toMatrix (s.columns x b v)
  have hz (j : Fin P.dim) : A 0 j.succ = 0 := by
    simp only [A,Module.Basis.toMatrix_apply,row0,columns,Fin.cons_succ,s.vertical]
    unfold speed
    split <;> simp
  have hb : A.submatrix Fin.succ Fin.succ = 1 := by
    rw [← Module.Basis.toMatrix_self a]
    ext j k
    change (lifted t a).repr (s.columns x b v k.succ) j.succ = a.repr (a k) j
    rw [rowS,columns,Fin.cons_succ,s.horizontal]
    have he : a k = D s.Q P s.p x (b k) := s.gp.frame_apply rfl x b k
    rw [he]
    rfl
  change A.det = _
  rw [row_det A hz,hb,Matrix.det_one,mul_one]
  simp [A,Module.Basis.toMatrix_apply,row0,columns,t]

theorem side_sign (x : s.Q) (r : ℝ) (hr : r < 0) :
    pol (speed (s.h.tm (s.enter x)) r) = s.side x := by
  cases x with
  | inl x =>
    change pol (speed 0 r) = -1
    simp [pol,speed,not_lt.mpr hr.le]
  | inr y =>
    change pol (speed 1 r) = 1
    simp [pol,speed,hr]

theorem induced (u : GEO12.Orientation P) :
    BoundaryOrientation s.mark (s.h.orientation u) (s.edgeOri u) := by
  intro x b v hv
  obtain ⟨_,j,hj,hneg⟩ := hv
  have hj' : j = Fin.last P.dim := Fin.ext (Nat.succ.inj hj)
  subst j
  have hn : lastL P.dim v < 0 := hneg
  let a := s.gp.frame rfl x b
  let t := s.h.tm (s.enter x)
  have hdet : IsUnit ((lifted t a).det (s.columns x b v)) := by
    rw [Module.Basis.det_apply]
    erw [s.col_det]
    unfold speed
    split <;> simp [hn.ne]
  obtain ⟨hli,hsp⟩ := (Module.Basis.is_basis_iff_det _).mpr hdet
  let F : Basis (P.dim+1) := Module.Basis.mk hli hsp.ge
  have he : ⇑F = s.columns x b v := Module.Basis.coe_mk _ _
  refine ⟨F,?_,?_,?_⟩
  · change F 0 = v
    rw [he,columns,Fin.cons_zero]
  · intro j
    change F j.succ = D s.Q s.Z s.enter x (b j)
    rw [he,columns,Fin.cons_succ]
  · change s.h.sgn u (s.enter x) F = s.side x * u.sign (s.p x) a
    erw [s.h.sgn_eq u (s.enter x) F a,he,s.col_det,s.side_sign x _ hn]
    rfl

def cyl (u : GEO12.Orientation P) := s.h.cylinder (s.h.orientation u)

def ends (u : GEO12.Orientation P) : Ends (s.cyl u) s.r where
  Q := s.Q
  dim := rfl
  face := Homeomorph.refl _
  mark := s.mark
  full := s.full
  ori := s.edgeOri u
  induced := s.induced u
  left _ := rfl
  right _ := rfl

theorem left_frame (x : X) :
    s.gp.frame rfl (.inl x) (std s.Q (.inl x)) = std P (i x) := by
  ext j
  rw [Good.frame_apply,(s.p_left x).2]
  rfl

theorem incoming (u : GEO12.Orientation P) :
    FaceChart (s.ends u).dim (s.ends u).ori u (-1) ((s.ends u).face.symm ∘ Sum.inl) i := by
  intro x
  constructor
  · have H := u.unit (i x) (std P (i x))
    change (if 0 < (-1:ℝ) * u.sign (i x) (s.gp.frame rfl (.inl x) (std s.Q (.inl x)))
      then (1:ℤ) else -1) = -1 * (if 0 < u.sign (i x) (std P (i x)) then 1 else -1)
    rw [s.left_frame]
    rcases abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp H with h|h <;> rw [h] <;> norm_num
  · exact Eventually.of_forall fun z => rim_left s.h s.k s.e x z

def Pos (f : P' → P) (e : P.dim = P'.dim) (u : GEO12.Orientation P)
    (u' : GEO12.Orientation P') :=
  ∀ y : P', ∀ b : Frame P (f y),
    (∀ j, b j = D P' P f y (std P' y (Fin.cast e j))) →
      u.sign (f y) b = u'.sign y (std P' y)

theorem outgoing (u : GEO12.Orientation P) (u' : GEO12.Orientation P')
    (hp : Pos s.f s.e u u') :
    FaceChart ((s.ends u).dim.trans s.e) (s.ends u).ori u' 1
      ((s.ends u).face.symm ∘ Sum.inr) j := by
  intro y
  constructor
  · let b := s.gp.frame rfl (.inr y) (std s.Q (.inr y))
    have he (l) : b l = D P' P s.f (j y) (std P' (j y) (Fin.cast s.e l)) := by
      unfold b
      rw [Good.frame_apply,(s.p_right y).2]
      have hh {n m : ℕ} (d : n = m) (l : Fin n) :
          castL d (Pi.basisFun ℝ _ l) = Pi.basisFun ℝ _ (Fin.cast d l) := by subst m; rfl
      exact congrArg (D P' P s.f (j y)) (hh s.e l)
    have H : u.sign (s.p (.inr y)) b = u'.sign (j y) (std P' (j y)) := by
      have aux (z : P) (b : Frame P z) (hz : z = s.f (j y))
          (h : ∀ l, b l = D P' P s.f (j y) (std P' (j y) (Fin.cast s.e l))) :
          u.sign z b = u'.sign (j y) (std P' (j y)) := by
        subst z
        exact hp _ b h
      exact aux _ b (s.eq y) he
    change (if 0 < (1:ℝ) * u.sign (s.p (.inr y)) b then (1:ℤ) else -1) =
      1 * (if 0 < u'.sign (j y) (std P' (j y)) then 1 else -1)
    rw [H,one_mul,one_mul]
  · apply Eventually.of_forall
    intro z
    have aux {n m : ℕ} (d : n = m) (v : E m) :
        (fun l => reindex d.symm v (Fin.cast d.symm l)) = v := by subst m; rfl
    change (fun l => extChartAt (M := s.Q) s.Q.model (.inr y) (.inr z)
      (Fin.cast s.e.symm l)) = _
    simp only [Q,rim_right]
    exact aux s.e _

end Setup
end Assembly

theorem source : sourceStatement := by
  intro P P' S S' e j hr hj hk
  let s : Setup (id : P → P) (id : P' → P') :=
    ⟨closedPatch S,closedPatch S',e,j.symm,j.symm,good_homeo j.symm e.symm hk hj,fun _ => rfl⟩
  have rev (y : P') : S.radial (j.symm y) = radialTransport e.symm (S'.radial y) := by
    have ht := hr (j.symm y)
    rw [j.apply_symm_apply] at ht
    have aux {n m : ℕ} (d : n = m) (v : E (n+1)) :
        v = radialTransport d.symm (radialTransport d v) := by subst m; rfl
    rw [ht]
    exact aux e _
  have hp : Setup.Pos s.f s.e S.u S'.u := by
    intro y b hb
    exact radial_sign S' S e.symm j.symm rev hk y (std P' y) b hb
  have : CompactSpace P := S.closed.1
  exact ⟨{
    C := s.cyl S.u
    compact := inferInstanceAs (CompactSpace (unitInterval × P))
    split := closedSplit S
    split_eq := fun _ => rfl
    D := s.ends S.u
    incoming := s.incoming S.u
    outgoing := s.outgoing S.u S'.u hp }⟩

theorem target : targetStatement := by
  intro M u
  let s : Setup (Subtype.val : Inside M → M) (Subtype.val : Inside M → M) :=
    ⟨openPatch M,openPatch M,rfl,Homeomorph.refl _,id,good_id M,fun _ => rfl⟩
  have hp : Setup.Pos (id : M → M) rfl u u := by
    intro y b hb
    have he : b = std M y := by
      ext l
      rw [hb,D,mfderiv_id]
      rfl
    rw [he]
    rfl
  exact ⟨{
    C := s.cyl u
    split := openSplit M
    split_eq := fun _ => rfl
    D := s.ends u
    incoming := s.incoming u
    outgoing := s.outgoing u u hp }⟩

end IndexGeometry.TOP08.OddTrackCylinder
