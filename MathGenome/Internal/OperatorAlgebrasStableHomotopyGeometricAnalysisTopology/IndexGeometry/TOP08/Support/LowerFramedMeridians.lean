import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCancelWallComparison
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SIsolateLower
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.LowerFramedMeridians
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SHemisphere
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SLayerRetract
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! The exterior disk and the free disk first give a topological product
over the doubled disk. We compare its two radial coordinates with the
given signed collar independently, preserving the equator. The corrected
embedding has the original core up to the explicit homotopy below. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace IndexGeometry.TOP08.LowerFramedMeridians
open Geometry JointTopology Set PairedLowerSpec
open JointTopology.HandleData JointTopology.SurgeryData JointTopology.LayerData
open JointTopology.DiskCopies JointTopology.DiskSpec JointTopology.Incidence
open P202Specs.SpheresDisks

variable {d k q n : ℕ} {L N : HandleData.Closed.{0} d}
  {W Y : Body.{0} (d+1)} {F : Face W L} {G : Face Y N}

section Chart
variable {a : Framing L 2 q} {r : HandleData.Sphere q} {e : C(disk 2,L.X)}
  (R : RoundFoot a r e)
include R

theorem boundary (x : disk 2) (h : ‖x.val‖ = 1) :
    e x = a.a (rim (⟨x.val,h⟩,r)) := by
  rw [R.diskEq,R.wallEq]
  change R.chart _ = R.chart ((2 + (R.split r.val).ofLp.1) • x.val,(R.split r.val).ofLp.2)
  rw [R.south]
  norm_num

theorem embedded : Topology.IsEmbedding e := by
  have eq : ⇑e = R.chart ∘ (fun x => (x,0)) ∘ Subtype.val :=
    funext R.diskEq
  rw [eq]
  exact R.product.1.isEmbedding.comp
    ((isEmbedding_prodMkLeft _).comp Topology.IsEmbedding.subtypeVal)

theorem away (x : disk 2) : e x ∈ complement a := by
  rintro ⟨z,hz,eq⟩
  change ‖z.2.val‖ < 1 at hz
  have h := WithLp.prod_norm_sq_eq_of_L2 (R.split z.2.val)
  rw [R.split.norm_map,Real.norm_eq_abs,sq_abs] at h
  change ‖z.2.val‖ ^ 2 = (R.split z.2.val).ofLp.1 ^ 2 + ‖(R.split z.2.val).ofLp.2‖ ^ 2 at h
  have lo : -1 < (R.split z.2.val).ofLp.1 := by
    nlinarith [norm_nonneg z.2.val,sq_nonneg ‖(R.split z.2.val).ofLp.2‖]
  rw [R.wallEq,R.diskEq] at eq
  have hn := congrArg (fun p : V 2 × V (q-1) => ‖p.1‖) (R.product.1.injective eq)
  change ‖(2 + (R.split z.2.val).ofLp.1) • z.1.val‖ = ‖x.val‖ at hn
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith),z.1.property,mul_one] at hn
  have hx : ‖x.val‖ ≤ 1 := (OneLayer.coord 2 x).property
  linarith
end Chart
/-- Characterize the double using the round sphere in split coordinates. -/
def roundSurface : SHemisphere.Round 2 ≃ₜ Surface 2 := by
  let E := WithLp 2 (V 2 × ℝ)
  have dim : Module.finrank ℝ E = 3 := by
    rw [(WithLp.linearEquiv 2 ℝ (V 2 × ℝ)).finrank_eq]
    simp [V]
  let a := ((stdOrthonormalBasis ℝ E).reindex (finCongr dim)).repr
  refine Homeomorph.trans ?_ (P202.SpheresDisks.diskBoundaryHomeomorph 3).symm
  apply ((WithLp.homeomorphProd 2 (V 2) ℝ).symm.trans a.toHomeomorph).subtype
  intro x
  change ‖x.1‖ ^ 2 + x.2 ^ 2 = 1 ↔ ‖a (WithLp.toLp 2 x) - 0‖ = 1
  rw [sub_zero,a.norm_map]
  have h := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 x)
  change _ = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 at h
  rw [Real.norm_eq_abs,sq_abs] at h
  constructor <;> intro hx <;> nlinarith [norm_nonneg (WithLp.toLp 2 x)]

def diskModel : disk 2 ≃ₜ HandleData.Disk 2 where
  toFun := OneLayer.coord 2
  invFun x := ⟨x.val,by simpa using x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk (fun x => by simpa using x.property)

open scoped ContDiff
structure Caps (J : PairedLowerSpec.Double) where
  i : Disk 2 → SHemisphere.Round 2
  j : Disk 2 → SHemisphere.Round 2
  f : V 2 → V 2 × ℝ
  g : V 2 → V 2 × ℝ
  c : V 2 × ℝ → V 2 × ℝ
  left : J.outside = roundSurface ∘ i ∘ diskModel
  right : J.inside = roundSurface ∘ j ∘ diskModel
  agree : ∀ x : disk 2, ‖x.val‖ = 1 → J.outside x = J.inside x
  formula : ∀ x, (i x).val = f x.val ∧ (j x).val = g x.val
  trig : ∀ x, (i x).val.2 = -Real.cos (Real.pi / 2 * ‖x.val‖) ∧
    (j x).val.2 = Real.cos (Real.pi / 2 * ‖x.val‖) ∧ (i x).val.1 = (j x).val.1 ∧
    (j x).val.1 = (Real.sin (Real.pi / 2 * ‖x.val‖) / ‖x.val‖) • x.val
  smoothLeft : SHemisphere.smoothPatch {x | ‖x‖ < 1} f
  smoothRight : SHemisphere.smoothPatch {x | ‖x‖ < 1} g
  seam : ∀ (u : HandleData.Sphere 2) (t : ℝ) (ht : |t| < 1),
    c (u.val,t) = (if t ≤ 0 then i (SHemisphere.radial u t ht)
      else j (SHemisphere.radial u t ht)).val
  smoothSeam : SHemisphere.smoothPatch {p : V 2 × ℝ | ‖p.1‖ = 1 ∧ |p.2| < 1} c

theorem paste {Z : Type} [TopologicalSpace Z] (a b : C(disk 2,Z))
    (seam : ∀ x : disk 2, ‖x.val‖ = 1 → a x = b x) :
    ∃ (J : PairedLowerSpec.Double) (t : C(Surface 2,Z)),
      Nonempty (Caps J) ∧ (∀ x, t (J.outside x) = a x) ∧ ∀ x, t (J.inside x) = b x := by
  obtain ⟨i,j,F,H,C,quot,hi,hj,meet,eq,hf,hg,sc,hc⟩ := SHemisphere.comparison 2 le_rfl
  let w := Sum.elim i j
  let g : C(HandleData.Disk 2 ⊕ HandleData.Disk 2,Z) :=
    ⟨Sum.elim (a ∘ diskModel.symm) (b ∘ diskModel.symm),
      continuous_sum_dom.mpr ⟨a.continuous.comp diskModel.symm.continuous,
        b.continuous.comp diskModel.symm.continuous⟩⟩
  have cross (x y) (h : i x = j y) : a (diskModel.symm x) = b (diskModel.symm y) := by
    obtain ⟨u,rfl,rfl⟩ := (meet x y).mp h
    exact seam _ u.property
  have fac : Function.FactorsThrough g w := by
    rintro (x|x) (y|y) h
    · rw [hi.injective (show i x = i y from h)]
    · exact cross x y h
    · exact (cross y x h.symm).symm
    · rw [hj.injective (show j x = j y from h)]
  let π : C(HandleData.Disk 2 ⊕ HandleData.Disk 2,SHemisphere.Round 2) := ⟨w,quot.continuous⟩
  have hπ : Topology.IsQuotientMap π := quot
  let t : C(Surface 2,Z) := (hπ.lift g fac).comp ⟨roundSurface.symm,roundSurface.symm.continuous⟩
  let l := roundSurface ∘ i ∘ diskModel
  let r := roundSurface ∘ j ∘ diskModel
  refine ⟨⟨l,r,roundSurface.isEmbedding.comp (hi.comp diskModel.isEmbedding),
    roundSurface.isEmbedding.comp (hj.comp diskModel.isEmbedding),?_,?_⟩,t,⟨⟨i,j,F,H,C,rfl,rfl,fun x h => congrArg roundSurface ((meet _ _).mpr ⟨⟨x.val,h⟩,rfl,rfl⟩),fun x => ⟨(eq x).1,(eq x).2.1⟩,fun x => (eq x).2.2,hf,hg,sc,hc⟩⟩,?_,?_⟩
  · intro x
    obtain ⟨y,rfl⟩ := roundSurface.surjective x
    obtain ⟨u,rfl⟩ := quot.surjective y
    cases u with
    | inl a => exact Or.inl ⟨diskModel.symm a,rfl⟩
    | inr a => exact Or.inr ⟨diskModel.symm a,rfl⟩
  · intro y
    constructor
    · rintro ⟨x,h⟩
      obtain ⟨u,_,hu⟩ := (meet _ _).mp (roundSurface.injective h)
      change ‖(diskModel y).val‖ = 1
      rw [← hu]
      exact u.property
    · intro h
      exact ⟨y,congrArg roundSurface ((meet _ _).mpr ⟨⟨y.val,h⟩,rfl,rfl⟩)⟩
  · intro x
    change hπ.lift g fac (roundSurface.symm (roundSurface (i (diskModel x)))) = _
    rw [roundSurface.symm_apply_apply]
    exact DFunLike.congr_fun (hπ.lift_comp g fac) (.inl (diskModel x))
  · intro x
    change hπ.lift g fac (roundSurface.symm (roundSurface (j (diskModel x)))) = _
    rw [roundSurface.symm_apply_apply]
    exact DFunLike.congr_fun (hπ.lift_comp g fac) (.inr (diskModel x))

/-- Track an exterior point through each marked replacement. -/
theorem survives {f ms} (batch : Batch F k q G f ms) (x : L.X)
    (h : ∀ m ∈ ms, x ∈ complement m.1) : f (F.map x) ∈ range G.map := by
  induction batch with
  | start G f hf e => rw [e]; exact ⟨x,rfl⟩
  | @add X N' H g l prev Y' M K a b s tr _ _ ih =>
    obtain ⟨y,hy⟩ := ih fun m hm => h _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨m,hm,rfl⟩))
    have keep : y ∈ complement b := by
      rintro ⟨u,hu,eq⟩
      have hg : g (F.map (a.a u)) = g (F.map x) :=
        (congrFun tr u).symm.trans ((congrArg H.map eq).trans hy)
      have he := (LayerRetract.batchMotion prev).1.1.injective hg
      exact h _ (List.mem_cons_self ..)
        ⟨u,hu,(Subtype.val_injective.comp F.embedding.2.1) he⟩
    exact ⟨s.endMap.keep ⟨y,keep⟩,(s.oldEnd _).trans (congrArg s.glue.old hy)⟩

theorem faceEmbedding (F : Face W L) : Topology.IsEmbedding F.map := by
  obtain ⟨e,he⟩ := F.embedding.2.2.2
  unfold Face.map
  rw [show F.incl = Subtype.val ∘ e from (funext he).symm]
  exact Topology.IsEmbedding.subtypeVal.comp (Topology.IsEmbedding.subtypeVal.comp e.isEmbedding)


/-! In split coordinates the inward direction has transverse component
z/2. The radius of the exterior disk is the smaller solution of the wall
equation at that transverse coordinate. -/
namespace Thick
abbrev D (q : ℕ) := Disk (q-1)
def zero (q : ℕ) : D q := ⟨0, by simp⟩
def lateral (z : D q) := (2:ℝ)⁻¹ • z.val
def depth (z : D q) := Real.sqrt (1 - ‖lateral z‖ ^ 2)
def radius (z : D q) := 2 - depth z

lemma bounds (z : D q) : 0 < depth z ∧ depth z ≤ 1 ∧
    depth z ^ 2 + ‖lateral z‖ ^ 2 = 1 := by
  have hz : ‖lateral z‖ ≤ 1/2 := by
    rw [lateral,norm_smul]
    norm_num
    linarith [z.property]
  have h : 0 < 1 - ‖lateral z‖ ^ 2 := by nlinarith [norm_nonneg (lateral z)]
  unfold depth
  have hs := Real.sq_sqrt h.le
  exact ⟨Real.sqrt_pos.mpr h,by nlinarith [sq_nonneg ‖lateral z‖],by linarith⟩

lemma pos (z : D q) : 0 < radius z := by unfold radius; linarith [(bounds z).2.1]

lemma latInj : Function.Injective (@lateral q) :=
  fun _ _ h => Subtype.ext (smul_right_injective _ (by norm_num : (2:ℝ)⁻¹ ≠ 0) h)

variable {a : Framing L 2 q} {r : HandleData.Sphere q} {e : C(disk 2,L.X)}
  (R : RoundFoot a r e)

def pole (z : D q) : HandleData.Sphere q :=
  ⟨R.split.symm (WithLp.toLp 2 (-depth z,lateral z)), by
    rw [R.split.symm.norm_map]
    have h := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (-depth z,lateral z))
    change _ = ‖-depth z‖ ^ 2 + ‖lateral z‖ ^ 2 at h
    rw [norm_neg,Real.norm_eq_abs,sq_abs] at h
    nlinarith [(bounds z).2.2,norm_nonneg (WithLp.toLp 2 (-depth z,lateral z))]⟩

lemma poleEq (z : D q) : (R.split (pole R z).val).ofLp = (-depth z,lateral z) := by
  simp [pole]

lemma poleInj : Function.Injective (pole R) := by
  intro x y h
  apply latInj
  exact congrArg Prod.snd (show (-depth x,lateral x) = (-depth y,lateral y) by
    rw [← poleEq R,← poleEq R,h])

lemma poleZero : pole R (zero q) = r := by
  apply Subtype.ext
  apply R.split.injective
  apply (WithLp.homeomorphProd 2 ℝ (V (q-1))).injective
  change (R.split (pole R (zero q)).val).ofLp = (R.split r.val).ofLp
  rw [poleEq,R.south]
  simp [depth,lateral,zero]

def outer (p : disk 2 × D q) := R.chart (radius p.2 • p.1.val,lateral p.2)

lemma poleCont : Continuous (pole R) := by
  apply Continuous.subtype_mk
  apply R.split.symm.continuous.comp
  apply (WithLp.homeomorphProd 2 ℝ (V (q-1))).symm.continuous.comp
  unfold depth lateral
  fun_prop

lemma outerCont : Continuous (outer R) := by
  apply R.product.1.continuous.comp
  unfold radius depth lateral
  fun_prop

lemma outerInj : Function.Injective (outer R) := by
  rintro ⟨x,z⟩ ⟨y,w⟩ h
  have eq := R.product.1.injective h
  have zw : z = w := latInj (congrArg Prod.snd eq)
  subst w
  exact Prod.ext (Subtype.ext (smul_right_injective _ (pos z).ne' (congrArg Prod.fst eq))) rfl

lemma outerZero (x : disk 2) : outer R (x,zero q) = e x := by
  rw [R.diskEq]
  norm_num [outer,radius,depth,lateral,zero]

lemma outerRim (x : disk 2) (h : ‖x.val‖ = 1) (z : D q) :
    outer R (x,z) = a.a (rim (⟨x.val,h⟩,pole R z)) := by
  rw [R.wallEq]
  change _ = R.chart ((2 + (R.split (pole R z).val).ofLp.1) • x.val,
    (R.split (pole R z).val).ofLp.2)
  rw [poleEq]
  rfl

lemma contact (x : disk 2) (z : D q) (w : Wall 2 q) (h : a.a w = outer R (x,z)) :
    ‖x.val‖ = 1 ∧ ‖w.2.val‖ = 1 := by
  rw [R.wallEq] at h
  have eq := R.product.1.injective h
  let s := (R.split w.2.val).ofLp.1
  have sq := WithLp.prod_norm_sq_eq_of_L2 (R.split w.2.val)
  rw [R.split.norm_map,Real.norm_eq_abs,sq_abs] at sq
  have lat : (R.split w.2.val).ofLp.2 = lateral z := congrArg Prod.snd eq
  change ‖w.2.val‖ ^ 2 = s ^ 2 + ‖(R.split w.2.val).ofLp.2‖ ^ 2 at sq
  rw [lat] at sq
  have le : ‖w.2.val‖ ≤ 1 := w.2.property
  have low : -depth z ≤ s := by
    nlinarith [(bounds z).2.2,(bounds z).1,norm_nonneg w.2.val]
  have aux : radius z ≤ 2 + s := by unfold radius; linarith
  have hn : ‖(2+s) • w.1.val‖ = ‖radius z • x.val‖ := congrArg norm (congrArg Prod.fst eq)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (lt_of_lt_of_le
    (pos z) aux),abs_of_pos (pos z),w.1.property,mul_one] at hn
  have hx : ‖x.val‖ ≤ 1 := (diskModel x).property
  have one : ‖x.val‖ = 1 := by nlinarith [pos z]
  rw [one,mul_one,radius] at hn
  have hs : s = -depth z := by linarith
  rw [hs] at sq
  exact ⟨one,by nlinarith [(bounds z).2.2,norm_nonneg w.2.val]⟩

lemma compactD (k : ℕ) : CompactSpace (Disk k) := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.closedBall,dist_zero_right] using! isCompact_closedBall (0 : V k) 1

end Thick

open Thick
variable (P : HandleLayer F G 2 q)
    (lo : Fin n ≃ {m // m ∈ P.marks})
    (r : Fin n → HandleData.Sphere q) (e : Fin n → C(disk 2,L.X))
    (R : ∀ i, RoundFoot (lo i).val.1 (r i) (e i))

structure Tube (i : Fin n) where
  J : PairedLowerSpec.Double
  caps : Caps J
  t : C(Surface 2 × D q,N.X)
  old : ∀ x z, P.outgoing.map (t (J.outside x,z)) =
    P.beforeStrip (F.map (outer (R i) (x,z)))
  face : ∀ x z, P.outgoing.map (t (J.inside x,z)) =
    (lo i).val.2 (diskModel x,SHemisphere.edge (pole (R i) z))

variable (apart : Pairwise fun i j => Disjoint (range (R i).chart) (range (R j).chart))
include apart in
lemma tubes (b : Fin n → Framing N q 2)
    (swap : ∀ i z, P.outgoing.map ((b i).a z) = (lo i).val.2 (free z))
    (i : Fin n) : Nonempty (Tube P lo r e R i) := by
  let := compactD (q-1)
  have avoid (p : disk 2 × D q) (m) (hm : m ∈ P.marks) :
      outer (R i) p ∈ complement m.1 := by
    obtain ⟨j,hj⟩ := lo.surjective ⟨m,hm⟩
    rw [← show (lo j).val = m from congrArg Subtype.val hj]
    rintro ⟨w,hw,eq⟩
    by_cases h : i = j
    · subst j
      exact (ne_of_lt hw) (contact (R i) p.1 p.2 w eq).2
    exact Set.disjoint_left.mp (apart h) ⟨_,rfl⟩ ⟨_,((R j).wallEq w).symm.trans eq⟩
  choose a ha using fun p => survives P.handles (outer (R i) p) (avoid p)
  have out := faceEmbedding P.outgoing
  have old := (LayerRetract.batchMotion P.handles).1.1
  have ca : Continuous a := out.continuous_iff.mpr
    ((old.continuous.comp ((faceEmbedding F).continuous.comp (outerCont (R i)))).congr
      fun p => (ha p).symm)
  let u : C(disk 2 × D q,N.X) := ⟨fun p => (b i).a (pole (R i) p.2,diskModel p.1),
    (b i).emb.continuous.comp (((poleCont (R i)).comp continuous_snd).prodMk
      (diskModel.continuous.comp continuous_fst))⟩
  have freeEq (x z) : P.outgoing.map (u (x,z)) =
      (lo i).val.2 (diskModel x,SHemisphere.edge (pole (R i) z)) :=
    swap i (pole (R i) z,diskModel x)
  let v : C(disk 2 × D q,N.X) := ⟨a,ca⟩
  have seam (x : disk 2) (h : ‖x.val‖ = 1) : v.curry x = u.curry x := by
    ext z
    change a (x,z) = u (x,z)
    apply out.injective
    rw [ha,freeEq,outerRim (R i) x h]
    have meet := ((LayerRetract.batchMotion P.handles).1.2.1 _ (lo i).property).2
    exact (meet _ _).mpr ⟨rim (⟨x.val,h⟩,pole (R i) z),rfl,rfl⟩
  obtain ⟨J,t,⟨caps⟩,l,h⟩ := paste v.curry u.curry seam
  refine ⟨⟨J,caps,t.uncurry,?_,?_⟩⟩
  · intro x z
    change P.outgoing.map (t _ z) = _
    rw [l]
    exact ha (x,z)
  · intro x z
    change P.outgoing.map (t _ z) = _
    rw [h]
    exact freeEq x z

include apart in
theorem simultaneous (T : ∀ i, Tube P lo r e R i) :
    Function.Injective (fun p : Fin n × (Surface 2 × D q) => (T p.1).t p.2) := by
  have marked := (LayerRetract.batchMotion P.handles).1
  have face (i j : Fin n) (x y : disk 2) (z w : D q)
      (eq : (T i).t ((T i).J.inside x,z) = (T j).t ((T j).J.inside y,w)) :
      (i,(T i).J.inside x,z) = (j,(T j).J.inside y,w) := by
    have h := congrArg P.outgoing.map eq
    rw [(T i).face,(T j).face] at h
    have ij : i = j := by
      by_contra ne
      let rel : Mark L P.cut 2 q → Mark L P.cut 2 q → Prop :=
        fun a b => Disjoint (range a.2) (range b.2)
      let : Std.Symm rel := ⟨fun _ _ h => Disjoint.symm h⟩
      have pairs : P.marks.Pairwise rel := marked.2.2
      have dis := pairs.forall (lo i).property (lo j).property
        (fun he => ne (lo.injective (Subtype.ext he)))
      exact Set.disjoint_left.mp dis ⟨_,h⟩ ⟨_,rfl⟩
    subst j
    have he := (marked.2.1 _ (lo i).property).1.injective h
    have xy := diskModel.injective (congrArg Prod.fst he)
    have zw := poleInj (R i) (Subtype.ext (congrArg (fun p : Handle 2 q => p.2.val) he))
    rw [xy,zw]
  have cross (i j : Fin n) (x y : disk 2) (z w : D q)
      (eq : (T i).t ((T i).J.outside x,z) = (T j).t ((T j).J.inside y,w)) :
      (i,(T i).J.outside x,z) = (j,(T j).J.inside y,w) := by
    have h := congrArg P.outgoing.map eq
    rw [(T i).old,(T j).face] at h
    obtain ⟨u,hu,_⟩ := ((marked.2.1 _ (lo j).property).2 _ _).mp h
    have he := (faceEmbedding F).injective hu
    have ij : i = j := by
      by_contra ne
      exact Set.disjoint_left.mp (apart ne) ⟨_,rfl⟩ ⟨_,((R j).wallEq u).symm.trans he⟩
    subst j
    rw [(T i).caps.agree x (contact (R i) x z u he).1] at eq ⊢
    exact face i i x y z w eq
  rintro ⟨i,s,z⟩ ⟨j,t,w⟩ h
  change (T i).t (s,z) = (T j).t (t,w) at h
  rcases (T i).J.cover s with ⟨x,rfl⟩ | ⟨x,rfl⟩ <;>
    rcases (T j).J.cover t with ⟨y,rfl⟩ | ⟨y,rfl⟩
  · have he := congrArg P.outgoing.map h
    rw [(T i).old,(T j).old] at he
    have eq := (faceEmbedding F).injective (marked.1.injective he)
    have ij : i = j := by
      by_contra ne
      exact Set.disjoint_left.mp (apart ne) ⟨_,eq⟩ ⟨_,rfl⟩
    subst j
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (outerInj (R i) eq)
    rfl
  · exact cross i j x y z w h
  · exact (cross j i y x w z h.symm).symm
  · exact face i j x y z w h

lemma surfaceCompact : CompactSpace (Surface 2) := by
  apply (P202.SpheresDisks.diskBoundaryHomeomorph 3).symm.compactSpace

def asSurface : HandleData.Sphere 3 ≃ₜ Surface 2 :=
  Homeomorph.trans (show HandleData.Sphere 3 ≃ₜ Surgery.S 2 from
    { toFun := fun x => ⟨x.val,mem_sphere_zero_iff_norm.mpr x.property⟩
      invFun := fun x => ⟨x.val,mem_sphere_zero_iff_norm.mp x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop })
    (P202.SpheresDisks.diskBoundaryHomeomorph 3).symm

lemma pasteFixed {Z : Type} [TopologicalSpace Z] (J : PairedLowerSpec.Double) (c : Caps J)
    (a b : C(disk 2,Z)) (h : ∀ x : disk 2, ‖x.val‖ = 1 → a x = b x) :
    ∃ t : C(Surface 2,Z), (∀ x, t (J.outside x) = a x) ∧
      ∀ x, t (J.inside x) = b x := by
  let w := Sum.elim J.outside J.inside
  let := compactD 2
  let := diskModel.symm.compactSpace
  have hw : Topology.IsQuotientMap w := by
    apply IsClosedMap.isQuotientMap
    · have : T2Space (Surface 2) := asSurface.symm.isEmbedding.t2Space
      exact (show Continuous w from continuous_sum_dom.mpr ⟨J.left.continuous,J.right.continuous⟩).isClosedMap
    · exact continuous_sum_dom.mpr ⟨J.left.continuous,J.right.continuous⟩
    · intro x
      rcases J.cover x with ⟨u,rfl⟩|⟨u,rfl⟩
      · exact ⟨.inl u,rfl⟩
      · exact ⟨.inr u,rfl⟩
  let g : C(disk 2 ⊕ disk 2,Z) := ⟨Sum.elim a b,
    continuous_sum_dom.mpr ⟨a.continuous,b.continuous⟩⟩
  have cross (x y) (eq : J.outside x = J.inside y) : a x = b y := by
    have hy : ‖y.val‖ = 1 := (J.meet y).mp ⟨x,eq⟩
    rw [J.left.injective (eq.trans (c.agree y hy).symm)]
    exact h y hy
  have fac : Function.FactorsThrough g w := by
    rintro (x|x) (y|y) eq
    · rw [J.left.injective (show J.outside x = J.outside y from eq)]
    · exact cross x y eq
    · exact (cross y x eq.symm).symm
    · rw [J.right.injective (show J.inside x = J.inside y from eq)]
  let π : C(disk 2 ⊕ disk 2,Surface 2) := ⟨w,hw.continuous⟩
  have hp : Topology.IsQuotientMap π := hw
  exact ⟨hp.lift g fac,fun x => DFunLike.congr_fun (hp.lift_comp g fac) (.inl x),
    fun x => DFunLike.congr_fun (hp.lift_comp g fac) (.inr x)⟩

def blend {k : ℕ} (x y : Disk k) (s : unitInterval) : Disk k :=
  ⟨(1-s.val) • x.val + s.val • y.val, by
    apply le_trans (norm_add_le ..)
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr s.property.2),abs_of_nonneg s.property.1]
    nlinarith [mul_le_mul_of_nonneg_left x.property (sub_nonneg.mpr s.property.2),
      mul_le_mul_of_nonneg_left y.property s.property.1]⟩

@[simp] lemma blendZero {k : ℕ} (x y : Disk k) : blend x y 0 = x := by
  apply Subtype.ext
  simp [blend]

@[simp] lemma blendOne {k : ℕ} (x y : Disk k) : blend x y 1 = y := by
  apply Subtype.ext
  simp [blend]

@[simp] lemma blendSelf {k : ℕ} (x : Disk k) (s : unitInterval) : blend x x s = x := by
  apply Subtype.ext
  simp [blend,← add_smul]

abbrev CapDisk (q : ℕ) := disk 2 × D q
abbrev CylinderDisk (q : ℕ) := Surface 2 × D q
def liftSide (j : disk 2 → Surface 2) (p : CapDisk q) : CylinderDisk q := (j p.1,p.2)

def interpolate (j : disk 2 → Surface 2) (hj : Continuous j)
    (f : C(CapDisk q,CapDisk q)) : C(disk 2 × unitInterval,CylinderDisk q) :=
  ⟨fun p =>
    let y := f (p.1,zero q)
    (j (diskModel.symm (blend (diskModel p.1) (diskModel y.1) p.2)),
     blend (zero q) y.2 p.2), by
       dsimp [blend]
       fun_prop⟩

structure Correction (J : PairedLowerSpec.Double) (q : ℕ) where
  left : C(CapDisk q,CapDisk q)
  right : C(CapDisk q,CapDisk q)
  fixedL : ∀ x : disk 2, ‖x.val‖ = 1 → left (x,zero q) = (x,zero q)
  fixedR : ∀ x : disk 2, ‖x.val‖ = 1 → right (x,zero q) = (x,zero q)
  map : C(CylinderDisk q,CylinderDisk q)
  inj : Function.Injective map
  old : ∀ p, map (liftSide J.outside p) = liftSide J.outside (left p)
  face : ∀ p, map (liftSide J.inside p) = liftSide J.inside (right p)

lemma motion {J : PairedLowerSpec.Double} (c : Caps J) (f : Correction J q) :
    ∃ h : C(Surface 2 × unitInterval,CylinderDisk q),
      (∀ x, h (x,0) = (x,zero q)) ∧ ∀ x, h (x,1) = f.map (x,zero q) := by
  let a := interpolate J.outside J.left.continuous f.left
  let b := interpolate J.inside J.right.continuous f.right
  have agree (x : disk 2) (hx : ‖x.val‖ = 1) : a.curry x = b.curry x := by
    apply ContinuousMap.ext
    intro s
    change a (x,s) = b (x,s)
    simp [a,b,interpolate,f.fixedL x hx,f.fixedR x hx,c.agree x hx]
  obtain ⟨t,l,h⟩ := pasteFixed J c a.curry b.curry agree
  refine ⟨t.uncurry,?_,?_⟩
  · intro x
    change t x 0 = _
    rcases J.cover x with ⟨y,rfl⟩ | ⟨y,rfl⟩
    · rw [l]
      change a (y,0) = _
      simp [a,interpolate]
    · rw [h]
      change b (y,0) = _
      simp [b,interpolate]
  · intro x
    change t x 1 = _
    rcases J.cover x with ⟨y,rfl⟩ | ⟨y,rfl⟩
    · rw [l]
      change a (y,1) = f.map (liftSide J.outside (y,zero q))
      rw [f.old]
      simp [a,interpolate,liftSide]
    · rw [h]
      change b (y,1) = f.map (liftSide J.inside (y,zero q))
      rw [f.face]
      simp [b,interpolate,liftSide]


def corrected {i : Fin n} (T : Tube P lo r e R i) (f : Correction T.J q) :
    Wall 3 (q-1) → N.X := fun p => T.t (f.map (asSurface p.1,p.2))

def Straightening : Prop :=
  ∀ {d n : ℕ}, 5 ≤ d → 0 < n →
  ∀ {L N : HandleData.Closed.{0} d} {I : Cobordism L L} {C : Cobordism L N}
    (P : HandleLayer I.outgoing C.outgoing 2 (d+1-2))
    (lo : Fin n ≃ {m // m ∈ P.marks}) (b : Fin n → Framing N (d+1-2) 2),
    (∀ i z, P.outgoing.map ((b i).a z) = (lo i).val.2 (free z)) →
  ∀ (r : Fin n → HandleData.Sphere (d+1-2)) (e : Fin n → C(disk 2,L.X))
    (R : ∀ i, RoundFoot (lo i).val.1 (r i) (e i)),
    (Pairwise fun i j => Disjoint (range (R i).chart) (range (R j).chart)) →
    ∀ (i : Fin n) (T : Tube P lo r e R i), Function.Injective T.t → ∃ f : Correction T.J (d+1-2),
      ∀ z, matchesAt (wallPlots 3 (d+1-2-1)) (charts N.smooth) (corrected P lo r e R T f) z

theorem assemble (smooth : Straightening) : statement := by
  intro d n hd hn L N I C P lo b swap r e R apart
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_comm] at hm
  subst d
  let T := fun i => Classical.choice (tubes P lo r e R apart b swap i)
  have hin := simultaneous P lo r e R apart T
  have ti (i) : Function.Injective (T i).t := fun x y h =>
    (Prod.mk.inj (hin (a₁ := (i,x)) (a₂ := (i,y)) h)).2
  choose f hf using fun i => smooth hd hn P lo b swap r e R apart i (T i) (ti i)
  let A (i : Fin n) := corrected P lo r e R (T i) (f i)
  have inj (i : Fin n) : Function.Injective (A i) := by
    rintro ⟨x,y⟩ ⟨u,v⟩ h
    have he := hin (a₁ := (i,(f i).map (asSurface x,y)))
      (a₂ := (i,(f i).map (asSurface u,v))) h
    have hp := (f i).inj (congrArg Prod.snd he)
    exact Prod.ext (asSurface.injective (congrArg Prod.fst hp)) ((Prod.mk.inj hp).2)
  have emb (i : Fin n) : Topology.IsEmbedding (A i) := by
    have : T2Space N.X := N.smooth.topologicalManifold.hausdorff
    let := compactD (m+5+1-2-1)
    let := surfaceCompact
    let := asSurface.symm.compactSpace
    have ca : Continuous (A i) := by unfold A corrected; fun_prop
    exact (ca.isClosedEmbedding (inj i)).isEmbedding
  let a (i : Fin n) : Framing N 3 (m+5-3+1) :=
    ⟨by omega,A i,emb i,hf i⟩
  let t (i : Fin n) : C(Surface 2,N.X) := ⟨fun x => (T i).t (x,zero (m+5+1-2)),by fun_prop⟩
  refine ⟨fun i => (T i).J,t,?_,?_,a,?_,?_⟩
  · intro i x
    exact (T i).old x (zero _) |>.trans (by rw [outerZero])
  · intro i x
    exact (T i).face x (zero _) |>.trans (by rw [poleZero]; rfl)
  · intro i j ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,h⟩
    exact ne (congrArg Prod.fst (hin
      (a₁ := (i,(f i).map (asSurface x.1,x.2)))
      (a₂ := (j,(f j).map (asSurface y.1,y.2))) h.symm))
  · intro i
    obtain ⟨h,h0,h1⟩ := motion (T i).caps (f i)
    let s := (P202.SpheresDisks.diskBoundaryHomeomorph 3).symm
    refine ⟨⟨fun p => (T i).t (h (s p.2,p.1)),by fun_prop⟩,?_,?_⟩
    · intro x
      simp only [ContinuousMap.coe_mk,s,Homeomorph.symm_apply_apply,h0]
      rfl
    · intro u
      simp only [ContinuousMap.coe_mk,h1]
      rfl

open JointTopology.ReorderData.Lower
open JointTopology.ReorderData (patch)

lemma distinctBlocks (i j : JointTopology.ReorderData.Index P) (ne : i ≠ j) :
    Disjoint (range (P.marks.get i).2) (range (P.marks.get j).2) := by
  have h := List.pairwise_iff_get.mp (LayerRetract.batchMotion P.handles).1.2.2
  rcases lt_or_gt_of_ne ne with hl|hl
  · exact h i j hl
  · exact (h j i hl).symm

include apart in
lemma inPatch (i : Fin n) (T : Tube P lo r e R i) (k : JointTopology.ReorderData.Index P)
    (hk : P.marks.get k = (lo i).val) (p : CylinderDisk q) :
    T.t p ∈ patch P k := by
  obtain ⟨s,z⟩ := p
  rintro j hj ⟨u,_,hu⟩
  have dis := distinctBlocks P j k hj
  rw [hk] at dis
  rcases T.J.cover s with ⟨x,rfl⟩|⟨x,rfl⟩
  · rw [T.old] at hu
    obtain ⟨w,hw,_⟩ := (((LayerRetract.batchMotion P.handles).1.2.1 _
      (List.get_mem _ j)).2 _ _).mp hu.symm
    have eq := (faceEmbedding F).injective hw
    obtain ⟨l,hl⟩ := lo.surjective ⟨_,List.get_mem P.marks j⟩
    have el : (lo l).val = P.marks.get j := congrArg Subtype.val hl
    have ne : i ≠ l := by
      intro h
      subst l
      rw [el] at dis
      exact Set.disjoint_left.mp dis (mem_range_self u) (mem_range_self u)
    rw [← el] at eq
    exact Set.disjoint_left.mp (apart ne) ⟨_,rfl⟩ ⟨_,((R l).wallEq w).symm.trans eq⟩
  · rw [T.face] at hu
    exact Set.disjoint_left.mp dis ⟨_,hu⟩ ⟨_,rfl⟩

def kept {a : Framing L 2 q} {r : HandleData.Sphere q} {e : C(disk 2,L.X)}
    (R : RoundFoot a r e) (x : disk 2) (z : D q) : complement a :=
  ⟨outer R (x,z),by
    rintro ⟨w,hw,eq⟩
    exact (ne_of_lt hw) (contact R x z w eq).2⟩

/-- The local straightening problem, independent of the batch and both bodies. -/
def Single : Prop :=
  ∀ {d q : ℕ}, 5 ≤ d → q = d+1-2 →
  ∀ {L B : HandleData.Closed.{0} d} {a : Framing L 2 q}
    {r : HandleData.Sphere q} {e : C(disk 2,L.X)}
    (R : RoundFoot a r e) (S : Replacement a B)
    {J : PairedLowerSpec.Double}, Caps J →
    ∀ t : C(CylinderDisk q,B.X), Topology.IsEmbedding t →
      (∀ x z, t (J.outside x,z) = S.keep (kept R x z)) →
      (∀ x z, t (J.inside x,z) = S.insert (pole R z,diskModel x)) →
    ∃ f : Correction J q, ∀ z,
      matchesAt (wallPlots 3 (q-1)) (charts B.smooth)
        (fun p => t (f.map (asSurface p.1,p.2))) z

lemma isolate (one : Single) : Straightening := by
  intro d n hd hn L N I C P lo b swap r e R apart i T ti
  obtain ⟨k,hk⟩ := List.mem_iff_get.mp (lo i).property
  have repl := smoothReplacement P k
  rw [hk] at repl
  obtain ⟨B,S,E,l,he,hl,ho,hb,hx,_⟩ := repl
  let u : CylinderDisk (d+1-2) → patch P k := fun p =>
    ⟨T.t p,inPatch P lo r e R apart i T k hk p⟩
  let t : C(CylinderDisk (d+1-2),B.X) := ⟨l ∘ u,hl.1.continuous.comp
    (T.t.continuous.subtype_mk _)⟩
  have old (x z) : t (T.J.outside x,z) = S.keep (kept (R i) x z) := by
    apply he.injective
    exact (hx _).trans ((T.old x z).trans (ho (kept (R i) x z)).symm)
  have face (x z) : t (T.J.inside x,z) = S.insert (pole (R i) z,diskModel x) := by
    apply he.injective
    exact (hx _).trans ((T.face x z).trans (hb (pole (R i) z,diskModel x)).symm)
  have emb : Topology.IsEmbedding t := by
    let := surfaceCompact
    let := compactD (d+1-2-1)
    have : T2Space B.X := B.smooth.topologicalManifold.hausdorff
    exact (t.continuous.isClosedEmbedding fun x y h => ti (congrArg Subtype.val
      (hl.1.injective (show l (u x) = l (u y) from h)))).isEmbedding
  obtain ⟨f,hf⟩ := one hd rfl (R i) S T.caps t emb old face
  refine ⟨f,?_⟩
  intro z m s g x h
  let v := fun y => u (f.map (asSurface (g y).1,(g y).2))
  exact (hf z m s g x h).trans (hl.2 _ m s v x rfl).symm


theorem reduction (one : Single) : statement := assemble (isolate one)

structure Side (q : ℕ) (shrink : D q → D q) where
  map : C(CapDisk q,CapDisk q)
  inj : Function.Injective map
  edge : ∀ x : disk 2, ‖x.val‖ = 1 → ∀ z, map (x,z) = (x,shrink z)
  reflect : ∀ p, ‖(map p).1.val‖ = 1 → ‖p.1.val‖ = 1

lemma glueSides {J : PairedLowerSpec.Double} (c : Caps J)
    {s : D q → D q} (hs : s (zero q) = zero q) (hi : Function.Injective s)
    (a b : Side q s) :
    ∃ f : Correction J q, f.left = a.map ∧ f.right = b.map := by
  let := compactD (q-1)
  let l : C(CapDisk q,CylinderDisk q) := ⟨liftSide J.outside ∘ a.map,
    ((J.left.continuous.comp continuous_fst).prodMk continuous_snd).comp a.map.continuous⟩
  let r : C(CapDisk q,CylinderDisk q) := ⟨liftSide J.inside ∘ b.map,
    ((J.right.continuous.comp continuous_fst).prodMk continuous_snd).comp b.map.continuous⟩
  have agree (x : disk 2) (hx : ‖x.val‖ = 1) : l.curry x = r.curry x := by
    apply ContinuousMap.ext
    intro z
    change liftSide J.outside (a.map (x,z)) = liftSide J.inside (b.map (x,z))
    rw [a.edge x hx,b.edge x hx]
    exact Prod.ext (c.agree x hx) rfl
  obtain ⟨t,lt,rt⟩ := pasteFixed J c l.curry r.curry agree
  have left (x z) : t.uncurry (J.outside x,z) = liftSide J.outside (a.map (x,z)) :=
    DFunLike.congr_fun (lt x) z
  have right (x z) : t.uncurry (J.inside x,z) = liftSide J.inside (b.map (x,z)) :=
    DFunLike.congr_fun (rt x) z
  have cross (x y z w)
      (h : t.uncurry (J.outside x,z) = t.uncurry (J.inside y,w)) :
      (J.outside x,z) = (J.inside y,w) := by
    rw [left,right] at h
    have he : J.outside (a.map (x,z)).1 = J.inside (b.map (y,w)).1 := congrArg Prod.fst h
    have hy : ‖(b.map (y,w)).1.val‖ = 1 := (J.meet _).mp ⟨_,he⟩
    have eq := J.left.injective (he.trans (c.agree _ hy).symm)
    have hx := a.reflect (x,z) (by rw [eq]; exact hy)
    have hw := b.reflect (y,w) hy
    rw [a.edge x hx,b.edge y hw] at h
    have hp := congrArg Prod.fst h
    have hq := congrArg Prod.snd h
    exact Prod.ext hp (hi hq)
  have inj : Function.Injective t.uncurry := by
    rintro ⟨u,z⟩ ⟨v,w⟩ h
    rcases J.cover u with ⟨x,rfl⟩|⟨x,rfl⟩ <;> rcases J.cover v with ⟨y,rfl⟩|⟨y,rfl⟩
    · rw [left,left] at h
      have eq := a.inj (Prod.ext (J.left.injective (congrArg Prod.fst h))
        (congrArg (fun p : CylinderDisk q => p.2) h) :
          a.map (x,z) = a.map (y,w))
      exact congrArg (liftSide J.outside) eq
    · exact cross _ _ _ _ h
    · exact (cross _ _ _ _ h.symm).symm
    · rw [right,right] at h
      have eq := b.inj (Prod.ext (J.right.injective (congrArg Prod.fst h))
        (congrArg (fun p : CylinderDisk q => p.2) h) :
          b.map (x,z) = b.map (y,w))
      exact congrArg (liftSide J.inside) eq
  exact ⟨⟨a.map,b.map,fun x h => by rw [a.edge x h,hs],fun x h => by rw [b.edge x h,hs],
    t.uncurry,inj,fun p => left p.1 p.2,fun p => right p.1 p.2⟩,rfl,rfl⟩


namespace Change
abbrev E (q : ℕ) := V 2 × V (q-1)
def region (q : ℕ) : Set (E q) := {p | 0 < ‖p.1‖ ∧ ‖p.2‖ < 1}
def equator (q : ℕ) : Set (E q) := {p | ‖p.1‖ = 1 ∧ ‖p.2‖ ≤ 1/2}

structure Move (q : ℕ) where
  g : E q ≃ₜ E q
  smooth : ContDiff ℝ ∞ g
  inverse : ContDiff ℝ ∞ g.symm
  fixed : ∀ p, ‖p.1‖ = 1 → g p = p
  off : ∀ p ∉ region q, g p = p

variable (m : Move q)

lemma reflect (p : E q) (h : ‖(m.g p).1‖ = 1) : ‖p.1‖ = 1 := by
  have eq := m.g.injective (m.fixed _ h)
  rwa [eq] at h

lemma inside (p : E q) (hp : ‖p.1‖ ≤ 1) : ‖(m.g p).1‖ ≤ 1 := by
  rcases hp.eq_or_lt with eq|lt
  · rw [m.fixed p eq,eq]
  by_contra! bad
  let u : ℝ → ℝ := fun t => ‖(m.g (t • p.1,p.2)).1‖
  have hu : Continuous u := by unfold u; fun_prop
  have h0 : u 0 = 0 := by
    simp only [u,zero_smul]
    rw [m.off _ (by simp [region])]
    simp
  have h1 : 1 ≤ u 1 := by simpa [u] using bad.le
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (zero_le_one' ℝ) hu.continuousOn
    (show (1:ℝ) ∈ Icc (u 0) (u 1) from ⟨h0.le.trans zero_le_one,h1⟩)
  have h := reflect m (t • p.1,p.2) he
  change ‖t • p.1‖ = 1 at h
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1] at h
  nlinarith [ht.2,norm_nonneg p.1]

lemma lateralBound (z : D q) : ‖lateral z‖ ≤ 1/2 := by
  rw [lateral,norm_smul]
  norm_num
  linarith [z.property]

def shrink (z : D q) : D q := ⟨lateral z, (lateralBound z).trans (by norm_num)⟩
lemma shrinkZero : shrink (zero q) = zero q := by
  apply Subtype.ext
  simp [shrink,lateral,zero]

lemma shrinkInj : Function.Injective (@shrink q) := by
  intro x y h
  exact latInj (congrArg Subtype.val h)

def point (p : CapDisk q) : E q := (p.1.val,lateral p.2)

lemma normal (p : CapDisk q) : ‖(m.g (point p)).2‖ ≤ 1 := by
  by_contra! bad
  have h := m.off (m.g (point p)) (fun hp => (not_lt.mpr bad.le) hp.2)
  rw [m.g.injective h] at bad
  exact (not_lt.mpr ((lateralBound p.2).trans (by norm_num : (1:ℝ)/2 ≤ 1))) bad

def act (p : CapDisk q) : CapDisk q :=
  (diskModel.symm ⟨(m.g (point p)).1,inside m _ (diskModel p.1).property⟩,
   ⟨(m.g (point p)).2,normal m p⟩)

def raw (p : CapDisk q) : E q := (p.1.val,p.2.val)

lemma rawInj : Function.Injective (@raw q) := by
  intro x y h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

def side : Side q shrink where
  map := ⟨act m, by unfold act point lateral; fun_prop⟩
  inj := by
    intro x y h
    have e : point x = point y := m.g.injective (congrArg raw h)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (latInj (congrArg Prod.snd e))
  edge := by
    intro x h z
    apply rawInj
    exact m.fixed (point (x,z)) h
  reflect := fun p h => reflect m (point p) h


open JointTopology.Cancellation.StepCompare.LocalExtension Filter Topology

lemma compactEquator : IsCompact (equator q) := by
  simpa [equator,Metric.sphere,Metric.closedBall,Set.prod,dist_zero_right] using!
    (isCompact_sphere (0 : V 2) 1).prod (isCompact_closedBall (0 : V (q-1)) (1/2))

lemma extendMove (V : E q → E q) (hv : ContDiff ℝ ∞ V)
    (hz : ∀ x, ‖x.1‖ = 1 → V x = 0)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ equator q,
      Function.Injective (fderiv ℝ (fun y => y + t • V y) x)) :
    ∃ m : Move q, ∀ x ∈ equator q, ⇑m.g =ᶠ[𝓝 x] fun y => y + V y := by
  have ho : IsOpen (region q) :=
    (isOpen_lt continuous_const continuous_fst.norm).inter
      (isOpen_lt continuous_snd.norm continuous_const)
  have sub : equator q ⊆ region q := by
    rintro p ⟨h,k⟩
    exact ⟨by rw [h]; norm_num,by linarith⟩
  obtain ⟨g,C,hg,hi,_,hc,off,fix,eq⟩ := extend compactEquator ho sub hv
    (fun x hx => hz _ hx.1) hd
  refine ⟨⟨g,hg,hi,fun p h => fix p (hz p h),fun p h => off p (mt (@hc p) h)⟩,?_⟩
  simpa using eq


/-! Exchange the radial variable with an extra real coordinate to use
the half-space derivative lemmas. The derivative of the embedding j
intertwines both linear interpolations. -/
namespace Flat
open JointTopology.Cancellation.StepCompare.WallChange

abbrev Space (q : ℕ) := E q × ℝ
def swap (p : Space q) : Space q :=
  ((((1+p.2) / ‖p.1.1‖) • p.1.1,p.1.2),‖p.1.1‖ - 1)

def good (p : Space q) : Prop := p.1.1 ≠ 0 ∧ 0 < 1 + p.2

lemma swapNorm {p : Space q} (h : good p) : ‖(swap p).1.1‖ = 1 + p.2 := by
  simp only [swap,norm_smul,Real.norm_eq_abs,
    abs_of_pos (div_pos h.2 (norm_pos_iff.mpr h.1)),div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h.1)]

lemma invol {p : Space q} (h : good p) : swap (swap p) = p := by
  unfold swap
  have hn := swapNorm h
  unfold swap at hn
  dsimp only at hn ⊢
  rw [hn,smul_smul]
  have eq : (1 + (‖p.1.1‖ - 1)) / (1 + p.2) * ((1 + p.2) / ‖p.1.1‖) = 1 := by
    have a := h.2.ne'
    have b := norm_ne_zero_iff.mpr h.1
    field_simp
    ring
  rw [eq,one_smul,add_sub_cancel_left]

lemma swapD {p : Space q} (h : good p) : DifferentiableAt ℝ swap p := by
  have hp := h.1
  have hn := norm_ne_zero_iff.mpr hp
  unfold swap
  have d : DifferentiableAt ℝ (fun y : Space q => ‖y.1.1‖) p := (show DifferentiableAt ℝ (fun y : Space q => y.1.1) p by fun_prop).norm ℝ hp
  fun_prop (disch := assumption)

variable {x : E q}
lemma nice (hx : ‖x.1‖ = 1) : ∀ᶠ y in 𝓝 ((x,0) : Space q), good y := by
  have a : IsOpen {p : Space q | good p} :=
    (isOpen_ne_fun continuous_fst.fst continuous_const).inter
      (isOpen_lt continuous_const (continuous_const.add continuous_snd))
  exact a.mem_nhds (show good (x,0) from ⟨norm_ne_zero_iff.mp (by rw [hx];norm_num),by norm_num⟩)

lemma center (hx : ‖x.1‖ = 1) : swap (x,0) = (x,0) := by simp [swap,hx]

def up (f : E q → E q) (y : Space q) : Space q := (f y.1,y.2)
def conj (f : E q → E q) := @swap q ∘ up f ∘ swap

variable {f g : E q → E q}
lemma conjCenter (hx : ‖x.1‖ = 1) (h : f x = x) : conj f (x,0) = (x,0) := by
  simp only [conj,Function.comp_apply,center hx,up,h]

lemma conjD (hx : ‖x.1‖ = 1) (h : f x = x) (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (conj f) (x,0) := by
  have ds := swapD (nice hx).self_of_nhds
  have du : DifferentiableAt ℝ (up f) (x,0) :=
    (hf.comp _ differentiableAt_fst).prodMk differentiableAt_snd
  apply DifferentiableAt.comp _ _ (DifferentiableAt.comp _ _ ds)
  · simp only [Function.comp_apply,center hx,up,h]; exact ds
  · rw [center hx]; exact du

lemma lifted (hx : ‖x.1‖ = 1) (h : f x = x) (hf : DifferentiableAt ℝ f x)
    (fix : ∀ᶠ y in 𝓝 x, ‖y.1‖ = 1 → f y = y)
    (side : ∀ᶠ y in 𝓝 x, ‖y.1‖ ≤ 1 → ‖(f y).1‖ ≤ 1)
    (hg : DifferentiableAt ℝ g x)
    (inv : ∀ᶠ y in 𝓝 x, ‖y.1‖ ≤ 1 → g (f y) = y)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Function.Injective (fderiv ℝ (fun y => y + t • (conj f y - y)) (x,0)) := by
  have ds := swapD (nice hx).self_of_nhds
  have tend : Tendsto swap (𝓝 (x,0)) (𝓝 (x,0)) := by
    simpa only [center hx] using ds.continuousAt.tendsto
  have tf : Tendsto (fun y => (swap y).1) (𝓝 (x,0)) (𝓝 x) := (continuous_fst.tendsto _).comp tend
  have tu : Tendsto (up f ∘ swap) (𝓝 (x,0)) (𝓝 (x,0)) := by
    have a := hf.continuousAt.tendsto.comp tf
    rw [h] at a
    exact a.prodMk_nhds ((continuous_snd.tendsto _).comp tend)
  have dh := conjD hx h hf
  have eq := conjCenter hx h
  have hi : Function.Injective (fderiv ℝ (conj f) (x,0)) := by
    have hgx : g x = x := by simpa [h] using inv.self_of_nhds hx.le
    apply derivative_left (g := conj g) dh (by rw [eq]; exact conjD hx hgx hg)
      rfl (Iic 0) (Or.inr rfl)
    filter_upwards [nice hx,tu.eventually (nice hx),tf.eventually inv] with y hy hu hi hy'
    have hm := hi (by rw [swapNorm hy]; exact add_le_of_nonpos_right hy')
    simp only [conj,Function.comp_apply,invol (show good (up f (swap y)) from hu)]
    rw [show up g (up f (swap y)) = swap y from Prod.ext hm rfl,invol hy]
  have hn := negative_sign dh rfl (by rw [eq]) (by
    filter_upwards [nice hx,tf.eventually side] with y hy hs ht'
    exact sub_nonpos.mpr (hs (by rw [swapNorm hy]; exact add_le_of_nonpos_right ht')))
  have hp : ∀ᶠ y in 𝓝 (x,(0:ℝ)), y.2 = 0 → conj f y = y := by
    filter_upwards [nice hx,tf.eventually fix] with y hy hh hy'
    have he := hh (by rw [swapNorm hy,hy',add_zero])
    exact (congrArg swap (show up f (swap y) = swap y from Prod.ext he rfl)).trans (invol hy)
  simpa only [one_smul] using
    JointTopology.Cancellation.StepCompare.WallChange.interpolate dh.hasFDerivAt rfl hp hi hn
      (χ := fun _ => 1) (differentiableAt_const 1) ⟨zero_le_one,le_rfl⟩ ht

def j (y : E q) : Space q := swap (y,0)

lemma descend (hx : ‖x.1‖ = 1) (h : f x = x) (hf : DifferentiableAt ℝ f x)
    {t : ℝ} (hi : Function.Injective
      (fderiv ℝ (fun y => y + t • (conj f y - y)) (x,0))) :
    Function.Injective (fderiv ℝ (fun y => y + t • (f y - y)) x) := by
  have ds := swapD (nice hx).self_of_nhds
  have dj : DifferentiableAt ℝ j x := ds.comp x (differentiableAt_id.prodMk
    (differentiableAt_const (0:ℝ)))
  have eq : j x = (x,0) := center hx
  have ev : ∀ᶠ y in 𝓝 x, swap (j y) = (y,0) :=
    ((continuous_id.prodMk (continuous_const (y := (0:ℝ)))).continuousAt.eventually
      (nice hx)).mono fun _ hy => invol hy
  have inj : Function.Injective (fderiv ℝ j x) := by
    have dl : DifferentiableAt ℝ (Prod.fst ∘ swap) (j x) := by rw [eq]; exact ds.fst
    have hl : (Prod.fst ∘ swap) ∘ j =ᶠ[𝓝 x] id := ev.mono fun _ hy => congrArg Prod.fst hy
    have dl' := (dl.hasFDerivAt.comp x dj.hasFDerivAt).congr_of_eventuallyEq hl.symm
    have hh := dl'.unique (hasFDerivAt_id x)
    intro a b hab
    have hh' := congrArg (fderiv ℝ (Prod.fst ∘ swap) (j x)) hab
    exact (show a = b by
      have h1 := DFunLike.congr_fun hh a
      have h2 := DFunLike.congr_fun hh b
      exact h1.symm.trans (hh'.trans h2))
  have dh := conjD hx h hf
  have chain : conj f ∘ j =ᶠ[𝓝 x] j ∘ f := by
    filter_upwards [ev] with y hy
    simp only [Function.comp_apply,conj,hy]
    rfl
  have lhs := (show DifferentiableAt ℝ (conj f) (j x) by rw [eq]; exact dh).hasFDerivAt.comp x dj.hasFDerivAt
  have rhs := (show DifferentiableAt ℝ j (f x) by rw [h]; exact dj).hasFDerivAt.comp x hf.hasFDerivAt
  have he := (lhs.congr_of_eventuallyEq chain.symm).unique rhs
  rw [eq,h] at he
  have da := (hasFDerivAt_id x).add ((hf.hasFDerivAt.sub (hasFDerivAt_id x)).const_smul t)
  have db := (hasFDerivAt_id (x,(0:ℝ))).add
    ((dh.hasFDerivAt.sub (hasFDerivAt_id (x,(0:ℝ)))).const_smul t)
  rw [show fderiv ℝ (fun y => y + t • (f y - y)) x = _ from da.fderiv]
  rw [show fderiv ℝ (fun y => y + t • (conj f y - y)) (x,0) = _ from db.fderiv] at hi
  intro a b hab
  apply inj
  apply hi
  have u := congrArg (fderiv ℝ j x) hab
  have ha := DFunLike.congr_fun he a
  have hb := DFunLike.congr_fun he b
  simp only [ContinuousLinearMap.comp_apply] at ha hb
  simpa [ha,hb] using u

end Flat

def half (q : ℕ) : Set (E q) := {x | ‖x.1‖ ≤ 1}
structure SideGerm (f : E q → E q) : Prop where
  smooth : ∀ x ∈ equator q, ∃ U ∈ 𝓝 x, ∃ a : E q → E q,
    ContDiffOn ℝ ∞ a U ∧ ∀ y ∈ U, y ∈ half q → a y = f y
  fix : ∀ x ∈ equator q, ∀ᶠ y in 𝓝 x, ‖y.1‖ = 1 → f y = y
  side : ∀ x ∈ equator q, ∀ᶠ y in 𝓝 x, y ∈ half q → f y ∈ half q
  inv : ∀ x ∈ equator q, ∃ g : E q → E q, DifferentiableAt ℝ g x ∧
    ∀ᶠ y in 𝓝 x, y ∈ half q → g (f y) = y

open JointTopology.Cancellation.StepCompare.WallChange in
/-- Extend the inward germ along the compact equator by a diffeomorphism
fixing the entire unit circle at every transverse parameter. -/
lemma realize {f : E q → E q} (hf : SideGerm f) :
    ∃ m : Move q, ∀ x ∈ equator q, ∀ᶠ y in 𝓝 x, y ∈ half q → m.g y = f y := by
  have hh : IsClosed (half q) := isClosed_le continuous_fst.norm continuous_const
  obtain ⟨a,ha,he⟩ := compactGerm compactEquator hh f (by
    intro x hx
    obtain ⟨U,hu,g,hg,eq⟩ := hf.smooth x hx
    obtain ⟨K,hK,hi,hs⟩ := exists_compact_between (isCompact_singleton (x := x))
      isOpen_interior (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr hu))
    obtain ⟨b,hb,be⟩ := smoothExtend hK.isClosed g (by
      intro y hy
      exact ⟨U,mem_interior_iff_mem_nhds.mp (hs hy),g,hg,fun _ _ => rfl⟩)
    refine ⟨b,hb,?_⟩
    filter_upwards [isOpen_interior.mem_nhds (hi (mem_singleton x))] with y hy h
    exact (be (interior_subset hy)).trans (eq y (interior_subset (hs (interior_subset hy))) h))
  let U : Set (E q) := {x | ∀ᶠ y in 𝓝 x, ‖y.1‖ = 1 → a y = y}
  have hu : IsOpen U := isOpen_iff_mem_nhds.mpr fun _ h => Filter.Eventually.eventually_nhds h
  have sub : equator q ⊆ U := by
    intro x hx
    change ∀ᶠ y in 𝓝 x, ‖y.1‖ = 1 → a y = y
    filter_upwards [he x hx,hf.fix x hx] with y hy hy' h
    exact (hy h.le).trans (hy' h)
  obtain ⟨χ,hχ,_,_,hs,h1⟩ := cutoff compactEquator hu sub
  let v := fun y => χ y • (a y - y)
  have hv : ContDiff ℝ ∞ v := hχ.smul (ha.sub contDiff_id)
  have zeroV (x : E q) (h : ‖x.1‖ = 1) : v x = 0 := by
    by_cases hx : x ∈ tsupport χ
    · have hh : ∀ᶠ y in 𝓝 x, ‖y.1‖ = 1 → a y = y := hs hx
      simp [v,hh.self_of_nhds h]
    simp [v,image_eq_zero_of_notMem_tsupport hx]
  have dv (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (x) (hx : x ∈ equator q) :
      Function.Injective (fderiv ℝ (fun y => y + t • v y) x) := by
    have eq : (fun y => y + t • v y) =ᶠ[𝓝 x] fun y => y + t • (a y - y) := by
      filter_upwards [h1 x hx] with y hy
      simp [v,hy]
    rw [eq.fderiv_eq]
    have fix : ∀ᶠ y in 𝓝 x, ‖y.1‖ = 1 → a y = y := sub hx
    have da := (ha.differentiable (by simp)) x
    have ax := fix.self_of_nhds hx.1
    obtain ⟨g,hg,inv⟩ := hf.inv x hx
    apply Flat.descend hx.1 ax da
    apply Flat.lifted hx.1 ax da fix _ hg _ ht
    · filter_upwards [he x hx,hf.side x hx] with y hy hh h
      rw [hy h]
      exact hh h
    · filter_upwards [he x hx,inv] with y hy hh h
      rw [hy h]
      exact hh h
  obtain ⟨m,hm⟩ := extendMove v hv zeroV dv
  refine ⟨m,fun x hx => ?_⟩
  filter_upwards [he x hx,hm x hx,h1 x hx] with y hy h hy' hmem
  rw [h]
  simp [v,hy',hy hmem]


open JointTopology.Surgery.TraceCharts.Prepared (germContinuous)
open JointTopology.Cancellation.StepCompare.WallChange (readGood)
open SmoothManifolds.ModelData (Euclidean)

variable {B : HandleData.Closed.{0} d} {U : Set B.X}

/-- Coordinates on a piece up to its boundary, with a local inverse on that piece.
Values outside the indicated sides are immaterial. -/
structure HalfChart (B : HandleData.Closed.{0} d) (U : Set B.X) (q : ℕ) where
  put : E q → B.X
  read : B.X → E q
  cont : ∀ x ∈ equator q, ContinuousWithinAt put (half q) x
  left : ∀ x ∈ equator q, ∀ᶠ y in 𝓝 x, y ∈ half q → put y ∈ U ∧ read (put y) = y
  right : ∀ x ∈ equator q, ∀ᶠ y in 𝓝 (put x), y ∈ U → read y ∈ half q ∧ put (read y) = y
  push : ∀ {m} {s : Set (Euclidean m)} (p : s → E q) (z : s), p z ∈ equator q →
    ambient id s p z → (∀ y, p y ∈ half q) → charts B.smooth s (put ∘ p) z
  pull : ∀ {m} {s : Set (Euclidean m)} (p : s → B.X) (z : s),
    (∃ x ∈ equator q, put x = p z) → charts B.smooth s p z →
    (∀ᶠ y in 𝓝 z, p y ∈ U) → ambient id s (read ∘ p) z

variable (A C : HalfChart B U q)

lemma transition {x : E q} (hx : x ∈ equator q) (h : A.put x = C.put x) :
    ∃ a : E q → E q, ContDiff ℝ ∞ a ∧
      ∀ᶠ y in 𝓝 x, y ∈ half q → a y = A.read (C.put y) := by
  apply readGood (s := half q) (x := x) hx.1.le (A.read ∘ C.put)
  intro m s p z hz hp hs
  have hc := C.push p z (hz.symm ▸ hx) hp hs
  apply A.pull (C.put ∘ p) z ⟨x,hx,by rw [Function.comp_apply,hz,h]⟩ hc
  have ev := C.left x hx
  rw [← hz] at ev
  filter_upwards [(germContinuous hp).eventually ev] with y hy
  exact (hy (hs y)).1

lemma compareCharts (h : ∀ x ∈ equator q, ∀ᶠ y in 𝓝 x, ‖y.1‖ = 1 → A.put y = C.put y) :
    ∃ m : Move q, ∀ x ∈ equator q, ∀ᶠ y in 𝓝 x, y ∈ half q → A.put (m.g y) = C.put y := by
  have he (x) (hx : x ∈ equator q) := (h x hx).self_of_nhds hx.1
  have back (x) (hx : x ∈ equator q) : ∀ᶠ y in 𝓝 x, y ∈ half q →
      A.read (C.put y) ∈ half q ∧ A.put (A.read (C.put y)) = C.put y := by
    have ev := A.right x hx
    rw [he x hx] at ev
    have hv := (C.cont x hx).eventually ev
    rw [eventually_nhdsWithin_iff] at hv
    filter_upwards [C.left x hx,hv] with y hy hv' hy'
    exact hv' hy' (hy hy').1
  have germ : SideGerm (A.read ∘ C.put) := by
    constructor
    · intro x hx
      obtain ⟨a,ha,ea⟩ := transition A C hx (he x hx)
      exact ⟨_,ea,a,ha.contDiffOn,fun _ hy => hy⟩
    · intro x hx
      filter_upwards [h x hx,A.left x hx] with y hy hy' hr
      rw [Function.comp_apply,← hy hr]
      exact (hy' hr.le).2
    · intro x hx
      exact (back x hx).mono fun _ hy hh => (hy hh).1
    · intro x hx
      obtain ⟨a,ha,ea⟩ := transition A C hx (he x hx)
      obtain ⟨b,hb,eb⟩ := transition C A hx (he x hx).symm
      have ax : a x = x := by
        rw [ea.self_of_nhds hx.1.le,← he x hx]
        exact ((A.left x hx).self_of_nhds hx.1.le).2
      have hv : Tendsto a (𝓝 x) (𝓝 x) := by simpa only [ax] using ha.continuous.continuousAt.tendsto (x := x)
      refine ⟨b,(hb.differentiable (by simp)) x,?_⟩
      filter_upwards [C.left x hx,ea,back x hx,hv.eventually eb] with y hy ha' hr hb' hy'
      rw [ha' hy'] at hb'
      rw [Function.comp_apply,hb' (hr hy').1,(hr hy').2]
      exact (hy hy').2
  obtain ⟨m,hm⟩ := realize germ
  refine ⟨m,fun x hx => ?_⟩
  filter_upwards [hm x hx,back x hx] with y hy hb h'
  rw [hy h']
  exact (hb h').2


structure Alignment (a : CapDisk q → B.X) (b : E q → B.X) where
  domain : Set B.X
  old : HalfChart B domain q
  collar : HalfChart B domain q
  oldEq : ∀ p, old.put (raw p) = a p
  collarEq : ∀ x ∈ equator q, ∀ᶠ y in 𝓝 x, y ∈ half q → collar.put y = b y
  same : ∀ x ∈ equator q, ∀ᶠ y in 𝓝 x, ‖y.1‖ = 1 → old.put y = collar.put y

lemma aligned {a : CapDisk q → B.X} {b : E q → B.X} (A : Alignment a b) :
    ∃ m : Move q, ∀ p : CapDisk q, ‖p.1.val‖ = 1 →
      ∀ᶠ y in 𝓝 p, a ((side m).map y) = b (point y) := by
  obtain ⟨m,hm⟩ := compareCharts A.old A.collar A.same
  refine ⟨m,fun p hp => ?_⟩
  have he : point p ∈ equator q := ⟨hp,lateralBound p.2⟩
  have hc : Continuous (@point q) := by unfold point lateral; fun_prop
  filter_upwards [(hc.tendsto p).eventually (hm _ he),
    (hc.tendsto p).eventually (A.collarEq _ he)] with y hy hy'
  have h : point y ∈ half q := (diskModel y.1).property
  exact (A.oldEq _).symm.trans ((hy h).trans (hy' h))

lemma joined {J : PairedLowerSpec.Double} (c : Caps J) (t : C(CylinderDisk q,B.X))
    {a b : E q → B.X}
    (l : Alignment (⇑t ∘ liftSide J.outside) a)
    (r : Alignment (⇑t ∘ liftSide J.inside) b) :
    ∃ (f : Correction J q) (m n : Move q), f.left = (side m).map ∧ f.right = (side n).map ∧
      ∀ p : CapDisk q, ‖p.1.val‖ = 1 →
      ∀ᶠ y in 𝓝 p, t (f.map (liftSide J.outside y)) = a (point y) ∧
        t (f.map (liftSide J.inside y)) = b (point y) := by
  obtain ⟨m,hm⟩ := aligned l
  obtain ⟨n,hn⟩ := aligned r
  obtain ⟨f,hf,hg⟩ := glueSides c shrinkZero shrinkInj (side m) (side n)
  refine ⟨f,m,n,hf,hg,fun p hp => ?_⟩
  filter_upwards [hm p hp,hn p hp] with y hy hy'
  rw [f.old,f.face,hf,hg]
  exact ⟨hy,hy'⟩

end Change
end IndexGeometry.TOP08.LowerFramedMeridians
end

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace IndexGeometry.TOP08.LowerFramedMeridians
open JointTopology Set PairedLowerSpec Filter Topology
open JointTopology.HandleData JointTopology.SurgeryData
open JointTopology.DiskCopies JointTopology.DiskSpec JointTopology.Incidence
open P202Specs.SpheresDisks Thick Change
open JointTopology.Surgery.TraceCharts JointTopology.Surgery.TraceCharts.Prepared
open JointTopology.Cancellation.StepCompare.WallChange (goodComp globalize)
open SmoothManifolds.ModelData (Euclidean)
open scoped ContDiff

variable {d q m : ℕ} {L B : HandleData.Closed.{0} d}
  {a : Framing L 2 q} {r : HandleData.Sphere q} {e : C(disk 2,L.X)}
  (R : RoundFoot a r e) {s : Set (Euclidean m)} {z : s}

namespace Param

section Calculus
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ X]

lemma localMap {p : s → X} {f : X → Y} {U : Set X}
    (h : Good z p) (ho : IsOpen U) (hu : p z ∈ U) (hf : ContDiffOn ℝ ∞ f U) :
    Good z (f ∘ p) := by
  obtain ⟨g,hg,eq⟩ := globalize ho hu hf
  exact goodComp h hg ((germContinuous h).eventually eq)

lemma immersion {p : s → X} {f : X → Y} {g : Y → X} {U : Set X}
    (hc : ContinuousAt p z) (ho : IsOpen U) (hu : p z ∈ U) (hf : ContDiffOn ℝ ∞ f U)
    (hg : DifferentiableAt ℝ g (f (p z))) (he : ∀ᶠ y in 𝓝 (p z), g (f y) = y) :
    Good z p ↔ Good z (f ∘ p) := by
  refine ⟨fun h => localMap h ho hu hf,fun h => ?_⟩
  let L := fderiv ℝ g (f (p z))
  have eq : g ∘ f =ᶠ[𝓝 (p z)] id := he
  have hd := ((hf.contDiffAt (ho.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
  have key := ((hg.hasFDerivAt.comp _ hd).congr_of_eventuallyEq eq.symm).unique
    (hasFDerivAt_id _)
  have hin : Function.Injective (fderiv ℝ (L ∘ f) (p z)) := by
    rw [(L.hasFDerivAt.comp _ hd).fderiv]
    change Function.Injective ((fderiv ℝ g (f (p z))).comp _)
    rw [key]
    exact Function.injective_id
  obtain ⟨j,hx,hj,hj'⟩ := JointTopology.Surgery.Radial.smoothInverse ho
    (L.contDiff.comp_contDiffOn hf) hu hin
  have hm : Good z (j ∘ p) := by rw [hj]; exact germMap h L L.contDiff
  have hjp := localMap hm j.open_target (j.map_source hx) hj'
  exact germChange (hc.eventually (j.open_source.eventually_mem hx) |>.mono
    fun y hy => j.left_inv hy) hjp

end Calculus

lemma interior {F : V 2 → V 2 × ℝ} (h : SHemisphere.smoothPatch {x | ‖x‖ < 1} F)
    (p : s → V 2) (hc : ContinuousAt p z) (hp : ‖p z‖ < 1) :
    Good z p ↔ Good z (F ∘ p) := by
  have ho : IsOpen {x : V 2 | ‖x‖ < 1} := isOpen_lt continuous_id.norm continuous_const
  obtain ⟨_,g,hg,he,_⟩ := h _ hp
  rw [nhdsWithin_eq_nhds.mpr (ho.mem_nhds hp)] at he
  exact immersion hc ho hp (fun x hx => (h x hx).1.contDiffWithinAt)
    (hg.differentiableAt (by simp)) he

open Real
abbrev kappa : ℝ := π/2
def belt (p : V 2 × ℝ) : V 2 × ℝ := (cos (kappa*p.2) • p.1,sin (kappa*p.2))
lemma beltPlot (p : s → V 2 × ℝ) (hc : ContinuousAt p z) (hp : (p z).2 = 0) :
    Good z p ↔ Good z (belt ∘ p) := by
  let g := fun y : V 2 × ℝ => ((cos (arcsin y.2))⁻¹ • y.1, arcsin y.2 / kappa)
  have ha : 0 < kappa := pi_div_two_pos
  have hv : (belt (p z)).2 = 0 := by simp [belt,hp]
  have hg : ContDiffAt ℝ ∞ g (belt (p z)) := by
    have hs := (contDiffAt_arcsin (n := ∞) (by rw [hv];norm_num : (belt (p z)).2 ≠ -1)
      (by rw [hv]; norm_num)).comp (belt (p z)) contDiffAt_snd
    exact ((hs.cos.inv (by simp [hv])).smul contDiffAt_fst).prodMk (hs.div_const _)
  apply immersion (g := g) hc isOpen_univ (mem_univ _) (by unfold belt; fun_prop)
    (hg.differentiableAt (by simp))
  have h : ∀ᶠ y in 𝓝 (p z), kappa * y.2 ∈ Ioo (-kappa) kappa :=
    (continuous_const.mul continuous_snd).continuousAt.eventually
      (isOpen_Ioo.mem_nhds (by simp [hp,ha]))
  filter_upwards [h] with y hy
  simp only [g,belt,arcsin_sin hy.1.le hy.2.le,
    inv_smul_smul₀ (cos_pos_of_mem_Ioo hy).ne',mul_div_cancel_left₀ _ ha.ne']

variable {J : PairedLowerSpec.Double}
lemma signed (c : Caps J) (u : HandleData.Sphere 2) (t : ℝ) (ht : |t| < 1) :
    c.c (u.val,t) = belt (u.val,t) := by
  let y := SHemisphere.radial u t ht
  have hn : ‖y.val‖ = 1 - |t| := by
    simp [y,SHemisphere.radial,norm_smul,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr ht),u.property]
  have hk : kappa * ‖y.val‖ = π/2 - kappa * |t| := by rw [hn,mul_sub,mul_one]
  obtain ⟨h1,h2,h3,h4⟩ := c.trig y
  have h : (c.j y).val.1 = cos (kappa*t) • u.val := by
    rw [h4,hk,sin_pi_div_two_sub,hn]
    change _ • ((1 - |t|) • u.val) = _
    rw [smul_smul,div_mul_cancel₀ _ (sub_pos.mpr ht).ne',
      ← abs_of_pos (show 0 < kappa from pi_div_two_pos),← abs_mul,cos_abs,
      abs_of_pos (show 0 < kappa from pi_div_two_pos)]
  rw [c.seam u t ht]
  split
  next ht' =>
    apply Prod.ext (h3.trans h)
    change (c.i y).val.2 = sin (kappa*t)
    rw [h1,hk,cos_pi_div_two_sub,abs_of_nonpos ht',mul_neg,sin_neg,neg_neg]
  next ht' =>
    apply Prod.ext h
    change (c.j y).val.2 = sin (kappa*t)
    rw [h2,hk,cos_pi_div_two_sub,abs_of_pos (lt_of_not_ge ht')]

def coords (x : Surface 2) := (roundSurface.symm x).val

lemma rawSphere (p : s → HandleData.Sphere 3) :
    Good z (fun y => (p y).val) ↔ Good z (fun y => coords (asSurface (p y))) := by
  let X := WithLp 2 (V 2 × ℝ)
  have dim : Module.finrank ℝ X = 3 := by
    rw [(WithLp.linearEquiv 2 ℝ (V 2 × ℝ)).finrank_eq]
    simp [V]
  let a := ((stdOrthonormalBasis ℝ X).reindex (finCongr dim)).repr
  let l : V 3 ≃L[ℝ] V 2 × ℝ :=
    a.symm.toContinuousLinearEquiv.trans (WithLp.linearEquiv 2 ℝ (V 2 × ℝ)).toContinuousLinearEquiv
  have he (x : HandleData.Sphere 3) : coords (asSurface x) = l x.val := rfl
  simp_rw [he]
  constructor
  · exact fun h => germMap h l l.contDiff
  · intro h
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using germMap h l.symm l.symm.contDiff

structure Fold (J : PairedLowerSpec.Double) where
  x : C(Surface 2,disk 2)
  t : C(Surface 2,ℝ)
  left : ∀ y, x (J.outside y) = y
  right : ∀ y, x (J.inside y) = y
  neg : ∀ y, t (J.outside y) = ‖y.val‖ - 1
  pos : ∀ y, t (J.inside y) = 1 - ‖y.val‖

lemma fold (c : Caps J) : Nonempty (Fold J) := by
  obtain ⟨x,l,r⟩ := pasteFixed J c (ContinuousMap.id _) (ContinuousMap.id _) (fun _ _ => rfl)
  obtain ⟨t,h,g⟩ := pasteFixed J c ⟨fun y => ‖y.val‖ - 1,by fun_prop⟩
    ⟨fun y => 1 - ‖y.val‖,by fun_prop⟩ (by intro y hy; simp [hy])
  exact ⟨⟨x,t,l,r,h,g⟩⟩

lemma oldCoord (c : Caps J) (x : disk 2) : coords (J.outside x) = c.f x.val := by
  rw [coords,c.left,Function.comp_apply,roundSurface.symm_apply_apply]
  exact (c.formula (diskModel x)).1

lemma newCoord (c : Caps J) (x : disk 2) : coords (J.inside x) = c.g x.val := by
  rw [coords,c.right,Function.comp_apply,roundSurface.symm_apply_apply]
  exact (c.formula (diskModel x)).2

def unit (x : V 2) := ‖x‖⁻¹ • x

lemma unitNorm {x : V 2} (h : x ≠ 0) : ‖unit x‖ = 1 := by
  simp [unit,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

lemma signedCoords (c : Caps J) (w : Fold J) (y : Surface 2)
    (h : (w.x y).val ≠ 0) :
    coords y = belt (unit (w.x y).val,w.t y) := by
  let u : HandleData.Sphere 2 := ⟨_,unitNorm h⟩
  have ht : |w.t y| = 1 - ‖(w.x y).val‖ := by
    rcases J.cover y with ⟨v,rfl⟩|⟨v,rfl⟩
    · rw [w.left,w.neg,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (show ‖v.val‖ ≤ 1 from (diskModel v).property))]
    · rw [w.right,w.pos,abs_of_nonneg (sub_nonneg.mpr (show ‖v.val‖ ≤ 1 from (diskModel v).property))]
  have hb : |w.t y| < 1 := by rw [ht]; linarith [norm_pos_iff.mpr h]
  have hr : SHemisphere.radial u (w.t y) hb = diskModel (w.x y) := by
    apply Subtype.ext
    change (1 - |w.t y|) • unit (w.x y).val = (w.x y).val
    rw [ht,sub_sub_cancel,unit,smul_inv_smul₀ (norm_ne_zero_iff.mpr h)]
  change _ = belt (u.val,w.t y)
  rw [← signed c _ _ hb,c.seam u _ hb,hr]
  split
  next hle =>
    have hy : y = J.outside (w.x y) := by
      rcases J.cover y with ⟨v,rfl⟩|⟨v,rfl⟩
      · rw [w.left]
      rw [w.pos] at hle
      rw [w.right,c.agree v (le_antisymm (diskModel v).property (sub_nonpos.mp hle))]
    exact (congrArg coords hy).trans ((oldCoord c _).trans (c.formula (diskModel (w.x y))).1.symm)
  next hgt =>
    have hy : y = J.inside (w.x y) := by
      rcases J.cover y with ⟨v,rfl⟩|⟨v,rfl⟩
      · rw [w.neg] at hgt
        exact (hgt (sub_nonpos.mpr (diskModel v).property)).elim
      rw [w.right]
    exact (congrArg coords hy).trans ((newCoord c _).trans (c.formula (diskModel (w.x y))).2.symm)

lemma iffEq {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : s → X} (h : f =ᶠ[𝓝 z] g) : Good z f ↔ Good z g :=
  ⟨germChange h,germChange h.symm⟩

lemma iffPair {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : s → X) (g : s → Y) :
    Good z (fun y => (f y,g y)) ↔ Good z f ∧ Good z g :=
  ⟨fun h => ⟨germFst h,germSnd h⟩,fun h => germPair h.1 h.2⟩

lemma diskPlot (M : Move q) (p : s → CapDisk q) :
    Good z (raw ∘ p) ↔ Good z (raw ∘ (side M).map ∘ p) := by
  change Good z (fun y => ((p y).1.val,(p y).2.val)) ↔ Good z (M.g ∘ point ∘ p)
  have inv : Good z (point ∘ p) ↔ Good z (M.g ∘ point ∘ p) := by
    refine ⟨fun h => germMap h _ M.smooth,fun h => ?_⟩
    simpa [Function.comp_def] using germMap h M.g.symm M.inverse
  rw [← inv,iffPair]
  change _ ↔ Good z (fun y => ((p y).1.val,(2:ℝ)⁻¹ • (p y).2.val))
  rw [iffPair]
  apply and_congr_right
  intro _
  constructor
  · exact fun h => germMap h (fun v => (2:ℝ)⁻¹ • v) (by fun_prop)
  · intro h
    simpa [smul_inv_smul₀] using germMap h (fun v => (2:ℝ) • v) (by fun_prop)

lemma foldSide (w : Fold J) (y : Surface 2) :
    (w.t y = ‖(w.x y).val‖ - 1 ∧ J.outside (w.x y) = y) ∨
    (w.t y = 1 - ‖(w.x y).val‖ ∧ J.inside (w.x y) = y) := by
  rcases J.cover y with ⟨v,rfl⟩|⟨v,rfl⟩
  · left; rw [w.left,w.neg]; exact ⟨rfl,rfl⟩
  · right; rw [w.right,w.pos]; exact ⟨rfl,rfl⟩

lemma signedPlot (c : Caps J) (w : Fold J) (p : s → Surface 2)
    (hc : ContinuousAt p z) (hz : w.t (p z) = 0) :
    Good z (coords ∘ p) ↔ Good z (fun y => (unit (w.x (p y)).val,w.t (p y))) := by
  have he : ‖(w.x (p z)).val‖ = 1 := by
    rcases foldSide w (p z) with h|h <;> linarith [h.1]
  have hn := norm_ne_zero_iff.mp (by rw [he];norm_num : ‖(w.x (p z)).val‖ ≠ 0)
  have h : ContinuousAt (fun y => (w.x (p y)).val) z := continuous_subtype_val.continuousAt.comp (w.x.continuous.continuousAt.comp hc)
  have hu : ContinuousAt (fun y => unit (w.x (p y)).val) z :=
    (h.norm.inv₀ (norm_ne_zero_iff.mpr hn)).smul h
  refine (iffEq ?_).trans (beltPlot _ (hu.prodMk_nhds (w.t.continuous.continuousAt.comp hc)) hz).symm
  filter_upwards [h.eventually_ne hn] with y hy using signedCoords c w _ hy

end Param
namespace Param
variable {J : PairedLowerSpec.Double} {t : C(CylinderDisk q,B.X)}

abbrev Band (q : ℕ) := (V 2 × ℝ) × V (q-1)
def lower (y : Change.E q) : Band q := ((unit y.1,‖y.1‖ - 1),y.2)
def upper (y : Change.E q) : Band q := ((unit y.1,1 - ‖y.1‖),y.2)

structure Compatible (t : C(CylinderDisk q,B.X)) (J : PairedLowerSpec.Double)
    (b : Band q → B.X) where
  old : ∀ p, matchesAt (ambient raw) (charts B.smooth) (⇑t ∘ liftSide J.outside) p
  face : ∀ p, matchesAt (ambient raw) (charts B.smooth) (⇑t ∘ liftSide J.inside) p
  l : Alignment (⇑t ∘ liftSide J.outside) (b ∘ lower)
  r : Alignment (⇑t ∘ liftSide J.inside) (b ∘ upper)
  seam : ∀ {m} {s : Set (Euclidean m)} (p : s → Band q) (z : s), ContinuousAt p z →
    (∀ᶠ y in 𝓝 z, ‖(p y).1.1‖ = 1) → (p z).1.2 = 0 → ‖(p z).2‖ ≤ 1/2 →
    (Good z p ↔ charts B.smooth s (b ∘ p) z)

def evaluate (t : C(CylinderDisk q,B.X)) (f : Correction J q) (p : Wall 3 (q-1)) :=
  t (f.map (asSurface p.1,p.2))

def test (p : s → Wall 3 (q-1)) (y : s) := asSurface (p y).1
def folded (w : Fold J) (p : s → Wall 3 (q-1)) (y : s) : CapDisk q :=
  (w.x (test p y),(p y).2)

lemma first (p : s → Wall 3 (q-1)) :
    wallPlots 3 (q-1) s p z ↔
      Good z (coords ∘ test p) ∧ Good z (fun y => (p y).2.val) := by
  change Good z (fun y => ((p y).1.val,(p y).2.val)) ↔ _
  rw [iffPair,rawSphere (fun y => (p y).1)]
  rfl

lemma atCap (w : Fold J) {f : Correction J q} {M : Move q}
    (j : disk 2 → Surface 2) (F : V 2 → V 2 × ℝ)
    (h : SHemisphere.smoothPatch {x | ‖x‖ < 1} F)
    (hj : ∀ x, coords (j x) = F x.val)
    (hs : ∀ v, matchesAt (ambient raw) (charts B.smooth) (⇑t ∘ liftSide j) v)
    (hf : ∀ v, f.map (liftSide j v) = liftSide j ((side M).map v))
    (p : s → Wall 3 (q-1)) (hc : ContinuousAt p z)
    (hi : ‖(w.x (test p z)).val‖ < 1)
    (he : ∀ᶠ y in 𝓝 z, j (w.x (test p y)) = test p y) :
    wallPlots 3 (q-1) s p z ↔ charts B.smooth s (evaluate t f ∘ p) z := by
  have cx : ContinuousAt (fun y => (w.x (test p y)).val) z :=
    continuous_subtype_val.continuousAt.comp (w.x.continuous.continuousAt.comp
      (asSurface.continuous.continuousAt.comp hc.fst))
  let v := (side M).map ∘ folded w p
  have eq : coords ∘ test p =ᶠ[𝓝 z] F ∘ (fun y => (w.x (test p y)).val) :=
    he.mono fun y hy => (congrArg coords hy.symm).trans (hj _)
  rw [first,iffEq eq,← interior h _ cx hi,← iffPair]
  change Good z (raw ∘ folded w p) ↔ _
  refine (diskPlot M _).trans ((hs _ m s v z rfl).trans (DGlue.chartsCongr B.smooth ?_))
  filter_upwards [he] with y hy
  change t (liftSide j ((side M).map (folded w p y))) = t (f.map (test p y,(p y).2))
  rw [← hf]
  exact congrArg (fun x => t (f.map (x,(p y).2))) hy

def middle (w : Fold J) (p : s → Wall 3 (q-1)) (y : s) : Band q :=
  ((unit (w.x (test p y)).val,w.t (test p y)),lateral (p y).2)

lemma atSeam (c : Caps J) (w : Fold J) {f : Correction J q}
    {b : Band q → B.X} (H : Compatible t J b)
    (hf : ∀ v : CapDisk q, ‖v.1.val‖ = 1 →
      ∀ᶠ y in 𝓝 v, t (f.map (liftSide J.outside y)) = b (lower (point y)) ∧
        t (f.map (liftSide J.inside y)) = b (upper (point y)))
    (p : s → Wall 3 (q-1)) (hc : ContinuousAt p z) (hz : w.t (test p z) = 0) :
    wallPlots 3 (q-1) s p z ↔ charts B.smooth s (evaluate t f ∘ p) z := by
  have ht : ContinuousAt (test p) z := asSurface.continuous.continuousAt.comp hc.fst
  have hx : ContinuousAt (fun y => (w.x (test p y)).val) z :=
    continuous_subtype_val.continuousAt.comp (w.x.continuous.continuousAt.comp ht)
  have he : ‖(w.x (test p z)).val‖ = 1 := by
    rcases foldSide w (test p z) with h|h <;> linarith [h.1]
  have hn := norm_ne_zero_iff.mp (by rw [he];norm_num : ‖(w.x (test p z)).val‖ ≠ 0)
  have hm : ContinuousAt (middle w p) z :=
    (((hx.norm.inv₀ (norm_ne_zero_iff.mpr hn)).smul hx).prodMk_nhds
      (w.t.continuous.continuousAt.comp ht)).prodMk_nhds
      ((continuousAt_const (y := (2:ℝ)⁻¹)).smul (continuous_subtype_val.continuousAt.comp hc.snd))
  have cp : ContinuousAt (folded w p) z :=
    (w.x.continuous.continuousAt.comp ht).prodMk_nhds hc.snd
  have eq : b ∘ middle w p =ᶠ[𝓝 z] evaluate t f ∘ p := by
    filter_upwards [cp.eventually (hf _ he)] with y hy
    change b ((_,w.t (test p y)),_) = t (f.map (test p y,(p y).2))
    rcases foldSide w (test p y) with h|h
    · rw [h.1]
      exact hy.1.symm.trans (congrArg (fun x => t (f.map (x,(p y).2))) h.2)
    · rw [h.1]
      exact hy.2.symm.trans (congrArg (fun x => t (f.map (x,(p y).2))) h.2)
  rw [first,signedPlot c w _ ht hz,← DGlue.chartsCongr B.smooth eq,
    ← H.seam _ _ hm ((hx.eventually_ne hn).mono fun _ h => unitNorm h) hz (lateralBound _)]
  unfold middle
  conv_rhs => rw [iffPair]
  apply and_congr_right
  intro _
  constructor
  · exact fun h => germMap h (fun v => (2:ℝ)⁻¹ • v) (by fun_prop)
  · intro h
    simpa [Thick.lateral,smul_inv_smul₀] using germMap h (fun v => (2:ℝ) • v) (by fun_prop)

theorem finish (c : Caps J) {b : Band q → B.X} (H : Compatible t J b)
    (emb : IsEmbedding t) :
    ∃ f : Correction J q, ∀ z, matchesAt (wallPlots 3 (q-1)) (charts B.smooth) (evaluate t f) z := by
  obtain ⟨f,M,N,l,r,hf⟩ := joined c t H.l H.r
  obtain ⟨w⟩ := fold c
  refine ⟨f,?_⟩
  intro x m s p z _
  have equiv (hc : ContinuousAt p z) :
      wallPlots 3 (q-1) s p z ↔ charts B.smooth s (evaluate t f ∘ p) z := by
    have ht : ContinuousAt (fun y => w.t (test p y)) z :=
      w.t.continuous.continuousAt.comp (asSurface.continuous.continuousAt.comp hc.fst)
    rcases lt_trichotomy (w.t (test p z)) 0 with h|h|h
    · have ev := ht.eventually (gt_mem_nhds h)
      have aux : ∀ᶠ y in 𝓝 z, ‖(w.x (test p y)).val‖ < 1 ∧
          J.outside (w.x (test p y)) = test p y := by
        filter_upwards [ev] with y hy
        change w.t (test p y) < 0 at hy
        have hd : ‖(w.x (test p y)).val‖ ≤ 1 := (diskModel _).property
        rcases foldSide w (test p y) with hl|hl
        · exact ⟨by linarith [hl.1],hl.2⟩
        linarith [hl.1]
      exact atCap w J.outside c.f c.smoothLeft (oldCoord c) H.old
        (M := M) (fun v => by rw [f.old,l]) p hc aux.self_of_nhds.1 (aux.mono fun _ hy => hy.2)
    · exact atSeam c w H hf p hc h
    · have ev := ht.eventually (lt_mem_nhds h)
      have aux : ∀ᶠ y in 𝓝 z, ‖(w.x (test p y)).val‖ < 1 ∧
          J.inside (w.x (test p y)) = test p y := by
        filter_upwards [ev] with y hy
        change 0 < w.t (test p y) at hy
        have hd : ‖(w.x (test p y)).val‖ ≤ 1 := (diskModel _).property
        rcases foldSide w (test p y) with hl|hl
        · linarith [hl.1]
        exact ⟨by linarith [hl.1],hl.2⟩
      exact atCap w J.inside c.g c.smoothRight (newCoord c) H.face
        (M := N) (fun v => by rw [f.face,r]) p hc aux.self_of_nhds.1 (aux.mono fun _ hy => hy.2)
  constructor
  · intro h
    have hh := germContinuous (show Good z (fun y => ((p y).1.val,(p y).2.val)) from h)
    exact (equiv ((IsInducing.subtypeVal.continuousAt_iff.mpr hh.fst).prodMk_nhds
      (IsInducing.subtypeVal.continuousAt_iff.mpr hh.snd))).mp h
  · intro h
    let := surfaceCompact
    let := compactD (q-1)
    have : T2Space (Surface 2) := asSurface.symm.isEmbedding.t2Space
    have he := (f.map.continuous.isClosedEmbedding f.inj).isEmbedding
    have hi : IsEmbedding (evaluate t f) :=
      emb.comp (he.comp (asSurface.prodCongr (Homeomorph.refl _)).isEmbedding)
    exact (equiv (hi.isInducing.continuousAt_iff.mpr h.1)).mpr h

end Param
end IndexGeometry.TOP08.LowerFramedMeridians
end

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
namespace IndexGeometry.TOP08.LowerFramedMeridians
open JointTopology Set PairedLowerSpec Filter Topology
open JointTopology.HandleData JointTopology.SurgeryData
open JointTopology.DiskCopies JointTopology.DiskSpec JointTopology.Incidence
open P202Specs.SpheresDisks Thick Change
open JointTopology.Surgery.TraceCharts JointTopology.Surgery.TraceCharts.Prepared
open JointTopology.Cancellation.StepCompare.WallChange (goodComp globalize)
open SmoothManifolds.ModelData (Euclidean)
open scoped ContDiff

variable {d q m : ℕ} {L B : HandleData.Closed.{0} d}
  {a : Framing L 2 q} {r : HandleData.Sphere q} {e : C(disk 2,L.X)}
  (R : RoundFoot a r e) {s : Set (Euclidean m)} {z : s}

namespace Local
open Param
variable {U : Set B.X}
section General
variable {X : Type} [TopologicalSpace X]

lemma chart (i : X → Change.E q) (hi : IsEmbedding i)
    (j : X → B.X) (hj : Continuous j) (inj : Function.Injective j)
    (smooth : ∀ p, matchesAt (ambient i) (charts B.smooth) j p)
    (sub : ∀ x, i x ∈ half q ∧ j x ∈ U)
    (src : ∀ x ∈ equator q, ∀ᶠ y in 𝓝 x, y ∈ half q → y ∈ range i)
    (dst : ∀ x, i x ∈ equator q → ∀ᶠ y in 𝓝 (j x), y ∈ U → y ∈ range j) :
    ∃ A : HalfChart B U q, ∀ y, A.put (i y) = j y := by
  classical
  have : Nonempty X := by
    have he : ∃ x : V 2, ‖x‖ = 1 := by
      obtain ⟨x,hx⟩ := exists_ne (0 : V 2)
      exact ⟨_,unitNorm hx⟩
    obtain ⟨x,hx⟩ := he
    obtain ⟨v,_⟩ := (src (x,0) ⟨hx,by norm_num⟩).self_of_nhds hx.le
    exact ⟨v⟩
  let l := Function.invFun i
  let r := Function.invFun j
  have hl : Function.LeftInverse l i := Function.leftInverse_invFun hi.injective
  have hr : Function.LeftInverse r j := Function.leftInverse_invFun inj
  have eq (x) (hx : x ∈ equator q) : ∀ᶠ y in 𝓝 x, y ∈ half q → i (l y) = y :=
    (src x hx).mono fun _ h hy => Function.invFun_eq (h hy)
  have val (x) (hx : x ∈ equator q) := (eq x hx).self_of_nhds hx.1.le
  have back (x) (hx : x ∈ equator q) := dst (l x) (by rwa [val _ hx])
  refine ⟨⟨j ∘ l,i ∘ r,?_,?_,?_,?_,?_⟩,fun y => congrArg j (hl y)⟩
  · intro x hx
    have hc : ContinuousWithinAt l (half q) x := by
      apply hi.isInducing.continuousWithinAt_iff.mpr
      exact continuousWithinAt_id.congr_of_eventuallyEq
        (eventually_nhdsWithin_iff.mpr (eq _ hx)) (val x hx)
    exact hj.continuousAt.comp_continuousWithinAt hc
  · intro x hx
    filter_upwards [eq _ hx] with y hy h
    exact ⟨(sub _).2,(congrArg i (hr _)).trans (hy h)⟩
  · intro x hx
    filter_upwards [back _ hx] with y hy h
    obtain ⟨v,rfl⟩ := hy h
    simp only [Function.comp_apply,hr _,hl _]
    exact ⟨(sub _).1,trivial⟩
  · intro m s p z hz hp hs
    apply (smooth _ m s (l ∘ p) z rfl).mp
    apply germChange _ hp
    filter_upwards [(germContinuous hp).eventually (eq _ hz)] with y hy
    exact (hy (hs y)).symm
  · rintro m s p z ⟨x,hx,hp⟩ h hu
    have ev := back x hx
    change j (l x) = p z at hp
    rw [hp] at ev
    have he : (j ∘ (r ∘ p)) =ᶠ[𝓝 z] p := by
      filter_upwards [h.1.eventually ev,hu] with y hy h'
      exact Function.invFun_eq (hy h')
    exact (smooth _ m s (r ∘ p) z rfl).mpr ((DGlue.chartsCongr B.smooth he).mpr h)
end General

lemma near {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (h : IsEmbedding f) {x : X} {P : Y → Prop}
    (hp : ∀ᶠ y in 𝓝 x, P (f y)) : ∀ᶠ y in 𝓝 (f x), y ∈ range f → P y := by
  rw [h.isInducing.nhds_eq_comap,eventually_comap] at hp
  filter_upwards [hp] with y hy h
  obtain ⟨u,rfl⟩ := h
  exact hy u rfl

lemma rawEmb : IsEmbedding (@raw q) := by
  let := compactD 2
  let := diskModel.symm.compactSpace
  let := compactD (q-1)
  have hc : Continuous (@raw q) := by unfold raw; fun_prop
  exact (hc.isClosedEmbedding rawInj).isEmbedding

lemma rawSource (x : Change.E q) (hx : x ∈ equator q) :
    ∀ᶠ y in 𝓝 x, y ∈ half q → y ∈ range (@raw q) := by
  filter_upwards [continuous_snd.norm.continuousAt.eventually
    (gt_mem_nhds (by linarith [hx.2] : ‖x.2‖ < 1))] with y hy h
  exact ⟨(diskModel.symm ⟨y.1,h⟩,⟨y.2,le_of_lt hy⟩),rfl⟩

def split := R.split.toContinuousLinearEquiv.trans
  (WithLp.linearEquiv 2 ℝ (ℝ × V (q-1))).toContinuousLinearEquiv

lemma splitPole (z : D q) : split R (pole R z).val = (-depth z,Thick.lateral z) := poleEq R z

def ang (v : V (q-1)) := Real.sqrt (1 - ‖(2:ℝ)⁻¹ • v‖^2)
def rad (v : V (q-1)) := 2 - ang v

lemma angSmooth : ContDiffOn ℝ ∞ (@ang q) {v | ‖v‖ < 2} := by
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  unfold ang
  apply ContDiffAt.sqrt
  · have hd : ContDiffAt ℝ ∞ (fun v : V (q-1) => (2:ℝ)⁻¹ • v) x := by fun_prop
    exact (contDiffAt_const (c := (1:ℝ))).sub (hd.norm_sq ℝ)
  · change ‖x‖ < 2 at hx
    rw [norm_smul]
    norm_num
    nlinarith [norm_nonneg x]

lemma radSmooth : ContDiffOn ℝ ∞ (@rad q) {v | ‖v‖ < 2} := contDiffOn_const.sub angSmooth

lemma depthPlot (v : s → D q) (h : Good z (fun y => (v y).val)) :
    Good z (fun y => depth (v y)) :=
  localMap (f := @ang q) h (isOpen_lt continuous_id.norm continuous_const)
    (show ‖(v z).val‖ < 2 by linarith [(v z).property]) angSmooth

lemma polePlot (v : s → D q) :
    Good z (fun y => (pole R (v y)).val) ↔ Good z (fun y => (v y).val) := by
  constructor
  · intro h
    have g := germMap h (fun x => (2:ℝ) • (split R x).2) (by fun_prop)
    simpa [splitPole,Thick.lateral,smul_inv_smul₀] using g
  · intro h
    have g := germMap (germPair (depthPlot v h) h)
      (fun p => (split R).symm (-p.1,(2:ℝ)⁻¹ • p.2)) (by fun_prop)
    exact germChange (Eventually.of_forall fun y => (split R).injective
      ((split R).apply_symm_apply _ |>.trans (splitPole R _).symm)) g

lemma outerPlot (p : s → CapDisk q) :
    Good z (raw ∘ p) ↔ Good z (fun y =>
      (radius (p y).2 • (p y).1.val,Thick.lateral (p y).2)) := by
  let v := fun y => (p y).2
  let u := fun y => (p y).1.val
  change Good z (fun y => (u y,(v y).val)) ↔ _
  rw [iffPair,iffPair]
  have radP (h : Good z (fun y => (v y).val)) : Good z (fun y => radius (v y)) :=
    germMap (depthPlot v h) (fun x => 2 - x) (by fun_prop)
  constructor
  · rintro ⟨hu,hv⟩
    exact ⟨germMap (germPair (radP hv) hu) (fun p => p.1 • p.2) (by fun_prop),
      germMap hv (fun x => (2:ℝ)⁻¹ • x) (by fun_prop)⟩
  · rintro ⟨hu,hv⟩
    have h : Good z (fun y => (v y).val) := by
      simpa [v,Thick.lateral,smul_inv_smul₀] using germMap hv (fun x => (2:ℝ) • x) (by fun_prop)
    have inv : Good z (fun y => (radius (v y))⁻¹) :=
      localMap (radP h) (isOpen_ne_fun continuous_id continuous_const) (pos _).ne'
        (show ContDiffOn ℝ ∞ (fun t : ℝ => t⁻¹) {t | t ≠ 0} from
          contDiffOn_id.inv fun _ h => h)
    refine ⟨?_,h⟩
    exact germChange (Eventually.of_forall fun y =>
      inv_smul_smul₀ (pos (v y)).ne' (u y)) (germMap (germPair inv hu)
        (fun p => p.1 • p.2) (by fun_prop))

variable (S : Replacement a B)
def old (p : CapDisk q) := S.keep (kept R p.1 p.2)
def new (p : CapDisk q) := S.insert (pole R p.2,diskModel p.1)

lemma oldPlot (x) : matchesAt (ambient raw) (charts B.smooth) (old R S) x := by
  intro m s p z _
  exact (outerPlot p).trans ((R.product.2 _ m s (fun y =>
    (radius (p y).2 • (p y).1.val,Thick.lateral (p y).2)) z rfl).trans
      (S.keepSmooth _ m s (fun y => kept R (p y).1 (p y).2) z rfl))

lemma newPlot (x) : matchesAt (ambient raw) (charts B.smooth) (new R S) x := by
  intro m s p z _
  refine Iff.trans ?_ (S.insertSmooth _ m s (fun y => (pole R (p y).2,diskModel (p y).1)) z rfl)
  change Good z (fun y => ((p y).1.val,(p y).2.val)) ↔
    Good z (fun y => ((pole R (p y).2).val,(p y).1.val))
  rw [iffPair,iffPair,polePlot]
  exact and_comm

lemma splitNorm (w : V q) : ‖w‖^2 = (split R w).1^2 + ‖(split R w).2‖^2 := by
  have h := WithLp.prod_norm_sq_eq_of_L2 (R.split w)
  rw [R.split.norm_map,Real.norm_eq_abs,sq_abs] at h
  exact h

lemma west (y : HandleData.Sphere q) (h : (split R y.val).1 < 0)
    (k : ‖(split R y.val).2‖ < 1/2) : ∃ z : D q, pole R z = y := by
  let z : D q := ⟨(2:ℝ) • (split R y.val).2,by
    rw [norm_smul]; norm_num; linarith⟩
  have hz : Thick.lateral z = (split R y.val).2 := inv_smul_smul₀ (by norm_num) _
  refine ⟨z,Subtype.ext ((split R).injective ?_)⟩
  rw [splitPole,hz]
  have sq := splitNorm R y.val
  rw [y.property] at sq
  have aux := (bounds z).2.2
  rw [hz] at aux
  exact Prod.ext (show -depth z = (split R y.val).1 by nlinarith [(bounds z).1]) rfl

lemma newRange (p : CapDisk q) (hp : raw p ∈ equator q) :
    ∀ᶠ y in 𝓝 (new R S p), y ∈ range S.insert → y ∈ range (new R S) := by
  apply near S.inserted (x := (pole R p.2,diskModel p.1))
  have hc : Continuous (fun w : Wall q 2 => split R w.1.val) := by fun_prop
  have h : (split R (pole R p.2).val).1 < 0 := by rw [splitPole]; exact neg_neg_of_pos (bounds _).1
  have k : ‖(split R (pole R p.2).val).2‖ < 1/2 := by
    rw [splitPole]
    change ‖(2:ℝ)⁻¹ • p.2.val‖ < 1/2
    rw [norm_smul]; norm_num
    linarith [show ‖p.2.val‖ ≤ 1/2 from hp.2]
  filter_upwards [hc.fst.continuousAt.eventually (gt_mem_nhds h),
    hc.snd.norm.continuousAt.eventually (gt_mem_nhds k)] with y hy hy'
  obtain ⟨z,hz⟩ := west R y.1 hy hy'
  exact ⟨(diskModel.symm y.2,z),by simp [new,hz]⟩

lemma oldHit (u : V 2) (v : V (q-1)) (hu : ‖u‖ < 2) (hv : ‖v‖ < 1/2)
    (h : R.chart (u,v) ∈ complement a) : ∃ p, outer R p = R.chart (u,v) := by
  let z : D q := ⟨(2:ℝ) • v,by rw [norm_smul]; norm_num;linarith⟩
  have hz : Thick.lateral z = v := inv_smul_smul₀ (by norm_num) _
  have le : ‖u‖ ≤ radius z := by
    by_contra! bad
    let w := (split R).symm (‖u‖-2,v)
    have hw : ‖w‖ < 1 := by
      have eq := splitNorm R w
      rw [show split R w = _ from (split R).apply_symm_apply (‖u‖-2,v)] at eq
      have aux := (bounds z).2.2
      rw [hz] at aux
      dsimp only at eq
      unfold radius at bad
      nlinarith [(bounds z).1]
    have hn := norm_pos_iff.mp ((pos z).trans bad)
    apply h
    refine ⟨(⟨unit u,unitNorm hn⟩,⟨w,hw.le⟩),hw,?_⟩
    rw [R.wallEq]
    change R.chart ((2 + (split R w).1) • unit u,(split R w).2) = _
    rw [show split R w = _ from (split R).apply_symm_apply (‖u‖-2,v)]
    simp [unit,smul_inv_smul₀ (norm_ne_zero_iff.mpr hn)]
  let x : Disk 2 := ⟨(radius z)⁻¹ • u,by
    rw [norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos (pos _),inv_mul_le_iff₀ (pos _),mul_one]
    exact le⟩
  refine ⟨(diskModel.symm x,z),?_⟩
  change R.chart (radius z • (radius z)⁻¹ • u,Thick.lateral z) = _
  rw [hz,smul_inv_smul₀ (pos z).ne']
lemma oldRange (p : CapDisk q) (hp : raw p ∈ equator q) :
    ∀ᶠ y in 𝓝 (old R S p), y ∈ range S.keep → y ∈ range (old R S) := by
  apply near S.kept (x := kept R p.1 p.2)
  let w := (radius p.2 • p.1.val,Thick.lateral p.2)
  have hw : ‖w.1‖ < 2 := by
    change ‖radius p.2 • p.1.val‖ < 2
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (pos _),show ‖p.1.val‖ = 1 from hp.1,mul_one]
    unfold radius;linarith [(bounds p.2).1]
  have hk : ‖w.2‖ < 1/2 := by
    change ‖(2:ℝ)⁻¹ • p.2.val‖ < 1/2
    rw [norm_smul]; norm_num
    linarith [show ‖p.2.val‖ ≤ 1/2 from hp.2]
  have ev : ∀ᶠ y in 𝓝 (R.chart w), y ∈ complement a → ∃ u, outer R u = y := by
    rw [← R.product.1.map_nhds_eq w,Filter.eventually_map]
    filter_upwards [continuous_fst.norm.continuousAt.eventually (gt_mem_nhds hw),
      continuous_snd.norm.continuousAt.eventually (gt_mem_nhds hk)] with y hy hy' h
    exact oldHit R _ _ hy hy' h
  have tv : Tendsto (Subtype.val : complement a → _) (𝓝 (kept R p.1 p.2)) (𝓝 (R.chart w)) :=
    continuous_subtype_val.tendsto _
  filter_upwards [tv.eventually ev] with y hy
  obtain ⟨u,hu⟩ := hy y.property
  exact ⟨u,congrArg S.keep (Subtype.ext hu)⟩

lemma oldChart :
    ∃ A : HalfChart B (range S.keep) q, ∀ y, A.put (raw y) = old R S y := by
  have h : Continuous (old R S) := S.kept.continuous.comp
    ((outerCont R).subtype_mk (fun y => (kept R y.1 y.2).property))
  exact chart raw rawEmb _ h
    (fun _ _ he => outerInj R (congrArg Subtype.val (S.kept.injective he))) (oldPlot R S)
    (fun x => ⟨(diskModel x.1).property,mem_range_self _⟩) rawSource (oldRange R S)

lemma newChart :
    ∃ A : HalfChart B (range S.insert) q, ∀ y, A.put (raw y) = new R S y := by
  have h : Continuous (new R S) := S.inserted.continuous.comp
    (((poleCont R).comp continuous_snd).prodMk (diskModel.continuous.comp continuous_fst))
  refine chart raw rawEmb _ h ?_ (newPlot R S)
    (fun x => ⟨(diskModel x.1).property,mem_range_self _⟩) rawSource (newRange R S)
  intro x y he
  have eq := S.inserted.injective he
  exact Prod.ext (diskModel.injective (congrArg Prod.snd eq)) (poleInj R (congrArg Prod.fst eq))

end Local

namespace Local
open Param
variable (S : Replacement a B)
abbrev Radii := {t : ℝ // 1/2 ≤ t ∧ t ≤ 1 ∧ 1-t ≤ S.width/2}
abbrev Patch := HandleData.Sphere 2 × D q × Radii S

def source (p : Patch S) : Change.E q := (p.2.2.val • p.1.val,p.2.1.val)

lemma rp (t : Radii S) : 0 < t.val := by linarith [t.property.1]

lemma sourceNorm (p : Patch S) : ‖(source S p).1‖ = p.2.2.val := by
  simp [source,norm_smul,Real.norm_eq_abs,abs_of_pos (rp S _),p.1.property]

lemma sourceUnit (p : Patch S) : unit (source S p).1 = p.1.val := by
  rw [unit,sourceNorm]
  exact inv_smul_smul₀ (rp S _).ne' _

lemma sourceEmb : IsEmbedding (source S) := by
  have : CompactSpace (HandleData.Sphere 2) := by
    apply isCompact_iff_compactSpace.mp
    simpa [Metric.sphere] using! isCompact_sphere (0 : V 2) 1
  let := compactD (q-1)
  have : CompactSpace (Radii S) := by
    apply isCompact_iff_compactSpace.mp
    have hc := (isCompact_Icc (a := (1:ℝ)/2) (b := 1)).inter_right
      (isClosed_le ((continuous_const (y := (1:ℝ))).sub continuous_id) (continuous_const (y := S.width/2)))
    simpa [Set.inter_def,Set.mem_Icc,and_assoc] using! hc
  have hc : Continuous (source S) := by unfold source; fun_prop
  apply (hc.isClosedEmbedding _).isEmbedding
  intro x y h
  refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext (congrArg Prod.snd h)) (Subtype.ext ?_))
  · rw [← sourceUnit S x,← sourceUnit S y,h]
  · rw [← sourceNorm S x,← sourceNorm S y,h]

lemma patchSource (x : Change.E q) (hx : x ∈ equator q) :
    ∀ᶠ y in 𝓝 x, y ∈ half q → y ∈ range (source S) := by
  have hn : 1/2 < ‖x.1‖ := by rw [hx.1]; norm_num
  have hw : 1- S.width/2 < ‖x.1‖ := by rw [hx.1]; linarith [S.pos]
  filter_upwards [continuous_fst.norm.continuousAt.eventually (lt_mem_nhds hn),
    continuous_fst.norm.continuousAt.eventually (lt_mem_nhds hw),
    continuous_snd.norm.continuousAt.eventually (gt_mem_nhds
      (by linarith [hx.2] : ‖x.2‖ < 1))] with y hy hy' hz h
  change 1/2 < ‖y.1‖ at hy
  change 1 - S.width/2 < ‖y.1‖ at hy'
  have he : y.1 ≠ 0 := norm_pos_iff.mp (by linarith)
  refine ⟨(⟨_,unitNorm he⟩,⟨y.2,le_of_lt hz⟩,⟨‖y.1‖,hy.le,h,by linarith⟩),?_⟩
  exact Prod.ext (smul_inv_smul₀ (norm_ne_zero_iff.mpr he) _) rfl

abbrev Domain := Rim 2 q × Ioo (-S.width) S.width

variable (ε : ℝ) (sign : ε = 1 ∨ ε = -1)
include sign
def seamPoint (p : Patch S) : Domain S :=
  ((p.1,pole R p.2.1),⟨ε * (1-p.2.2.val),by
    obtain ⟨_,hl,hr⟩ := p.2.2.property
    rcases sign with rfl|rfl <;> constructor <;> linarith [S.pos]⟩)


lemma mul (t : ℝ) : ε * (ε * t) = t := by rcases sign with rfl|rfl <;> ring

def target (p : Patch S) := S.seam (seamPoint R S ε sign p)

lemma targetCont : Continuous (target R S ε sign) := by
  have hc := poleCont R
  unfold target seamPoint
  exact S.product.1.continuous.comp ((continuous_fst.prodMk
    (hc.comp continuous_snd.fst)).prodMk (by fun_prop))

lemma targetInj : Function.Injective (target R S ε sign) := by
  intro p v h
  have he := S.product.1.injective h
  have ht := congrArg (fun y : Domain S => ε * y.2.val) he
  change ε * (ε * (1-p.2.2.val)) = ε * (ε * (1-v.2.2.val)) at ht
  rw [mul ε sign,mul ε sign] at ht
  exact Prod.ext (congrArg (fun y : Domain S => y.1.1) he) (Prod.ext
    (poleInj R (congrArg (fun y : Domain S => y.1.2) he)) (Subtype.ext (by linarith)))

lemma targetPlot (x : Patch S) :
    matchesAt (ambient (source S)) (charts B.smooth) (target R S ε sign) x := by
  intro m s p z _
  refine Iff.trans ?_ (S.product.2 _ m s (seamPoint R S ε sign ∘ p) z rfl)
  change Good z (fun y => ((p y).2.2.val • (p y).1.val,(p y).2.1.val)) ↔
    Good z (fun y => ((p y).1.val,(pole R (p y).2.1).val,ε * (1-(p y).2.2.val)))
  rw [iffPair,iffPair,iffPair,germPolar (fun y => (p y).1) (fun y => (p y).2.2.val)
    (fun _ => rp S _),polePlot]
  constructor
  · rintro ⟨⟨a,b⟩,c⟩
    exact ⟨a,c,germMap b (fun t => ε * (1-t)) (by fun_prop)⟩
  · rintro ⟨a,b,c⟩
    refine ⟨⟨a,?_⟩,b⟩
    simpa only [mul ε sign,sub_sub_cancel] using germMap c (fun t => 1 - ε * t) (by fun_prop)

lemma targetRange (U : Set B.X)
    (sides : ∀ v : Domain S, S.seam v ∈ U ↔ 0 ≤ ε * v.2.val)
    (p : Patch S) (hp : source S p ∈ equator q) :
    ∀ᶠ y in 𝓝 (target R S ε sign p), y ∈ U → y ∈ range (target R S ε sign) := by
  unfold target
  rw [← S.product.1.map_nhds_eq,Filter.eventually_map]
  let w := seamPoint R S ε sign p
  have hn : (split R w.1.2.val).1 < 0 := by
    change (split R (pole R p.2.1).val).1 < 0
    rw [splitPole]; exact neg_neg_of_pos (bounds _).1
  have hk : ‖(split R w.1.2.val).2‖ < 1/2 := by
    change ‖(split R (pole R p.2.1).val).2‖ < 1/2
    rw [splitPole]
    change ‖(2:ℝ)⁻¹ • p.2.1.val‖ < 1/2
    rw [norm_smul]; norm_num
    linarith [show ‖p.2.1.val‖ ≤ 1/2 from hp.2]
  have ht : ε * w.2.val < min (1/2) (S.width/2) := by
    change ε * (ε * (1 - p.2.2.val)) < _
    rw [mul ε sign,← sourceNorm S p,hp.1]
    exact lt_min (by norm_num) (by linarith [S.pos])
  have hc : Continuous (fun w : Domain S => split R w.1.2.val) := by fun_prop
  have hd : Continuous (fun w : Domain S => ε * w.2.val) := by fun_prop
  filter_upwards [hc.fst.continuousAt.eventually (gt_mem_nhds hn),
    hc.snd.norm.continuousAt.eventually (gt_mem_nhds hk),
    hd.continuousAt.eventually (gt_mem_nhds ht)] with y hy hy' h hyu
  obtain ⟨z,hz⟩ := west R y.1.2 hy hy'
  have h0 := (sides y).mp hyu
  change ε * y.2.val < min (1/2) (S.width/2) at h
  obtain ⟨h1,h2⟩ := lt_min_iff.mp h
  refine ⟨(y.1.1,z,⟨1 - ε * y.2.val,by constructor <;> [linarith;constructor <;> linarith]⟩),
    congrArg S.seam (Prod.ext (Prod.ext rfl hz) (Subtype.ext ?_))⟩
  change ε * (1 - (1 - ε * y.2.val)) = y.2.val
  rw [sub_sub_cancel,mul ε sign]

lemma targetChart (U : Set B.X)
    (sides : ∀ v : Domain S, S.seam v ∈ U ↔ 0 ≤ ε * v.2.val) :
    ∃ A : HalfChart B U q, ∀ p, A.put (source S p) = target R S ε sign p := by
  refine chart _ (sourceEmb S) _ (targetCont R S ε sign) (targetInj R S ε sign)
    (targetPlot R S ε sign) ?_ (patchSource S) (targetRange R S ε sign U sides)
  intro x
  constructor
  · change ‖(source S x).1‖ ≤ 1
    rw [sourceNorm]
    exact x.2.2.property.2.1
  · apply (sides _).mpr
    change 0 ≤ ε * (ε * (1-x.2.2.val))
    rw [mul ε sign]
    exact sub_nonneg.mpr x.2.2.property.2.1

omit sign
def valid (p : Band q) := ‖p.1.1‖ = 1 ∧ ‖p.2‖ ≤ 1 ∧ -p.1.2 ∈ Ioo (-S.width) S.width

def dom (p : Band q) (h : valid S p) : Domain S :=
  ((⟨p.1.1,h.1⟩,pole R ⟨p.2,h.2.1⟩),⟨-p.1.2,h.2.2⟩)

def band (p : Band q) : B.X := by
  classical
  exact if h : valid S p then S.seam (dom R S p h) else S.insert (r,⟨0,by simp⟩)

lemma bandEq (p : Band q) (h : valid S p) :
    band R S p = S.seam (dom R S p h) := by simp [band,h]

lemma bandPlot (p : s → Band q) (hc : ContinuousAt p z)
    (hu : ∀ᶠ y in 𝓝 z, ‖(p y).1.1‖ = 1)
    (ht : (p z).1.2 = 0) (hz : ‖(p z).2‖ ≤ 1/2) :
    Good z p ↔ charts B.smooth s (band R S ∘ p) z := by
  classical
  have h0 : -(p z).1.2 ∈ Ioo (-S.width) S.width := by
    rw [ht,neg_zero]; exact ⟨neg_lt_zero.mpr S.pos,S.pos⟩
  have ev : ∀ᶠ y in 𝓝 z, valid S (p y) := by
    filter_upwards [hu,hc.snd.norm.eventually (gt_mem_nhds
      (show ‖(p z).2‖ < 1 by linarith)),hc.fst.snd.neg.eventually
      (isOpen_Ioo.mem_nhds h0)] with y hy hy' hy''
    exact ⟨hy,le_of_lt hy',hy''⟩
  let d (y : s) := if h : valid S (p y) then dom R S (p y) h else dom R S (p z) ev.self_of_nhds
  let v (y : s) : D q := if h : valid S (p y) then ⟨(p y).2,h.2.1⟩ else zero q
  have e : band R S ∘ p =ᶠ[𝓝 z] S.seam ∘ d := by
    filter_upwards [ev] with y hy
    simp [band,d,hy]
  rw [DGlue.chartsCongr B.smooth e]
  refine Iff.trans ?_ (S.product.2 _ m s d z rfl)
  have eq : (fun y => ((d y).1.1.val,(d y).1.2.val,(d y).2.val)) =ᶠ[𝓝 z]
      fun y => ((p y).1.1,(pole R (v y)).val,-(p y).1.2) := by
    filter_upwards [ev] with y hy
    simp [d,v,dom,hy]
  have ev' : (fun y => (v y).val) =ᶠ[𝓝 z] fun y => (p y).2 := by
    filter_upwards [ev] with y hy
    simp [v,hy]
  refine Iff.trans ?_ (iffEq eq).symm
  change Good z (fun y => (((p y).1.1,(p y).1.2),(p y).2)) ↔ _
  simp only [iffPair,polePlot,iffEq ev']
  constructor
  · rintro ⟨⟨a,b⟩,c⟩
    exact ⟨a,c,germMap b (fun t => -t) (by fun_prop)⟩
  · rintro ⟨a,b,c⟩
    refine ⟨⟨a,?_⟩,b⟩
    simpa using germMap c (fun t => -t) (by fun_prop)

include sign in
lemma collarValue (j : Change.E q → Band q)
    (hj : ∀ y, j y = ((unit y.1,-(ε * (1 - ‖y.1‖))),y.2))
    (p : Patch S) :
    target R S ε sign p = band R S (j (source S p)) := by
  rw [hj,sourceNorm,sourceUnit]
  have hv : valid S ((p.1.val,-(ε * (1-p.2.2.val))),(source S p).2) := by
    refine ⟨p.1.property,p.2.1.property,?_⟩
    simp only [neg_neg]
    exact (seamPoint R S ε sign p).2.property
  rw [bandEq _ _ _ hv]
  exact congrArg S.seam (Prod.ext rfl (Subtype.ext (neg_neg _).symm))

include sign in
lemma align (U : Set B.X)
    (sides : ∀ v : Domain S, S.seam v ∈ U ↔ 0 ≤ ε * v.2.val)
    (j : Change.E q → Band q)
    (hj : ∀ y, j y = ((unit y.1,-(ε * (1 - ‖y.1‖))),y.2))
    (u : CapDisk q → B.X)
    (h : ∃ A : HalfChart B U q, ∀ y, A.put (raw y) = u y)
    (center : ∀ p, ‖(p : CapDisk q).1.val‖ = 1 → u p = new R S p) :
    Nonempty (Alignment u (band R S ∘ j)) := by
  obtain ⟨A,hA⟩ := h
  obtain ⟨C,hC⟩ := targetChart R S ε sign U sides
  refine ⟨⟨U,A,C,hA,?_,?_⟩⟩
  · intro x hx
    filter_upwards [patchSource S _ hx] with y hy he
    obtain ⟨p,rfl⟩ := hy he
    exact (hC _).trans (collarValue R S ε sign j hj p)
  · intro x hx
    filter_upwards [patchSource S _ hx] with y hy he
    obtain ⟨p,rfl⟩ := hy he.le
    rw [sourceNorm] at he
    rw [hC]
    have eq : source S p = raw (diskModel.symm (SHemisphere.edge p.1),p.2.1) := by
      unfold source; rw [he,one_smul]; rfl
    rw [eq,hA,center (diskModel.symm (SHemisphere.edge p.1),p.2.1) p.1.property]
    have ht : (seamPoint R S ε sign p).2.val = 0 := by
      change ε * (1-p.2.2.val) = 0
      rw [he,sub_self,mul_zero]
    exact (S.center _ ht).symm

lemma oldNew (p : CapDisk q) (h : ‖p.1.val‖ = 1) : old R S p = new R S p := by
  exact (S.meet _ _).mpr ⟨(⟨p.1.val,h⟩,pole R p.2),outerRim R p.1 h p.2,rfl⟩

lemma compatible {J : PairedLowerSpec.Double} (t : C(CylinderDisk q,B.X))
    (ho : ∀ x z, t (J.outside x,z) = S.keep (kept R x z))
    (hi : ∀ x z, t (J.inside x,z) = S.insert (pole R z,diskModel x)) :
    Nonempty (Compatible t J (band R S)) := by
  have hl : ⇑t ∘ liftSide J.outside = old R S := funext fun p => ho _ _
  have hr : ⇑t ∘ liftSide J.inside = new R S := funext fun p => hi _ _
  obtain ⟨l⟩ := align R S 1 (Or.inl rfl) (range S.keep)
    (fun v => by rw [one_mul]; exact (S.sides v).1) lower
    (fun y => by unfold lower; rw [one_mul,neg_sub]) _ (oldChart R S) (oldNew R S)
  obtain ⟨r⟩ := align R S (-1) (Or.inr rfl) (range S.insert)
    (fun v => by rw [neg_one_mul,neg_nonneg]; exact (S.sides v).2) upper
    (fun y => by unfold upper; rw [neg_one_mul,neg_neg]) _ (newChart R S) (fun _ _ => rfl)
  refine ⟨⟨?_,?_,?_,?_,fun p z => bandPlot R S p⟩⟩
  · rw [hl]; exact oldPlot R S
  · rw [hr]; exact newPlot R S
  · rw [hl]; exact l
  · rw [hr]; exact r

end Local

theorem single : Single := by
  intro d q hd hq L B a r e R S J c t emb ho hi
  obtain ⟨H⟩ := Local.compatible R S t ho hi
  exact Param.finish c H emb

/-- Disjoint framed meridians with the two specified disk parametrizations
and a homotopy from each double to the corresponding smooth core. -/
theorem construct : statement := reduction single

end IndexGeometry.TOP08.LowerFramedMeridians
end
