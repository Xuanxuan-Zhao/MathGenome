import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Banach
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.BundleTransport
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FixedZeroTrace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.NormalBundles
import Mathlib.Analysis.Calculus.TangentCone.Prod

open JointTopology JointTopology.Bundles
noncomputable section
open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open P202.Cellular Set Filter
open scoped Topology ContDiff Manifold Classical
namespace IndexGeometry.TOP08.FixedZeroTrace
open NormalSpec NormalMapSpec FixedZeroSpec
set_option maxHeartbeats 1500000
variable {X : TopCat.{0}} {n : ℕ} {A : Oriented X} {D : Stage n A}

/-- The closed slab determines the entire differential, even at its faces. -/
lemma product_derivative {L : Model D (Ambient (dim D))} {K : Model D (V (dim D))}
    {i t : Time} {a : ℝ} {x : V (dim D)} (ht : |t.val - i.val| < a)
    (hu : (t.val,x) ∈ L.U) (hk : x ∈ K.U)
    (e : V K.m →ₗ[ℝ] V L.m)
    (h : ∀ r : Time, |r.val - i.val| < a → ∀ y, (r.val,y) ∈ L.U →
      L.s (r.val,y) = e (K.s y)) (v : Ambient (dim D)) :
    fderiv ℝ L.s (t.val,x) v = e (fderiv ℝ K.s x v.2) := by
  let C := Icc (0:ℝ) 1 ×ˢ (univ : Set (V (dim D)))
  have hm : (t.val,x) ∈ C := ⟨t.property,mem_univ _⟩
  have hd : UniqueDiffWithinAt ℝ C (t.val,x) :=
    ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ) _ hm
  have he : L.s =ᶠ[𝓝[C] (t.val,x)] e.toContinuousLinearMap ∘ K.s ∘ Prod.snd := by
    have ho : IsOpen {z : Ambient (dim D) | |z.1 - i.val| < a} :=
      isOpen_lt (by fun_prop) continuous_const
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (L.op.mem_nhds hu),
      mem_nhdsWithin_of_mem_nhds (ho.mem_nhds (show (t.val,x) ∈ _ from ht))] with z hz hU hlt
    exact h ⟨z.1,hz.1⟩ hlt z.2 hU
  have dk := ((K.smooth.contDiffAt (K.op.mem_nhds hk)).differentiableAt
    (by simp)).hasFDerivAt
  have dl := ((L.smooth.contDiffAt (L.op.mem_nhds hu)).differentiableAt
    (by simp)).hasFDerivAt
  have dc := HasFDerivAt.comp (t.val,x) (f := K.s ∘ Prod.snd) e.toContinuousLinearMap.hasFDerivAt
    (HasFDerivAt.comp (t.val,x) (f := Prod.snd) dk hasFDerivAt_snd)
  have dw := dc.hasFDerivWithinAt.congr_of_eventuallyEq he (he.eq_of_nhdsWithin hm)
  rw [← dl.hasFDerivWithinAt.fderivWithin hd, dw.fderivWithin hd]
  rfl

lemma zero_iff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Model D E} {u : E} {y : Y D} (h : Presents L u y) :
    Hit D y ↔ u ∈ L.U ∧ L.s u = 0 := by
  refine ⟨fun hy => ⟨h.1 hy,?_⟩,?_⟩
  · let b := B D
    let i := h.1 hy
    obtain ⟨p,hp,hv,he⟩ := h.2 i
    obtain ⟨x,q,hq,eq⟩ := hy
    let test : Y D → Prop := Quot.lift (fun z : Thom.Augmented b D.g => Sum.inl p = z)
      (fun a c r => by
        have hn : ¬Thom.atInfinity b D.g (Sum.inl p) := hp.ne
        exact propext ⟨fun e => (hn (e.symm ▸ r.1)).elim,fun e => (hn (e.symm ▸ r.2)).elim⟩)
    have hpq : test (Thom.mk b D.g p) := rfl
    rw [he,← eq] at hpq
    have ep : p = q := Sum.inl.inj (show (Sum.inl p : Thom.Augmented b D.g) = Sum.inl q from hpq)
    have ez : (B D).point (L.base ⟨u,i⟩) (L.decode ⟨u,i⟩ (L.s u)) = (B D).point x 0 :=
      hv.symm.trans ((congrArg Subtype.val ep).trans hq)
    have ex := congrArg (B D).proj ez
    change L.base ⟨u,i⟩ = x at ex
    have hd : L.decode ⟨u,i⟩ (L.s u) = 0 := by
      have aux (z w : X) (v : (B D).Fiber z) (hzw : z = w)
          (heq : (B D).point z v = (B D).point w 0) : v = 0 := by
        subst w
        exact eq_of_heq (congr_arg_heq (B D).vector heq)
      exact aux _ _ _ ex ez
    exact (L.section_mem u i).symm.trans ((L.kernel ⟨u,i⟩ _).mp hd)
  · rintro ⟨i,hs⟩
    obtain ⟨p,_,hv,he⟩ := h.2 i
    rw [hs,map_zero] at hv
    exact ⟨_,p,hv,he⟩

lemma resize_pair {d e : ℕ} (h : d = e) (v w : V d) :
    Frames.pairing (resize h v) (resize h w) = Frames.pairing v w := by
  subst e
  rfl

lemma resize_add {d e : ℕ} (h : d = e) (v w : V d) :
    resize h (v+w) = resize h v + resize h w := rfl

lemma resize_onto {d e : ℕ} (h : d = e) : Function.Surjective (resize h) := by
  subst e
  exact fun v => ⟨v,rfl⟩

variable {f : Map D} {R : FixedClosed n A}

lemma end_orthogonal (F : Regular f R) (x : R.val.M)
    (v : normal R.val.M R.val.b.emb x) (y : V (dim D))
    (hy : fderiv ℝ F.L.s (resize F.spatial (R.val.b.emb x)) y = 0) :
    Frames.pairing y (resize F.spatial v.val) = 0 := by
  let _ := R.val.compact
  obtain ⟨E,hE⟩ := ((NormalBundles.ambient R.val.M).2 _ _ R.val.b.regular).2 x
  obtain ⟨z,rfl⟩ := resize_onto F.spatial y
  obtain ⟨⟨a,b⟩,rfl⟩ := E.surjective z
  rw [hE,resize_add,map_add] at hy
  obtain ⟨hu,_,_,mark⟩ := F.marking x
  have der : fderiv ℝ F.L.s (resize F.spatial (R.val.b.emb x))
      (resize F.spatial (derivative R.val.M R.val.b.emb x a)) = 0 := by
    let l : V R.val.b.ambient →ₗ[ℝ] V (dim D) :=
      ⟨⟨resize F.spatial,resize_add F.spatial⟩,fun _ _ => rfl⟩
    have hd := (F.L.smooth.contDiffAt (F.L.op.mem_nhds hu)).differentiableAt (by simp)
    have hm := hd.mdifferentiableAt
    have hl := (l.toContinuousLinearMap.differentiableAt (x := R.val.b.emb x)).mdifferentiableAt
    have hj := (R.val.b.regular.1 x).mdifferentiableAt (by simp)
    have hc := mfderiv_comp x hm (hl.comp x hj)
    have hz : F.L.s ∘ l.toContinuousLinearMap ∘ R.val.b.emb = fun _ => 0 :=
      funext fun w => (F.marking w).choose_spec.1
    rw [hz,mfderiv_const,mfderiv_comp x hl hj,mfderiv_eq_fderiv,mfderiv_eq_fderiv,
      ContinuousLinearMap.fderiv] at hc
    exact (congrArg (fun m => m a) hc).symm
  rw [der,zero_add] at hy
  have hb := mark b
  have h0 := mark 0
  rw [hy] at hb
  have rz : resize F.spatial (0 : normal R.val.M R.val.b.emb x).val = 0 := rfl
  rw [rz,map_zero] at h0
  have eb := (R.val.b.iso x).injective (eq_of_heq (hb.symm.trans h0))
  rw [hE,eb,Submodule.coe_zero,add_zero,resize_pair]
  exact v.property _ ⟨a,rfl⟩

def identityTransport (A : Oriented X) (j : ℕ) : StableIso A A := by
  let W := stabilized A j
  let f : W.Hom W := ⟨fun _ => LinearMap.id, by
    have h : (fun p : W.Total => W.point (W.proj p) (W.vector p)) = id := by
      funext ⟨k,⟨⟨x,hx⟩,v⟩⟩
      subst k
      rfl
    change Continuous (fun p : W.Total => W.point (W.proj p) (W.vector p))
    rw [h]
    exact continuous_id⟩
  let b : W.Iso W := ⟨f,f,fun _ _ => rfl,fun _ _ => rfl⟩
  refine ⟨j,j,b,fun x => ⟨rfl,?_⟩⟩
  dsimp only
  have he : Transport.fiberIso b x = LinearEquiv.refl ℝ _ := by ext; rfl
  rw [he]
  have hmap : (blockFrame A j x).map (LinearEquiv.refl ℝ (W.Fiber x)) = blockFrame A j x := by ext; rfl
  have hre : (blockFrame A j x).reindex (Equiv.refl _) = blockFrame A j x := by ext; simp
  rw [hmap]
  simp only [finCongr_refl, Equiv.trans_refl, Equiv.self_trans_symm]
  erw [hre]
  erw [Module.Basis.toMatrix_self]
  simp [polarity]

lemma append_empty {d e : ℕ} (h : d = e) (v : V d) (c : V 0) :
    resize (show d+0 = e from h) (Fin.append v c) = resize h v := by
  subst e
  funext i
  exact Fin.append_left (n := 0) v c i

variable (L : Model D (Ambient (dim D)))

def locus : Set (Ambient (dim D)) :=
  {z | z.1 ∈ Icc (0:ℝ) 1 ∧ z ∈ L.U ∧ L.s z = 0}

def incl : C(locus L,L.U) :=
  ⟨fun w => ⟨w.val,w.property.2.1⟩,continuous_subtype_val.subtype_mk _⟩

def label := L.base.comp (incl L)

def tangent (w : locus L) := LinearMap.ker (fderiv ℝ L.s w.val).toLinearMap

structure Geometry where
  patch : ∀ w : locus L, Patch (locus L) w.val (n+1)
    (if w.val.1 = 0 ∨ w.val.1 = 1 then 1 else 0) (tangent L w)
  lift : ∀ w : locus L, (B D).Fiber (label L w) →ₗ[ℝ] Ambient (dim D)
  right : ∀ w z, L.decode (incl L w) (fderiv ℝ L.s w.val (lift w z)) = z
  normal : ∀ w v, v ∈ LinearMap.range (lift w) ↔ ∀ a ∈ tangent L w, dot a v = 0
  continuous : Continuous (fun p : ((B D).pullback (label L)).Total =>
    let C := (B D).pullback (label L)
    lift (C.proj p) (C.vector p))

def build (H : Geometry L) (hc : IsCompact (locus L)) : NormalMapSpec.Trace n A where
  d := dim D
  j := D.j
  size x := by simp [dim,D.rank x,Stage.j,stageExtra,show Nonempty X from ⟨x⟩]
  evenRank x := by simpa [D.rank x,Stage.j,stageExtra,show Nonempty X from ⟨x⟩] using D.even
  emptyStage h := by simp [dim,Stage.j,stageExtra,not_nonempty_iff.mpr h,D.even]
  W := locus L
  compact := hc
  slab w := w.property.1
  side := ∅
  closedSide := isClosed_empty
  tangent := tangent L
  smooth w := by simpa using H.patch w
  label := label L
  lift := H.lift
  injective w := Function.LeftInverse.injective (g := fun v =>
    L.decode (incl L w) (fderiv ℝ L.s w.val v)) (H.right w)
  normal := H.normal
  continuous := H.continuous

variable {L} {J : C(Time × S D,Y D)}

lemma hit_locus (hp : ∀ (t : Time) (x : V (dim D)), Presents L (t.val,x) (J (t,x)))
    (t : Time) (x : V (dim D)) : Hit D (J (t,x)) ↔ (t.val,x) ∈ locus L := by
  rw [zero_iff (hp t x)]
  exact ⟨fun h => ⟨t.property,h⟩,fun h => h.2⟩

lemma compact_locus (hp : ∀ (t : Time) (x : V (dim D)), Presents L (t.val,x) (J (t,x)))
    (hc : IsCompact ((fun p : Time × V (dim D) => (p.1.val,p.2)) ''
      {p | Hit D (J (p.1,p.2))})) : IsCompact (locus L) := by
  convert hc using 1
  ext z
  constructor
  · intro h
    exact ⟨(⟨z.1,h.1⟩,z.2),(hit_locus hp _ _).mpr h,rfl⟩
  · rintro ⟨⟨t,x⟩,h,rfl⟩
    exact (hit_locus hp t x).mp h

lemma realizes_build (H : Geometry L) (hc : IsCompact (locus L))
    (hp : ∀ (t : Time) (x : V (dim D)), Presents L (t.val,x) (J (t,x))) :
    Realizes L J (build L H hc) := by
  refine ⟨rfl,rfl,fun t x => ⟨hp t x,?_⟩,fun w =>
    ⟨w.property.2.1,w.property.2.2,rfl,fun _ => Iff.rfl,fun z => heq_of_eq (H.right w z)⟩⟩
  rw [hit_locus hp]
  constructor
  · exact fun h => ⟨⟨_,h⟩,rfl,rfl⟩
  · rintro ⟨w,ht,hx⟩
    exact (show w.val = (t.val,x) from Prod.ext ht hx) ▸
      (show w.val ∈ locus L from w.property)

lemma collar_mark (H : Geometry L) (F : Regular f R) {a : ℝ} {i t : Time}
    (prod : ProductModel L F.L i a) (ht : |t.val - i.val| < a) (x : R.val.M)
    (hw : (t.val,resize F.spatial (R.val.b.emb x)) ∈ locus L) :
    let w : locus L := ⟨_,hw⟩
    label L w = R.val.f x ∧ ∀ v : normal R.val.M R.val.b.emb x,
      ∃ z, HEq z (R.val.b.iso x v) ∧ H.lift w z = (0,resize F.spatial v.val) := by
  let y := resize F.spatial (R.val.b.emb x)
  let w : locus L := ⟨(t.val,y),hw⟩
  obtain ⟨e,p,pe,h⟩ := prod
  obtain ⟨k,_,hb,hdec⟩ := h t ht y hw.2.1
  obtain ⟨_,_,hb',mark⟩ := F.marking x
  have hd (v : Ambient (dim D)) :
      fderiv ℝ L.s w.val v = e (fderiv ℝ F.L.s y v.2) :=
    product_derivative ht hw.2.1 k e
      (fun r hr z hz => (h r hr z hz).choose_spec.1) v
  refine ⟨hb.trans hb',fun v => ?_⟩
  let b : Ambient (dim D) := (0,resize F.spatial v.val)
  have hn : b ∈ LinearMap.range (H.lift w) := by
    apply (H.normal w b).mpr
    intro u hu
    change fderiv ℝ L.s w.val u = 0 at hu
    rw [hd] at hu
    have hy := pe.injective (hu.trans (map_zero e).symm)
    change u.1 * 0 + Frames.pairing u.2 (resize F.spatial v.val) = 0
    rw [mul_zero,zero_add,end_orthogonal F x v _ hy]
  obtain ⟨z,hz⟩ := hn
  refine ⟨z,?_,hz⟩
  have er := H.right w z
  rw [hz,hd] at er
  have eq := (hdec (e (fderiv ℝ F.L.s y b.2))).2
  rw [pe _] at eq
  exact (heq_of_eq er.symm).trans (eq.trans (mark v))

lemma block_resize {j k : ℕ} (h : j = k) (x : X) (v : A.bundle.Fiber x)
    (a : V j) : HEq (block A j x (v,a)) (block A k x (v,resize h a)) := by
  subst k
  rfl

def endCollar (H : Geometry L) (hc : IsCompact (locus L)) (F : Regular f R)
    {a : ℝ} (ha : 0 < a) (i : Time)
    (prod : ProductModel L F.L i a)
    (hp : ∀ (t : Time) (x : V (dim D)), Presents L (t.val,x) (J (t,x)))
    (endEq : ∀ t : Time, |t.val - i.val| < a → ∀ x, J (t,x) = f.val x) :
    NormalMapSpec.Collar (build L H hc) R.val i.val where
  transport := identityTransport A D.j
  pad := 0
  evenPad := ⟨0,rfl⟩
  sourceStage := rfl
  endStage := F.stage
  spatial := F.spatial
  width := min a (1/4)
  small := ⟨lt_min ha (by norm_num),lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
  full w hw := by
    let t : Time := ⟨w.val.1,w.property.1⟩
    have hit := (hit_locus hp t w.val.2).mpr w.property
    erw [endEq t (lt_of_lt_of_le hw (min_le_left _ _)),F.locus] at hit
    obtain ⟨x,hx⟩ := hit
    exact ⟨x,hx.symm.trans (append_empty F.spatial _ _).symm⟩
  product r hr ht x := by
    let t : Time := ⟨r,hr⟩
    have hi : |t.val - i.val| < a := lt_of_lt_of_le ht (min_le_left _ _)
    have hw : (t.val,resize F.spatial (R.val.b.emb x)) ∈ locus L := by
      rw [← hit_locus hp,endEq t hi,F.locus]
      exact ⟨x,rfl⟩
    obtain ⟨hb,hm⟩ := collar_mark H F prod hi x hw
    refine ⟨⟨_,hw⟩,Prod.ext rfl (append_empty F.spatial _ _).symm,hb,?_,?_⟩
    · rw [R.property]
      exact Iff.rfl
    intro v a c
    obtain ⟨z,hz,eq⟩ := hm ((R.val.b.iso x).symm (block A _ _ (v,a)))
    rw [LinearEquiv.apply_symm_apply] at hz
    refine ⟨z,?_,?_⟩
    · change HEq z (block A D.j (R.val.f x) (v,resize F.stage (Fin.append a c)))
      rw [append_empty F.stage]
      exact hz.trans (block_resize F.stage _ v a)
    · exact eq.trans (Prod.ext rfl (append_empty F.spatial _ c).symm)

theorem assemble {g : Map D} {Q : FixedClosed n A} (F : Regular f R) (G : Regular g Q)
    {a : ℝ} (ends : Ends J f g a) (ha : 0 < a)
    (hp : ∀ (t : Time) (x : V (dim D)), Presents L (t.val,x) (J (t,x)))
    (p0 : ProductModel L F.L 0 a) (p1 : ProductModel L G.L 1 a)
    (hc : IsCompact (locus L)) (H : Geometry L) :
    ∃ w : FixedBordism R.val Q.val, w.T.side = ∅ ∧ Realizes L J w.T := by
  have h0 : ∀ t : Time, |t.val - (0 : Time).val| < a → ∀ x, J (t,x) = f.val x := by
    intro t ht x
    exact (ends t x).1 (by simpa [abs_of_nonneg t.property.1] using ht)
  have h1 : ∀ t : Time, |t.val - (1 : Time).val| < a → ∀ x, J (t,x) = g.val x := by
    intro t ht x
    apply (ends t x).2
    change |t.val - 1| < a at ht
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr t.property.2)] at ht
    exact ht
  exact ⟨⟨⟨build L H hc,endCollar H hc F ha 0 p0 hp h0,endCollar H hc G ha 1 p1 hp h1⟩,
    ⟨rfl,fun _ _ => HEq.rfl⟩,⟨rfl,fun _ _ => HEq.rfl⟩⟩,rfl,realizes_build H hc hp⟩

def vertical (w : locus L) : Ambient (dim D) →ₗ[ℝ] (B D).Fiber (label L w) :=
  (L.decode (incl L w)).comp (fderiv ℝ L.s w.val).toLinearMap

lemma vertical_properties (w : locus L) :
    Function.Surjective (vertical w) ∧ LinearMap.ker (vertical w) = tangent L w := by
  have hr := L.transverse w.val w.property.2.1 w.property.2.2
  constructor
  · intro z
    obtain ⟨v,rfl⟩ := L.onto (incl L w) z
    obtain ⟨u,hu⟩ := (show L.P w.val v ∈ range (fderiv ℝ L.s w.val) from hr.symm ▸ mem_range_self v)
    refine ⟨u,?_⟩
    change L.decode (incl L w) (fderiv ℝ L.s w.val u) = _
    rw [hu,← sub_eq_zero,← map_sub,L.kernel]
    change L.P w.val (L.P w.val v - v) = 0
    rw [map_sub,L.idem _ w.property.2.1,sub_self]
  · ext v
    change L.decode (incl L w) (fderiv ℝ L.s w.val v) = 0 ↔ fderiv ℝ L.s w.val v = 0
    obtain ⟨u,hu⟩ := (show fderiv ℝ L.s w.val v ∈ range (L.P w.val) from hr ▸ mem_range_self v)
    rw [L.kernel,← hu]
    exact iff_of_eq (congrArg (· = 0) (L.idem _ w.property.2.1 u))

open scoped InnerProductSpace

def euclid (d : ℕ) : Ambient d ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (d+1)) :=
  (Fin.consLinearEquiv ℝ (fun _ : Fin (d+1) => ℝ)).trans (WithLp.linearEquiv 2 ℝ _).symm

lemma dot_inner {d : ℕ} (v w : Ambient d) :
    dot v w = ⟪euclid d v,euclid d w⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change dot v w = (Fin.cons w.1 w.2 : V (d+1)) ⬝ᵥ star (Fin.cons v.1 v.2 : V (d+1))
  simp [dot,Frames.pairing,dotProduct,Fin.sum_univ_succ,mul_comm]

lemma orthogonal_inverse {d : ℕ} {Z : Type} [AddCommGroup Z] [Module ℝ Z]
    (q : Ambient d →ₗ[ℝ] Z) (hs : Function.Surjective q) :
    ∃ l : Z →ₗ[ℝ] Ambient d, (∀ z, q (l z) = z) ∧
      ∀ v, v ∈ LinearMap.range l ↔ ∀ u ∈ LinearMap.ker q, dot u v = 0 := by
  let e := euclid d
  let f := q.comp e.symm.toLinearMap
  let K := LinearMap.ker f
  let g := f.domRestrict Kᗮ
  have hg : Function.Bijective g := by
    constructor
    · apply (injective_iff_map_eq_zero g).mpr
      intro v hv
      exact Subtype.ext (inner_self_eq_zero.mp (K.inner_right_of_mem_orthogonal hv v.property))
    · intro z
      obtain ⟨x,rfl⟩ := hs z
      refine ⟨⟨e x - K.starProjection (e x),K.sub_starProjection_mem_orthogonal _⟩,?_⟩
      change f (e x - K.starProjection (e x)) = q x
      have h0 : f (K.starProjection (e x)) = 0 := K.starProjection_apply_mem _
      rw [map_sub,h0,sub_zero]
      exact congrArg q (e.symm_apply_apply x)
  let b := LinearEquiv.ofBijective g hg
  refine ⟨e.symm.toLinearMap.comp (Kᗮ.subtype.comp b.symm.toLinearMap),
    fun z => b.apply_symm_apply z,fun v => ?_⟩
  constructor
  · rintro ⟨z,rfl⟩ u hu
    rw [dot_inner]
    change ⟪e u,e (e.symm (b.symm z).val)⟫_ℝ = 0
    rw [e.apply_symm_apply]
    apply K.inner_right_of_mem_orthogonal _ (b.symm z).property
    change q (e.symm (e u)) = 0
    rw [e.symm_apply_apply]
    exact hu
  · intro hv
    have hm : e v ∈ Kᗮ := by
      apply (K.mem_orthogonal _).mpr
      intro u hu
      have h := hv (e.symm u) hu
      rw [dot_inner] at h
      exact (congrArg (fun a => ⟪a,e v⟫_ℝ) (e.apply_symm_apply u)).symm.trans h
    refine ⟨b ⟨e v,hm⟩,?_⟩
    change e.symm (b.symm (b ⟨e v,hm⟩)).val = v
    rw [b.symm_apply_apply]
    exact e.symm_apply_apply _

section Inversion
open ContinuousLinearMap
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

lemma gram_unit (q : E →L[ℝ] F) (hs : Function.Surjective q) :
    IsUnit (q.comp (adjoint q)) := by
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  suffices h : Function.Injective (q.comp (adjoint q)).toLinearMap from
    ⟨h,LinearMap.injective_iff_surjective.mp h⟩
  apply LinearMap.ker_eq_bot.mp
  change (q.comp (adjoint q)).ker = ⊥
  rw [ker_self_comp_adjoint,← orthogonal_range,LinearMap.range_eq_top.mpr hs]
  simp

lemma minimum_formula (q : E →L[ℝ] F) (hs : Function.Surjective q) (v : E) (z : F)
    (hv : q v = z) (hn : ∀ u, q u = 0 → ⟪u,v⟫_ℝ = 0) :
    v = adjoint q (Ring.inverse (q.comp (adjoint q)) z) := by
  let r := q.comp (adjoint q)
  let y := Ring.inverse r z
  have h : q (v - adjoint q y) = 0 := by
    rw [map_sub,hv]
    exact sub_eq_zero.mpr (congrArg (fun g : F →L[ℝ] F => g z)
      (Ring.mul_inverse_cancel r (gram_unit q hs))).symm
  apply sub_eq_zero.mp
  rw [← inner_self_eq_zero (𝕜 := ℝ)]
  change ⟪v - adjoint q y,v - adjoint q y⟫_ℝ = 0
  rw [inner_sub_right,hn _ h,adjoint_inner_right,h,inner_zero_left,sub_zero]

lemma continuous_minimum {Y : Type} [TopologicalSpace Y] {p : Y}
    (q : Y → E →L[ℝ] F) (z : Y → F) (v : Y → E)
    (hq : ContinuousAt q p) (hz : ContinuousAt z p)
    (h : ∀ᶠ y in 𝓝 p, Function.Surjective (q y) ∧ q y (v y) = z y ∧
      ∀ u, q y u = 0 → ⟪u,v y⟫_ℝ = 0) : ContinuousAt v p := by
  have ha : ContinuousAt (fun y => adjoint (q y)) p :=
    adjoint.continuous.continuousAt.comp hq
  have hr := hq.clm_comp ha
  obtain ⟨b,hb⟩ := gram_unit (q p) h.self_of_nhds.1
  have hi := NormedRing.inverse_continuousAt b
  rw [hb] at hi
  apply (ha.clm_apply ((hi.comp (f := fun y => (q y).comp (adjoint (q y))) hr).clm_apply hz)).congr
  filter_upwards [h] with y hy
  exact (minimum_formula _ hy.1 _ _ hy.2.1 hy.2.2).symm
end Inversion

open Bundle
/-- Work on each rank stratum in a fixed local frame. The Gram inverse
formula gives continuity of the unique normal preimage in this frame. -/
lemma bundle_minimum {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    {d : ℕ} (W : PlaneBundle ℝ Z) (x : C(Y,Z))
    (q : ∀ y, Ambient d →ₗ[ℝ] W.Fiber (x y)) (z : ∀ y, W.Fiber (x y))
    (v : Y → Ambient d)
    (hq : ∀ u, Continuous fun y => W.point (x y) (q y u))
    (hz : Continuous fun y => W.point (x y) (z y))
    (hs : ∀ y, Function.Surjective (q y)) (hr : ∀ y, q y (v y) = z y)
    (hn : ∀ y u, q y u = 0 → dot u (v y) = 0) : Continuous v := by
  apply Transport.local_rank (W.rank.comp x)
  intro n
  let T := Level (W.rank.comp x) n
  let b : T → Level W.rank n := fun t => ⟨x t.val,t.property⟩
  let D := W.part n
  have cb : Continuous b := (x.continuous.comp continuous_subtype_val).subtype_mk _
  apply continuous_iff_continuousAt.mpr
  intro p
  let e := trivializationAt D.F D.E (b p)
  have hp : b p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  let l : D.F ≃L[ℝ] EuclideanSpace ℝ (Fin D.rank) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin]; rfl)
  let c (t : T) := ((Transport.atLevel W n (b t)).trans
    (if h : b t ∈ e.baseSet then e.linearEquivAt ℝ (b t) h
      else (VectorBundle.continuousLinearEquivAt ℝ D.F D.E (b t)).toLinearEquiv)).trans
        l.toLinearEquiv
  have hc (f : ∀ y, W.Fiber (x y)) (hf : Continuous fun y => W.point (x y) (f y)) :
      ContinuousAt (fun t : T => c t (f t.val)) p := by
    have h := (Transport.level_cont W n b (fun t => f t.val)).mp
      (hf.comp continuous_subtype_val)
    have h' := (e.continuousAt (e.mem_source.mpr hp)).comp (x := p) h.continuousAt
    apply (l.continuous.continuousAt.comp h'.snd).congr
    filter_upwards [cb.continuousAt (e.open_baseSet.mem_nhds hp)] with t ht
    dsimp only [c]
    rw [dif_pos (show b t ∈ e.baseSet from ht)]
    rfl
  let a := euclid d
  let Q (t : T) := ((c t).toLinearMap.comp
    ((q t.val).comp a.symm.toLinearMap)).toContinuousLinearMap
  have hQ : ContinuousAt Q p := continuousAt_clm_apply.mpr fun u => hc _ (hq (a.symm u))
  have hv : ContinuousAt (fun t : T => a (v t.val)) p := by
    apply continuous_minimum Q (fun t => c t (z t.val)) _ hQ (hc z hz)
    filter_upwards with t
    refine ⟨(c t).surjective.comp ((hs t.val).comp a.symm.surjective),?_,?_⟩
    · change c t (q t.val (a.symm (a (v t.val)))) = _
      rw [a.symm_apply_apply,hr]
    · intro u hu
      have he := (c t).injective (hu.trans (map_zero (c t)).symm)
      have h := hn t.val (a.symm u) he
      rw [dot_inner] at h
      change ⟪a (a.symm u),a (v t.val)⟫_ℝ = 0 at h
      rwa [a.apply_symm_apply] at h
  apply a.toContinuousLinearEquiv.toHomeomorph.isInducing.continuousAt_iff.mpr
  exact hv

def Patches (L : Model D (Ambient (dim D))) : Prop :=
  ∀ w : locus L, Patch (locus L) w.val (n+1)
    (if w.val.1 = 0 ∨ w.val.1 = 1 then 1 else 0) (tangent L w)

theorem geometry (patch : Patches L) : Nonempty (Geometry L) := by
  choose l hr hn using fun w : locus L => orthogonal_inverse (vertical w)
    (vertical_properties w).1
  refine ⟨⟨patch,l,hr,fun w v => ?_,?_⟩⟩
  · rw [← (vertical_properties w).2]
    exact hn w v
  let W := (B D).pullback (label L)
  let x : C(W.Total,X) := (label L).comp ⟨W.proj,Transport.proj_cont W⟩
  apply bundle_minimum (B D) x (fun p => vertical (W.proj p)) W.vector
  · intro u
    have ci := (incl L).continuous.comp (Transport.proj_cont W)
    have cd := (L.smooth.continuousOn_fderiv_of_isOpen L.op (by simp)).restrict
    exact L.continuous.comp (ci.prodMk ((cd.comp ci).clm_apply continuous_const))
  · have he : (fun p : W.Total => (B D).point (x p) (W.vector p)) =
        ⇑(Thom.pullbackTotal (B D) (label L)) := by
      funext ⟨k,⟨⟨y,h⟩,v⟩⟩
      change (B D).rank (label L y) = k at h
      subst k
      rfl
    rw [he]
    exact ContinuousMap.continuous _
  · exact fun p => (vertical_properties (W.proj p)).1
  · exact fun p => hr _ _
  · exact fun p => (hn (W.proj p) _).mp ⟨_,rfl⟩

lemma patch_of_coordinates {d m k : ℕ} (W : Set (Ambient d)) (p : Ambient d)
    (hk : k ≤ m) (b : V m →ₗ[ℝ] Ambient d) (hb : Function.Injective b)
    (f : Ambient d → Ambient d) (hf : f p = 0)
    (hd : HasFDerivAt f (ContinuousLinearMap.id ℝ _) p)
    (hs : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ f x)
    (he : ∀ᶠ x in 𝓝 p, x ∈ W ↔ ∃ v, b v = f x ∧ ∀ i : Fin m, i.val < k → 0 ≤ v i) :
    Patch W p m k (LinearMap.range b) := by
  let I := ContinuousLinearEquiv.refl ℝ (Ambient d)
  have hd' : HasFDerivAt f (I : Ambient d →L[ℝ] Ambient d) p := hd
  let e := hs.self_of_nhds.toOpenPartialHomeomorph f hd' (by simp)
  have hpe : p ∈ e.source := hs.self_of_nhds.mem_toOpenPartialHomeomorph_source hd' (by simp)
  have ep : e p = 0 := hf
  have ht : 0 ∈ e.target := ep ▸ e.map_source hpe
  have hp : e.symm 0 = p := by rw [← ep,e.left_inv hpe]
  have hreg : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ e.symm (e x) := by
    have hc := hs.self_of_nhds.continuousAt_fderiv (by simp)
    have hu : IsUnit (fderiv ℝ f p) := by rw [hd.fderiv]; exact isUnit_one
    filter_upwards [hs,e.open_source.mem_nhds hpe,hc (Units.isOpen.mem_nhds hu)] with x hx hx' hxU
    let j := ContinuousLinearEquiv.ofBijective (fderiv ℝ f x)
      (LinearMap.ker_eq_bot.mpr (ContinuousLinearMap.isUnit_iff_bijective.mp hxU).1)
      (LinearMap.range_eq_top.mpr (ContinuousLinearMap.isUnit_iff_bijective.mp hxU).2)
    apply e.contDiffAt_symm (f₀' := j) (e.map_source hx')
    · rw [e.left_inv hx']
      exact (hx.differentiableAt (by simp)).hasFDerivAt
    · rwa [e.left_inv hx']
  obtain ⟨O,hO,ho,hpO⟩ := mem_nhds_iff.mp
    (inter_mem (e.open_source.mem_nhds hpe) (he.and hreg))
  let U := b ⁻¹' (e.target ∩ e.symm ⁻¹' O)
  have hu : IsOpen U := (e.isOpen_inter_preimage_symm ho).preimage
    (b.continuous_of_finiteDimensional)
  have h0 : (0 : V m) ∈ U := by
    change b 0 ∈ e.target ∩ e.symm ⁻¹' O
    rw [map_zero]
    exact ⟨ht,show e.symm 0 ∈ O from hp.symm ▸ hpO⟩
  let g := e.symm ∘ b
  have hg : HasFDerivAt g b.toContinuousLinearMap 0 := by
    have hi : HasFDerivAt e.symm (I.symm : Ambient d →L[ℝ] Ambient d) (b 0) := by
      rw [map_zero]
      apply e.hasFDerivAt_symm ht
      rw [hp]
      exact hd'
    exact hi.comp 0 b.toContinuousLinearMap.hasFDerivAt
  refine ⟨hk,g,U,O,hu,h0,ho,hpO,by simp [g,hp],?_,?_,?_,?_,?_⟩
  · intro v hv
    have hs' := (hO hv.2).2.2
    rw [e.right_inv hv.1] at hs'
    exact (hs'.comp v b.toContinuousLinearMap.contDiff.contDiffAt).contDiffWithinAt
  · let r : U → e.target := fun v => ⟨b v.val,v.property.1⟩
    have hr : Topology.IsEmbedding r :=
      Topology.IsEmbedding.of_comp
        ((b.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _)
        continuous_subtype_val ((LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hb)).isEmbedding.comp
          Topology.IsEmbedding.subtypeVal)
    exact e.symm.isEmbedding_restrict.comp hr
  · rw [hg.fderiv]
    exact hb
  · rw [hg.fderiv]
    rfl
  · ext x
    constructor
    · rintro ⟨hx,ho'⟩
      obtain ⟨hxs,hiff,_⟩ := hO ho'
      obtain ⟨v,hv,hw⟩ := hiff.mp hx
      change b v = e x at hv
      refine ⟨v,⟨?_,hw⟩,?_⟩
      · change b v ∈ e.target ∩ e.symm ⁻¹' O
        rw [hv]
        exact ⟨e.map_source hxs,show e.symm (e x) ∈ O by rwa [e.left_inv hxs]⟩
      · exact (congrArg e.symm hv).trans (e.left_inv hxs)
    · rintro ⟨v,⟨hv,hw⟩,rfl⟩
      exact ⟨(hO hv.2).2.1.mpr ⟨v,(e.right_inv hv.1).symm,hw⟩,hv.2⟩

lemma tangent_dimension (w : locus L) : Module.finrank ℝ (tangent L w) = n+1 := by
  have h := (vertical w).finrank_range_add_finrank_ker
  rw [(vertical_properties w).2,LinearMap.range_eq_top.mpr (vertical_properties w).1,
    finrank_top,Module.finrank_prod,Module.finrank_self,Module.finrank_pi] at h
  have hf : Module.finrank ℝ ((B D).Fiber (label L w)) =
      (A.bundle.part (A.bundle.rank (label L w))).rank + D.j := by
    erw [Module.finrank_eq_card_basis (blockFrame A D.j (label L w))]
    simp
    rfl
  have he : (A.bundle.part (A.bundle.rank (label L w))).rank = D.r := (A.bundle.dimension _).trans (D.rank _)
  have hj : D.j = D.suspension := by
    simp [Stage.j,stageExtra,show Nonempty X from ⟨label L w⟩]
  rw [hf,he,hj,Fintype.card_fin] at h
  unfold dim at h
  exact Nat.add_left_cancel (h.trans (show 1 + (n + (D.r + D.suspension)) = D.r + D.suspension + (n+1) by ac_rfl))

lemma height_basis {d : ℕ} (T : Submodule ℝ (Ambient d)) (hd : Module.finrank ℝ T = n+1)
    (e : T) (he : e.val.1 ≠ 0) :
    ∃ b : V (n+1) →ₗ[ℝ] Ambient d, Function.Injective b ∧ LinearMap.range b = T ∧
      ∀ v, (b v).1 = v 0 * e.val.1 := by
  let r := (LinearMap.fst ℝ ℝ (V d)).comp T.subtype
  have hr : Function.Surjective r := by
    intro t
    refine ⟨(t / e.val.1) • e,?_⟩
    exact div_mul_cancel₀ t he
  have hk : Module.finrank ℝ (LinearMap.ker r) = n := by
    have h := r.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hr,finrank_top,Module.finrank_self,hd] at h
    omega
  let j : V n ≃ₗ[ℝ] LinearMap.ker r :=
    (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := V n)
      (F := ↥(LinearMap.ker r)) (by simp [V,hk])).toLinearEquiv
  let u := (Fin.consLinearEquiv ℝ (fun _ : Fin (n+1) => ℝ)).symm
  let k : V (n+1) →ₗ[ℝ] T := (LinearMap.fst ℝ ℝ (V n) ∘ₗ u.toLinearMap).smulRight e +
    (LinearMap.ker r).subtype ∘ₗ j.toLinearMap ∘ₗ LinearMap.snd ℝ ℝ (V n) ∘ₗ u.toLinearMap
  have hkv (v) : k v = v 0 • e + (j (u v).2).val := rfl
  have hk' (v) : r (k v) = v 0 * e.val.1 := by
    rw [hkv,map_add,map_smul,show r (j (u v).2).val = 0 from (j _).property,add_zero]
    rfl
  have hi : Function.Injective k := by
    apply (injective_iff_map_eq_zero k).mpr
    intro v hv
    have hz : v 0 = 0 := (mul_eq_zero.mp ((hk' v).symm.trans
      ((congrArg r hv).trans (map_zero r)))).resolve_right he
    rw [hkv,hz,zero_smul,zero_add] at hv
    apply u.injective
    rw [map_zero]
    exact Prod.ext hz (j.injective (by change j (u v).2 = j 0; rw [map_zero]; exact Subtype.ext hv))
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show Module.finrank ℝ (V (n+1)) = Module.finrank ℝ T by simp [V,hd])).mp hi
  refine ⟨T.subtype.comp k,Subtype.val_injective.comp hi,?_,hk'⟩
  rw [LinearMap.range_comp,LinearMap.range_eq_top.mpr hs,Submodule.map_top,Submodule.range_subtype]

/-- Near a zero the fixed decoder is injective on each moving image
because the two projections differ by less than one in operator norm. -/
lemma local_zero (w : locus L) :
    ∀ᶠ x in 𝓝 w.val, L.decode (incl L w) (L.s x) = 0 ↔ L.s x = 0 := by
  have hu := L.op.mem_nhds w.property.2.1
  have h : ContinuousAt (fun x => ‖L.P x - L.P w.val‖) w.val :=
    ((L.smoothP.continuousOn.continuousAt hu).sub continuousAt_const).norm
  filter_upwards [hu,h (Iio_mem_nhds (show ‖L.P w.val - L.P w.val‖ < 1 by simp))]
    with x hx hnorm
  refine ⟨fun he => ?_,fun he => by rw [he,map_zero]⟩
  have hk : L.P w.val (L.s x) = 0 := (L.kernel _ _).mp he
  by_contra hn
  have hle := (L.P x - L.P w.val).le_opNorm (L.s x)
  rw [ContinuousLinearMap.sub_apply,L.section_mem x hx,hk,sub_zero] at hle
  have hh := mul_lt_mul_of_pos_right (show ‖L.P x - L.P w.val‖ < 1 from hnorm) (norm_pos_iff.mpr hn)
  rw [one_mul] at hh
  exact (not_lt_of_ge hle) hh

def depth (r : ℝ) : ℕ := if r = 0 ∨ r = 1 then 1 else 0

lemma adapted (w : locus L)
    (ht : w.val.1 = 0 ∨ w.val.1 = 1 → ((1:ℝ),0) ∈ tangent L w)
    (f : Ambient (dim D) → Ambient (dim D))
    (hf : ∀ x, w.val.1 = 0 ∨ w.val.1 = 1 → (f x).1 = x.1 - w.val.1) :
    ∃ b : V (n+1) →ₗ[ℝ] Ambient (dim D), Function.Injective b ∧ LinearMap.range b = tangent L w ∧
      ∀ᶠ x in 𝓝 w.val, ∀ v, b v = f x →
        (x.1 ∈ Icc (0:ℝ) 1 ↔ ∀ i : Fin (n+1), i.val < depth w.val.1 → 0 ≤ v i) := by
  have htest (v : V (n+1)) : (∀ i : Fin (n+1), i.val < 1 → 0 ≤ v i) ↔ 0 ≤ v 0 := by
    refine ⟨fun h => h 0 (by simp),fun h i hi => ?_⟩
    rwa [show i = 0 by ext; exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)]
  by_cases h0 : w.val.1 = 0
  · obtain ⟨b,hb,hr,h⟩ := height_basis _ (tangent_dimension w)
      ⟨_,ht (.inl h0)⟩ one_ne_zero
    refine ⟨b,hb,hr,?_⟩
    filter_upwards [(continuous_fst (X := ℝ) (Y := V (dim D))).continuousAt (Iio_mem_nhds
      (show w.val.1 < (1:ℝ) by simp [h0]))] with x hx
    intro v hv
    have he := h v
    rw [hv,hf x (.inl h0)] at he
    change x.1 - w.val.1 = v 0 * 1 at he
    rw [h0] at he
    simp only [sub_zero,mul_one] at he
    rw [show depth w.val.1 = 1 by simp [depth,h0],htest,mem_Icc,and_iff_left
      (le_of_lt (show x.1 < 1 from hx)),he]
  by_cases h1 : w.val.1 = 1
  · obtain ⟨b,hb,hr,h⟩ := height_basis _ (tangent_dimension w)
      ⟨_,(tangent L w).neg_mem (ht (.inr h1))⟩ (neg_ne_zero.mpr one_ne_zero)
    refine ⟨b,hb,hr,?_⟩
    filter_upwards [(continuous_fst (X := ℝ) (Y := V (dim D))).continuousAt (Ioi_mem_nhds
      (show (0:ℝ) < w.val.1 by simp [h1]))] with x hx
    intro v hv
    have he := h v
    rw [hv,hf x (.inr h1)] at he
    change x.1 - w.val.1 = v 0 * (-1) at he
    rw [h1] at he
    change x.1 - 1 = v 0 * (-1) at he
    rw [show depth w.val.1 = 1 by simp [depth,h1],htest,mem_Icc,and_iff_right
      (le_of_lt (show 0 < x.1 from hx))]
    constructor <;> intro hh <;> linarith
  let b : V (n+1) ≃ₗ[ℝ] tangent L w :=
    LinearEquiv.ofFinrankEq _ _ (by simp [V,tangent_dimension])
  refine ⟨(tangent L w).subtype.comp b.toLinearMap,Subtype.val_injective.comp b.injective,?_,?_⟩
  · rw [LinearMap.range_comp,b.range,Submodule.map_top,Submodule.range_subtype]
  have hi : w.val.1 ∈ Ioo (0:ℝ) 1 :=
    ⟨lt_of_le_of_ne w.property.1.1 (Ne.symm h0),lt_of_le_of_ne w.property.1.2 h1⟩
  filter_upwards [(continuous_fst (X := ℝ) (Y := V (dim D))).continuousAt (isOpen_Ioo.mem_nhds hi)] with x hx
  intro v _
  exact iff_of_true (Ioo_subset_Icc_self hx) (by simp [depth,h0,h1])

/-- Straighten the zero locus by correcting the displacement from w
by the lifted nonlinear remainder. The correction has zero derivative
at w and, on an end face, has zero time component everywhere. -/
lemma smooth_patch (w : locus L)
    (ht : w.val.1 = 0 ∨ w.val.1 = 1 → ((1:ℝ),0) ∈ tangent L w) :
    Patch (locus L) w.val (n+1) (depth w.val.1) (tangent L w) := by
  obtain ⟨l,hr,hn⟩ := orthogonal_inverse (vertical w) (vertical_properties w).1
  let c := (l.comp (L.decode (incl L w))).toContinuousLinearMap
  let d := fderiv ℝ L.s w.val
  let t (x : Ambient (dim D)) := x - w.val
  let f (x : Ambient (dim D)) := t x + c (L.s x - d (t x))
  have hf : f w.val = 0 := by simp [f,t,w.property.2.2]
  have hu := L.op.mem_nhds w.property.2.1
  have hd : HasFDerivAt f (ContinuousLinearMap.id ℝ _) w.val := by
    have h := ((L.smooth.contDiffAt hu).differentiableAt (by simp)).hasFDerivAt
    have h' : HasFDerivAt t (ContinuousLinearMap.id ℝ _) w.val :=
      (hasFDerivAt_id w.val).sub_const _
    have he := h'.add (c.hasFDerivAt.comp w.val (h.sub (d.hasFDerivAt.comp w.val h')))
    apply he.congr_fderiv
    apply ContinuousLinearMap.ext
    intro v
    simp [d]
  have hs : ∀ᶠ x in 𝓝 w.val, ContDiffAt ℝ ∞ f x := by
    filter_upwards [hu] with x hx
    have h := L.smooth.contDiffAt (L.op.mem_nhds hx)
    unfold f t
    fun_prop
  have height (x) (he : w.val.1 = 0 ∨ w.val.1 = 1) : (f x).1 = x.1 - w.val.1 := by
    have hv (z) : (c z).1 = 0 := by
      have h := (hn (c z)).mp ⟨_,rfl⟩ (1,0) ((vertical_properties w).2.symm ▸ ht he)
      simpa [dot,Frames.pairing] using h
    exact (congrArg ((t x).1 + ·) (hv _)).trans (add_zero _)
  obtain ⟨b,hb,hT,hbnd⟩ := adapted w ht f height
  have hker (x) : vertical w (f x) = L.decode (incl L w) (L.s x) := by
    change vertical w (t x + l (L.decode (incl L w) (L.s x - d (t x)))) = _
    erw [map_add,hr,map_sub (L.decode (incl L w))]
    change L.decode (incl L w) (d (t x)) +
      (L.decode (incl L w) (L.s x) - L.decode (incl L w) (d (t x))) =
        L.decode (incl L w) (L.s x)
    rw [add_comm,sub_add_cancel]
  rw [← hT]
  apply patch_of_coordinates _ _ (by unfold depth; split <;> omega) _ hb f hf hd hs
  filter_upwards [hu,local_zero w,hbnd] with x hx hz hc
  have he : f x ∈ LinearMap.range b ↔ L.s x = 0 := by
    rw [hT,← (vertical_properties w).2,LinearMap.mem_ker,hker]
    exact hz
  constructor
  · intro h
    obtain ⟨v,hv⟩ := he.mpr h.2.2
    exact ⟨v,hv,(hc v hv).mp h.1⟩
  · rintro ⟨v,hv,hh⟩
    exact ⟨(hc v hv).mpr hh,hx,he.mp ⟨v,hv⟩⟩

lemma time_tangent {K : Model D (V (dim D))} {i : Time} {a : ℝ}
    (ha : 0 < a) (prod : ProductModel L K i a) (w : locus L) (hi : w.val.1 = i.val) :
    ((1:ℝ),0) ∈ tangent L w := by
  let t : Time := ⟨w.val.1,w.property.1⟩
  have h : |t.val - i.val| < a := by change |w.val.1 - i.val| < a; simpa [hi] using ha
  obtain ⟨e,_,_,hp⟩ := prod
  have hu : (t.val,w.val.2) ∈ L.U := w.property.2.1
  have hd := product_derivative (K := K) h hu (hp t h w.val.2 hu).choose e
    (fun r hr z hz => (hp r hr z hz).choose_spec.1) (1,0)
  change fderiv ℝ L.s (t.val,w.val.2) (1,0) = 0
  simpa using hd

theorem trace : FixedZeroTraceSpec.traceType := by
  intro X _ _ n A D f g R Q F G J a L _ ends ha hp h0 h1 hc
  have hpatch : Patches L := by
    intro w
    apply smooth_patch w
    rintro (h|h)
    · exact time_tangent ha h0 w h
    · exact time_tangent ha h1 w h
  exact assemble F G ends ha hp h0 h1 (compact_locus hp hc) (geometry hpatch).some

end IndexGeometry.TOP08.FixedZeroTrace
