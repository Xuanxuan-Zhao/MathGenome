import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.VectorPaths
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MarkedCylinder
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MarkedCylinderGeometry
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.BundleTransport

noncomputable section
open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open scoped Classical Manifold ContDiff
namespace IndexGeometry.TOP08.MarkedCylinder
open JointTopology.Bundles NormalSpec NormalMapSpec MarkedCylinderGeometry
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {M : Manifold} {d j n k : ℕ} {o : Orientation M} {u v : M → V d}
  {X : TopCat.{0}} {A B : Oriented X}

def tilt (w : V d) : V d →ₗ[ℝ] Ambient d where
  toFun a := (-Frames.pairing w a,a)
  map_add' a b := by simp [Frames.pairing,mul_add,Finset.sum_add_distrib,add_comm]
  map_smul' r a := by
    simp [Frames.pairing,Finset.mul_sum,mul_left_comm]

lemma tilt_range {x : M} (L : Tangent M x →ₗ[ℝ] V d) (w : V d)
    {E : Type} [AddCommGroup E] [Module ℝ E] (q : E →ₗ[ℝ] V d)
    (hq : LinearMap.range q = perp (LinearMap.range L)) (z : Ambient d) :
    z ∈ LinearMap.range ((tilt w).comp q) ↔ ∀ a ∈ plane (M := M) (x := x) L w, dot a z = 0 := by
  constructor
  · rintro ⟨a,rfl⟩ y hy
    have h : q a ∈ perp (LinearMap.range L) := hq ▸ LinearMap.mem_range_self q a
    induction hy using Submodule.span_induction with
    | mem b hb =>
      rcases hb with rfl | ⟨t,rfl⟩
      · simp [dot,tilt]
      · simpa [dot,tilt] using h _ ⟨t,rfl⟩
    | zero => simp [dot,Frames.pairing]
    | add b c _ _ hb hc =>
      simp only [dot,Prod.fst_add,Prod.snd_add,Frames.pairing,Pi.add_apply,star_trivial,add_mul,
        Finset.sum_add_distrib] at *
      linarith
    | smul r b _ hb =>
      simp only [dot,Prod.smul_fst,Prod.smul_snd,Frames.pairing,Pi.smul_apply,star_trivial,smul_eq_mul,
        mul_assoc,← Finset.mul_sum,← mul_add] at *
      rw [hb,mul_zero]
  · intro h
    have hz : z.2 ∈ LinearMap.range q := by
      rw [hq,NormalBundles.test]
      intro t
      simpa [dot] using h (0,L t) (Submodule.subset_span (.inr ⟨t,rfl⟩))
    obtain ⟨a,ha⟩ := hz
    refine ⟨a,Prod.ext ?_ ha⟩
    change -Frames.pairing w (q a) = z.1
    rw [ha]
    have e := h (1,w) (Submodule.subset_span (.inl rfl))
    simp only [dot,one_mul] at e
    linarith

variable (F : CylinderFamily M o u v j)

structure Spatial (A : Oriented X) (k : ℕ) where
  label : C(Time × M,X)
  q : ∀ p, (stabilized A k).Fiber (label p) →ₗ[ℝ] V (d+j)
  inj : ∀ p, Function.Injective (q p)
  image : ∀ p, LinearMap.range (q p) = normal M (F.e p.1) p.2
  cont : ∀ {Z : Type} [TopologicalSpace Z] (p : Z → Time × M)
    (a : ∀ z, (stabilized A k).Fiber (label (p z))), Continuous p →
    Continuous (fun z => (stabilized A k).point (label (p z)) (a z)) →
    Continuous fun z => q (p z) (a z)

variable {F} (Q : Spatial F A k)

def raised (p : Time × M) := (tilt (F.w p)).comp (Q.q p)

lemma raised_cont {Z : Type} [TopologicalSpace Z] (p : Z → Time × M) (hp : Continuous p) :
    let f : C(Z,X) := Q.label.comp ⟨p,hp⟩
    let E := (stabilized A k).pullback f
    Continuous fun z : E.Total => raised Q (p (E.proj z)) (E.vector z) := by
  intro f E
  have c := Transport.proj_cont E
  have h := Q.cont (p ∘ E.proj) E.vector (hp.comp c)
    ((Transport.pull_cont (stabilized A k) f E.proj c (fun z => E.vector z)).mp
      (continuous_id.congr fun z => (Transport.point_vector E z).symm))
  have g := F.velocity.comp (hp.comp c)
  exact Continuous.prodMk (Continuous.neg (continuous_finsetSum Finset.univ fun i _ =>
    ((continuous_apply i).comp g).mul ((continuous_apply i).comp h))) h

structure Stage (A : Oriented X) (n k l : ℕ) : Prop where
  size : ∀ x : X, l = n + (A.bundle.rank x + k)
  even : ∀ x : X, Even (A.bundle.rank x + k)

variable [CompactSpace M] [Nonempty X]

def trace (Q : Spatial F A k) (hn : M.dim = n) (s : Stage A n k (d+j)) : Trace n A where
  d := d+j
  j := k
  size := s.size
  evenRank := s.even
  emptyStage h := (not_isEmpty_of_nonempty X h).elim
  W := Set.range (graph (M := M) F.e)
  compact := isCompact_range (show Continuous (graph (M := M) F.e) from
    continuous_fst.subtype_val.prodMk F.continuous)
  slab w := by
    obtain ⟨_,p,rfl⟩ := w
    exact p.1.property
  side := ∅
  closedSide := isClosed_empty
  tangent w := let p := F.homeo.symm w
               plane (M := M) (x := p.2) (derivative M (F.e p.1) p.2) (F.w p)
  smooth w := by
    obtain ⟨p,rfl⟩ := F.homeo.surjective w
    rw [F.homeo.symm_apply_apply]
    simp only [F.formula,Set.notMem_empty,ite_false,add_zero,← hn]
    exact F.patch p
  label := Q.label.comp ⟨F.homeo.symm,F.homeo.symm.continuous⟩
  lift w := raised Q (F.homeo.symm w)
  injective w _ _ h := Q.inj _ (congrArg Prod.snd h)
  normal w := tilt_range (M := M) (x := (F.homeo.symm w).2) _ _ _ (Q.image _)
  continuous := raised_cont Q _ F.homeo.symm.continuous

variable {Q} {R : Representative n B} {t : Time}

structure EndData (Q : Spatial F A k) (R : Representative n B) (t : Time) where
  tr : StableIso A B
  pad : ℕ
  even : Even pad
  src : tr.left = k
  dst : R.b.extra + pad = tr.right
  dim : R.b.ambient + pad = d+j
  coord : M ≃ₜ R.M
  empty : bd R.M = ∅
  shape : ∀ y, F.e t y = resize dim (Fin.append (R.b.emb (coord y)) (0 : V pad))
  lbl : ∀ y, Q.label (t,y) = R.f (coord y)
  value : ∀ y (b : B.bundle.Fiber (R.f (coord y))) (a : V R.b.extra) (c : V pad),
    ∃ z : (stabilized A k).Fiber (Q.label (t,y)),
      HEq z (tr.iso.inv.linear (R.f (coord y))
        (block B tr.right (R.f (coord y)) (b,resize dst (Fin.append a c)))) ∧
      Q.q (t,y) z = resize dim (Fin.append
        ((R.b.iso (coord y)).symm (block B R.b.extra (R.f (coord y)) (b,a))).val c)

structure Clock (F : CylinderFamily M o u v j) where
  r : C(Time,Time)
  width : ℝ
  small : 0 < width ∧ width < 1/2
  same : ∀ t, F.e (r t) = F.e t
  flat : ∀ t : Time, t = 0 ∨ t = 1 → ∀ h : Time, |h.val - t.val| < width →
    r h = t ∧ ∀ y, F.w (h,y) = 0

omit [CompactSpace M] in
lemma clock_exists (F : CylinderFamily M o u v j) : Nonempty (Clock F) := by
  let a := min (F.δ / 4) (1/8)
  have ha : 0 < a := lt_min (by linarith [F.positive]) (by norm_num)
  have hδ : a ≤ F.δ/4 := min_le_left _ _
  have hb : a ≤ 1/8 := min_le_right _ _
  let f (x : ℝ) := max (min x (2*x-2*a)) (2*x-1+2*a)
  let r : C(Time,Time) := ⟨fun t => Set.projIcc 0 1 zero_le_one (f t.val),
    by unfold f; fun_prop⟩
  have val (t : Time) : (r t).val = max 0 (min 1 (f t.val)) := by
    rfl
  refine ⟨⟨r,a,⟨ha,by linarith⟩,?_,?_⟩⟩
  · intro t
    by_cases h : t.val < 2*a
    · have l : (r t).val < F.δ := by
        rw [val]
        exact max_lt F.positive (lt_of_le_of_lt (min_le_right _ _) (max_lt
          (lt_of_le_of_lt (min_le_left _ _) (by linarith)) (by linarith)))
      funext y
      exact ((F.left _ l y).1).trans (F.left _ (by linarith : t.val < F.δ) y).1.symm
    by_cases b : 1-2*a < t.val
    · have l : 1-F.δ < (r t).val := by
        rw [val]
        exact lt_of_lt_of_le (lt_min (by linarith) (lt_of_lt_of_le (by linarith)
          (le_max_right _ (2*t.val-1+2*a)))) (le_max_right _ _)
      funext y
      exact ((F.right _ l y).1).trans (F.right _ (by linarith : 1-F.δ < t.val) y).1.symm
    have e : r t = t := by
      apply Subtype.ext
      rw [val]
      unfold f
      rw [min_eq_left (by linarith : t.val ≤ 2*t.val-2*a),
        max_eq_left (by linarith : 2*t.val-1+2*a ≤ t.val),
        min_eq_right t.property.2,max_eq_right t.property.1]
    rw [e]
  · rintro t (rfl|rfl) h hh <;> rw [abs_lt] at hh
    · change -a < h.val - 0 ∧ h.val - 0 < a at hh
      refine ⟨Subtype.ext ?_,fun y => (F.left h (by linarith) y).2⟩
      rw [val]
      exact max_eq_left (le_trans (min_le_right _ _) (max_le
        (le_trans (min_le_right _ _) (by linarith)) (by linarith)))
    · change -a < h.val - 1 ∧ h.val - 1 < a at hh
      refine ⟨Subtype.ext ?_,fun y => (F.right h (by linarith) y).2⟩
      rw [val,min_eq_left (le_trans (by linarith : 1 ≤ 2*h.val-1+2*a)
        (le_max_right _ _)),max_eq_right zero_le_one]
      rfl

def slow (Q : Spatial F A k) (C : Clock F) : Spatial F A k where
  label := Q.label.comp (C.r.prodMap (.id M.carrier))
  q p := Q.q (C.r p.1,p.2)
  inj _ := Q.inj _
  image p := by
    rw [Q.image]
    change normal M (F.e (C.r p.1)) p.2 = _
    rw [C.same]
  cont p a hp ha := Q.cont (fun z => (C.r (p z).1,(p z).2)) a
    ((C.r.continuous.comp hp.fst).prodMk hp.snd) ha

def collar (hn : M.dim = n) (s : Stage A n k (d+j)) (C : Clock F)
    (E : EndData Q R t) (ht : t = 0 ∨ t = 1) :
    Collar (trace (slow Q C) hn s) R t.val where
  transport := E.tr
  pad := E.pad
  evenPad := E.even
  sourceStage := E.src
  endStage := E.dst
  spatial := E.dim
  width := C.width
  small := C.small
  full w hw := by
    obtain ⟨_,⟨h,y⟩,rfl⟩ := w
    have e := (C.flat t ht h hw).1
    exact ⟨E.coord y,(congrFun (C.same h).symm y).trans
      ((congrArg (fun i => F.e i y) e).trans (E.shape y))⟩
  product h hh dh x := by
    obtain ⟨y,rfl⟩ := E.coord.surjective x
    let i : Time := ⟨h,hh⟩
    obtain ⟨e,w⟩ := C.flat t ht i dh
    refine ⟨F.homeo (i,y),?_,?_,?_,?_⟩
    · rw [F.formula]
      exact Prod.ext rfl ((congrFun (C.same i).symm y).trans
        ((congrArg (fun a => F.e a y) e).trans (E.shape y)))
    · change Q.label (C.r (F.homeo.symm (F.homeo (i,y))).1,
        (F.homeo.symm (F.homeo (i,y))).2) = _
      rw [F.homeo.symm_apply_apply]
      exact (congrArg (fun a => Q.label (a,y)) e).trans (E.lbl y)
    · rw [E.empty]
      exact iff_of_false id id
    · intro b a c
      let z := F.homeo.symm (F.homeo (i,y))
      change ∃ l : (stabilized A k).Fiber (Q.label (C.r z.1,z.2)), HEq l _ ∧
        tilt (F.w z) (Q.q (C.r z.1,z.2) l) = _
      have hz : (C.r z.1,z.2) = (t,y) := by simp [z,e]
      have hw : F.w z = 0 := by simp [z,w]
      rw [hw,hz]
      obtain ⟨l,hl,hv⟩ := E.value y b a c
      exact ⟨l,hl,Prod.ext (by simp [tilt,Frames.pairing]) hv⟩

theorem glue {z : PDSpec.Absolute X n} (R S : ClosedMap X n z)
    (hn : M.dim = n) (s : Stage S.ξ n k (d+j)) (Q : Spatial F S.ξ k)
    (a : EndData Q S.rep 0) (b : EndData Q R.rep 1) :
    Nonempty (Gluing (@PairBordism n X ∅ z) R S) := by
  obtain ⟨C⟩ := clock_exists F
  exact ⟨.reverse (.single ⟨⟨trace (slow Q C) hn s,collar hn s C a (.inl rfl),
    collar hn s C b (.inr rfl)⟩,fun _ h => False.elim h⟩)⟩

omit [CompactSpace M] in
lemma pull_emb {N : Manifold} (D : M ≃ₜ N) (h : Smooth M N D) (l : Smooth N M D.symm)
    {f : N → V d} (hf : Embedded N f) : Embedded M (f ∘ D) := by
  unfold Smooth at h l
  refine ⟨hf.1.comp h,hf.2.1.comp D.isEmbedding,?_⟩
  intro x a b hab
  have hx := h.mdifferentiable (by simp) x
  rw [mfderiv_comp x (hf.1.mdifferentiable (by simp) _) hx] at hab
  have he := hf.2.2 (D x) hab
  have eq := mfderiv_comp x (l.mdifferentiable (by simp) (D x)) hx
  have ident : D.symm ∘ D = id := funext D.symm_apply_apply
  rw [ident,mfderiv_id] at eq
  change ContinuousLinearMap.id ℝ (Tangent M x) a = ContinuousLinearMap.id ℝ (Tangent M x) b
  rw [eq]
  exact congrArg (mfderiv N.model M.model D.symm (D x)) he

def padMap {l : ℕ} (h : d+j = l) (f : M → V d) (x : M) :=
  resize h (Fin.append (f x) (0 : V j))

lemma pad_emb {l : ℕ} (h : d+j = l) (f : M → V d) (hf : Embedded M f) :
    Embedded M (padMap h f) := by
  subst l
  exact (NormalBundles.padding M d f hf j).1

lemma pad_twice {l m : ℕ} (h : d+j = l) (g : d+(j+m) = l+m) (a : V d) :
    Fin.append (resize h (Fin.append a (0 : V j))) (0 : V m) =
      resize g (Fin.append a (0 : V (j+m))) := by
  subst l
  funext i
  change Fin.append (Fin.append a (0 : V j)) (0 : V m) i =
    Fin.append a (0 : V (j+m)) (Fin.cast g.symm i)
  simp [Fin.append,Fin.addCases,Fin.castLT,Fin.subNat]
  split_ifs <;> first | rfl | omega

omit [Nonempty X] in
lemma stage_pad (P : Representative n A) {l : ℕ}
    (h : P.b.ambient+j = l) (e : Even j) : Stage A n (P.b.extra+j) l := by
  constructor
  · intro x
    rw [← h,P.size x]
    omega
  · intro x
    rw [← add_assoc]
    exact (P.evenRank x).add e

abbrev spatialNormal (F : CylinderFamily M o u v j) (p : Time × M) :=
  normal M (F.e p.1) p.2

lemma spatialRank (F : CylinderFamily M o u v j) {r : ℕ} (h : d+j = M.dim+r)
    (p : Time × M) : Module.finrank ℝ (spatialNormal F p) = r := by
  obtain ⟨e,_⟩ := ((NormalBundles.ambient M).2 _ _ (F.embedded p.1)).2 p.2
  have ht : Module.finrank ℝ (Tangent M p.2) = M.dim := by
    change Module.finrank ℝ (V M.dim) = M.dim
    simp [V]
  have he := e.finrank_eq
  rw [Module.finrank_prod,ht,Module.finrank_pi,Fintype.card_fin] at he
  exact Nat.add_left_cancel (he.trans h)

structure Common (S : Representative n A) (R : Representative n B) (D : S.M ≃ₜ R.M) where
  base : ℕ
  extra : ℕ
  p : ℕ
  q : ℕ
  ep : Even p
  eq : Even q
  sp : S.b.ambient + p = base + extra
  rq : R.b.ambient + q = base + extra
  left : S.M → V base
  right : S.M → V base
  F : CylinderFamily S.M S.o left right extra
  start : F.e 0 = padMap sp S.b.emb
  finish : F.e 1 = padMap rq (R.b.emb ∘ D)

lemma common (S : Representative n A) (R : Representative n B) (D : S.M ≃ₜ R.M)
    (h : Smooth S.M R.M D) (l : Smooth R.M S.M D.symm) (empty : bd S.M = ∅) :
    Nonempty (Common S R D) := by
  have := S.compact
  let x := Classical.arbitrary X
  let a := A.bundle.rank x + S.b.extra
  let b := B.bundle.rank x + R.b.extra
  let m := n + a + b
  have ha : S.b.ambient + b = m := by rw [S.size x]
  have hb : R.b.ambient + a = m := by
    rw [R.size x]
    change n+b+a = n+a+b
    omega
  obtain ⟨i,_,ei,⟨G⟩⟩ := exists_family S.M empty S.o m _ _
    (pad_emb ha _ S.b.regular) (pad_emb hb _ (pull_emb D h l R.b.regular)) 0
  have sa : S.b.ambient + (b+i) = m+i := by omega
  have rb : R.b.ambient + (a+i) = m+i := by omega
  refine ⟨⟨m,i,b+i,a+i,(R.evenRank x).add ei,(S.evenRank x).add ei,sa,rb,_,_,G,?_,?_⟩⟩
  · funext y
    exact ((G.left 0 G.positive y).1).trans (pad_twice ha sa _)
  · funext y
    exact ((G.right 1 (by change 1-G.δ < 1; linarith [G.positive]) y).1).trans
      (pad_twice hb rb _)

open JointTopology VectorSpec
structure SpatialBundle (F : CylinderFamily M o u v j) where
  W : JointTopology.VBundle ℝ (Time × M)
  inc : GrassSpec.Injection W (d+j)
  image : ∀ p, LinearMap.range (inc.i p) = spatialNormal F p

/- Local frame construction adapted from the unaccepted parent draft's
   subspace argument, here for the moving normal planes. -/
namespace Moving
open Bundle Matrix Set
open scoped Matrix
open private gram from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BProjection
abbrev Mat (l r : ℕ) := Matrix (Fin l) (Fin r) ℝ

def dual {l r : ℕ} (A : Mat l r) : Mat r l := (Aᴴ * A)⁻¹ * Aᴴ

theorem bundle_exists (F : CylinderFamily M o u v j) {r : ℕ}
    (size : d+j = M.dim+r) : Nonempty (SpatialBundle F) := by
  let Y := Time × M.carrier
  let D := spatialNormal F
  have aux (x : Y) : ∃ (U : Set Y) (A : Y → Mat (d+j) r),
      IsOpen U ∧ x ∈ U ∧ ContinuousOn A U ∧
      ∀ y ∈ U, Function.Injective (A y).mulVec ∧ LinearMap.range (A y).mulVecLin = D y := by
    obtain ⟨U,n,s,ho,hx,c,hs⟩ := F.splitting.2.1 x
    have hn : n = r := by
      rw [← spatialRank F size x, ← show _ = spatialNormal F x from (hs x hx).2]
      exact (Fintype.card_fin n).symm.trans (finrank_span_eq_card (hs x hx).1).symm
    subst n
    refine ⟨U,fun y => Matrix.of fun i j => s j y i,ho,hx,?_,?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      apply continuous_matrix
      intro i k
      let e := Trivial.homeomorphProd Y (V (d+j))
      exact (continuous_apply i).comp (e.continuous.comp
        (continuousOn_iff_continuous_domRestrict.mp (c k))).snd
    · intro y hy
      refine ⟨Matrix.mulVec_injective_iff.mpr (hs y hy).1,?_⟩
      rw [Matrix.range_mulVecLin]
      exact (hs y hy).2
  choose U A ho hx c hs using aux
  have left (a x : Y) (h : x ∈ U a) (v : V r) :
      dual (A a x) *ᵥ (A a x *ᵥ v) = v := by
    rw [mulVec_mulVec,dual,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (gram (hs a x h).1),
      one_mulVec]
  have right (a x : Y) (h : x ∈ U a) (v : V (d+j)) (hv : v ∈ D x) :
      A a x *ᵥ (dual (A a x) *ᵥ v) = v := by
    rw [← (hs a x h).2] at hv
    obtain ⟨w,rfl⟩ := hv
    rw [mulVecLin_apply,left a x h]
  have dc (a : Y) : ContinuousOn (fun x => dual (A a x)) (U a) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let B : U a → Mat (d+j) r := fun x => A a x.val
    have cb : Continuous B := continuousOn_iff_continuous_domRestrict.mp (c a)
    have ci : Continuous (fun x => ((B x)ᴴ * B x)⁻¹) := by
      apply continuous_iff_continuousAt.mpr
      intro x
      refine (continuousAt_matrix_inv ((B x)ᴴ * B x) ?_).comp (f := fun z => (B z)ᴴ * B z)
        (cb.matrix_conjTranspose.matrix_mul cb).continuousAt
      simp only [funext Ring.inverse_eq_inv]
      exact continuousAt_inv₀ (gram (hs a x.val x.property).1).ne_zero
    exact ci.matrix_mul cb.matrix_conjTranspose
  let C : VectorBundleCore ℝ Y (V r) Y := {
    baseSet := U
    isOpen_baseSet := ho
    indexAt := id
    mem_baseSet_at := hx
    coordChange a b x := (dual (A b x) * A a x).mulVecLin.toContinuousLinearMap
    coordChange_self a x h v := by
      change _ *ᵥ v = v
      rw [← mulVec_mulVec,left a x h]
    coordChange_comp a b e x h v := by
      change (dual (A e x) * A b x) *ᵥ ((dual (A b x) * A a x) *ᵥ v) =
        (dual (A e x) * A a x) *ᵥ v
      simp only [← mulVec_mulVec]
      rw [right b x h.1.2 _ (by rw [← (hs a x h.1.1).2]; exact ⟨v,rfl⟩)]
    continuousOn_coordChange a b := by
      apply continuousOn_clm_apply.mpr
      intro v
      rw [continuousOn_iff_continuous_domRestrict]
      have ca := continuousOn_iff_continuous_domRestrict.mp
        ((c a).mono (inter_subset_left (t := U b)))
      have cb := continuousOn_iff_continuous_domRestrict.mp
        ((dc b).mono (inter_subset_right (s := U a)))
      exact (cb.matrix_mul ca).matrix_mulVec continuous_const }
  let W : JointTopology.VBundle ℝ Y := {
    F := V r
    E := C.Fiber
    addE := fun _ => inferInstanceAs (IsTopologicalAddGroup (V r))
    smulE := fun _ => inferInstanceAs (ContinuousSMul ℝ (V r)) }
  refine ⟨⟨W,⟨fun x => (A x x).mulVecLin,fun x => (hs x x (hx x)).1,?_⟩,
    fun x => (hs x x (hx x)).2⟩⟩
  have hp : Continuous (fun p : W.Total => p.1) := FiberBundle.continuous_proj W.F W.E
  apply continuous_iff_continuousAt.mpr
  intro p
  let e := C.localTriv p.1
  have he : ContinuousAt e p := e.continuousAt (hx p.1)
  have ha : ContinuousAt (fun q : W.Total => A p.1 q.1) p :=
    ((c p.1).continuousAt ((ho p.1).mem_nhds (hx p.1))).comp hp.continuousAt
  have hm : Continuous (fun z : Mat (d+j) r × V r => z.1 *ᵥ z.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  apply (hm.continuousAt.comp (ha.prodMk_nhds he.snd)).congr
  filter_upwards [hp.continuousAt.preimage_mem_nhds ((ho p.1).mem_nhds (hx p.1))] with q hq
  change A p.1 q.1 *ᵥ ((dual (A p.1 q.1) * A q.1 q.1) *ᵥ q.2) = A q.1 q.1 *ᵥ q.2
  rw [← mulVec_mulVec]
  exact right p.1 q.1 hq _ (by rw [← (hs q.1 q.1 (hx q.1)).2]; exact ⟨q.2,rfl⟩)
end Moving

lemma family_reflect {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    {W : JointTopology.VBundle ℝ Y} (a : Family W Unit) (p : Z → Y)
    (v : ∀ z, W.E (p z)) (hp : Continuous p)
    (hv : Continuous fun z => a.j () (p z) (v z)) :
    Continuous fun z => (⟨p z,v z⟩ : W.Total) := by
  obtain ⟨l,hl⟩ := a.valid.2.2
  have cc : Continuous (VectorPaths.cut l) := continuous_pi fun i => continuous_apply i.val
  let i : GrassSpec.Injection W l := {
    i := fun y => (VectorPaths.cut l).comp (a.j () y)
    inj := by
      intro y v w h
      apply a.valid.2.1 () y trivial
      exact (VectorPaths.padCut _ (hl () y trivial v)).symm.trans
        ((congrArg Grass.Models.zeroPad h).trans (VectorPaths.padCut _ (hl () y trivial w)))
    cont := cc.comp ((VectorPaths.fc a).comp (continuous_const.prodMk continuous_id)) }
  exact Grassmann.reflects i _ hp (cc.comp hv)

section
variable {E H : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup H] [Module ℝ H]

def via (a : E →ₗ[ℝ] (ℕ → ℝ)) (b : H →ₗ[ℝ] (ℕ → ℝ))
    (ha : Function.Injective a) (hb : Function.Injective b)
    (h : LinearMap.range a = LinearMap.range b) : E ≃ₗ[ℝ] H :=
  ((LinearEquiv.ofInjective a ha).trans (LinearEquiv.ofEq _ _ h)).trans
    (LinearEquiv.ofInjective b hb).symm

lemma via_apply (a : E →ₗ[ℝ] (ℕ → ℝ)) (b : H →ₗ[ℝ] (ℕ → ℝ))
    (ha : Function.Injective a) (hb : Function.Injective b)
    (h : LinearMap.range a = LinearMap.range b) (x : E) :
    b (via a b ha hb h x) = a x :=
  congrArg Subtype.val ((LinearEquiv.ofInjective b hb).apply_symm_apply
    (⟨a x,by rw [← h]; exact ⟨x,rfl⟩⟩))
end

section
variable {Y : Type} [TopologicalSpace Y] (E : PlaneBundle ℝ Y) {r : ℕ}
  (hr : ∀ y, E.rank y = r)

def levelMap : C(Y,Level E.rank r) := ⟨fun y => ⟨y,hr y⟩,continuous_id.subtype_mk _⟩

abbrev fixedPart := (E.part r).pullback (levelMap E hr)

def fixedEquiv (y : Y) : E.Fiber y ≃ₗ[ℝ] (fixedPart E hr).E y :=
  Transport.atLevel E r (levelMap E hr y)

lemma fixed_plot {Z : Type} [TopologicalSpace Z] (p : Z → Y) (hp : Continuous p)
    (v : ∀ z, E.Fiber (p z)) :
    Continuous (fun z => E.point (p z) (v z)) ↔
    Continuous (fun z => (⟨p z,fixedEquiv E hr (p z) (v z)⟩ : (fixedPart E hr).Total)) := by
  refine (Transport.level_cont E r (levelMap E hr ∘ p) v).trans ?_
  constructor
  · intro h
    apply (inducing_pullbackTotalSpaceEmbedding (E.part r).F (E.part r).E
      (levelMap E hr)).continuous_iff.mpr
    exact hp.prodMk h
  · intro h
    exact (Operations.lift_cont (E.part r) (levelMap E hr)).comp h

structure Display (P : Type) [TopologicalSpace P] where
  map : P → ∀ x, E.Fiber x →ₗ[ℝ] (ℕ → ℝ)
  inj : ∀ t x, Function.Injective (map t x)
  cont : ∀ {Z : Type} [TopologicalSpace Z] (t : Z → P) (x : Z → Y)
    (v : ∀ z, E.Fiber (x z)), Continuous t → Continuous x →
    (Continuous (fun z => E.point (x z) (v z)) ↔ Continuous fun z => map (t z) (x z) (v z))
  finite : ∃ n, ∀ t x v i, n ≤ i → map t x v i = 0

def display {P : Type} [TopologicalSpace P] (a : Family (fixedPart E hr) P) :
    Display E P where
  map t x := (a.j t x).comp (fixedEquiv E hr x).toLinearMap
  inj t x := (a.valid.2.1 t x trivial).comp (fixedEquiv E hr x).injective
  finite := by
    obtain ⟨n,hn⟩ := a.valid.2.2
    exact ⟨n,fun t x v => hn t x trivial _⟩
  cont := by
    intro Z _ t x v ht hx
    rw [fixed_plot E hr x hx v]
    constructor
    · exact fun h => (VectorPaths.fc a).comp (ht.prodMk h)
    · intro h
      obtain ⟨l,hl⟩ := a.valid.2.2
      let q : C(P × Y,Y) := ⟨Prod.snd,continuous_snd⟩
      let W := fixedPart E hr
      have cc : Continuous (VectorPaths.cut l) := continuous_pi fun i => continuous_apply i.val
      let i : GrassSpec.Injection (W.pullback q) l := {
        i := fun y => (VectorPaths.cut l).comp (a.j y.1 y.2)
        inj := by
          intro y v w h
          apply a.valid.2.1 y.1 y.2 trivial
          exact (VectorPaths.padCut _ (hl y.1 y.2 trivial v)).symm.trans
            ((congrArg Grass.Models.zeroPad h).trans (VectorPaths.padCut _ (hl y.1 y.2 trivial w)))
        cont := cc.comp ((VectorPaths.fc a).comp
          ((Operations.base_cont W q).fst.prodMk (Operations.lift_cont W q))) }
      let f : Z → (W.pullback q).Total := fun z => ⟨(t z,x z),fixedEquiv E hr _ (v z)⟩
      exact (Operations.lift_cont W q).comp (Grassmann.reflects i f (ht.prodMk hx) (cc.comp h))

lemma display_range {P : Type} [TopologicalSpace P] (a : Family (fixedPart E hr) P) (t : P) (x : Y) :
    LinearMap.range ((display E hr a).map t x) = LinearMap.range (a.j t x) := by
  exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr (fixedEquiv E hr x).surjective)
end

section
variable {Y : Type} [TopologicalSpace Y] {E H : PlaneBundle ℝ Y}
  (a : Display E Time) (b : Display H Unit)
  (h : ∀ x, LinearMap.range (a.map 1 x) = LinearMap.range (b.map () x))

def endIso (h : ∀ x, LinearMap.range (a.map 1 x) = LinearMap.range (b.map () x)) :
    E.Iso H := by
  let L x := via _ _ (a.inj 1 x) (b.inj () x) (h x)
  have eq (x v) : b.map () x (L x v) = a.map 1 x v := via_apply .. 
  refine ⟨⟨fun x => (L x).toLinearMap,?_⟩,⟨fun x => (L x).symm.toLinearMap,?_⟩,
    fun x => (L x).symm_apply_apply,fun x => (L x).apply_symm_apply⟩
  · refine (b.cont (fun _ => ()) E.proj (fun z => L _ (E.vector z))
      continuous_const (Transport.proj_cont E)).mpr ?_
    simp_rw [eq]
    exact (a.cont (fun _ => 1) E.proj E.vector continuous_const (Transport.proj_cont E)).mp
      (continuous_id.congr fun z => (Transport.point_vector E z).symm)
  · refine (a.cont (fun _ => 1) H.proj (fun z => (L _).symm (H.vector z))
      continuous_const (Transport.proj_cont H)).mpr ?_
    simp_rw [← eq,LinearEquiv.apply_symm_apply]
    exact (b.cont (fun _ => ()) H.proj H.vector continuous_const (Transport.proj_cont H)).mp
      (continuous_id.congr fun z => (Transport.point_vector H z).symm)
end

open ContinuousMap unitInterval

theorem display_exists {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (E : PlaneBundle ℝ Y) (r : ℕ) (hr : ∀ y, E.rank y = r) :
    ∃ (a : Display E Unit) (f : C(Y,Grass.Plane ℝ r ⊤)),
      (∀ x, LinearMap.range (a.map () x) = (f x).space) ∧
      ∀ p : C(I × Y,Grass.Plane ℝ r ⊤), (∀ x, p (0,x) = f x) →
        ∃ b : Display E Time, (∀ t x, LinearMap.range (b.map t x) = (p (t,x)).space) ∧
          ∀ x, b.map 0 x = a.map () x := by
  have he : (fixedPart E hr).rank = r := E.dimension r
  suffices ∀ s : ℕ, (fixedPart E hr).rank = s →
      ∃ (a : Display E Unit) (f : C(Y,Grass.Plane ℝ s ⊤)),
        (∀ x, LinearMap.range (a.map () x) = (f x).space) ∧
        ∀ p : C(I × Y,Grass.Plane ℝ s ⊤), (∀ x, p (0,x) = f x) →
          ∃ b : Display E Time, (∀ t x, LinearMap.range (b.map t x) = (p (t,x)).space) ∧
            ∀ x, b.map 0 x = a.map () x from this r he
  rintro _ rfl
  let W := fixedPart E hr
  obtain ⟨a,f,hf,_⟩ := VectorPaths.extension W (∅ : Set (Unit × Y)) isClosed_empty
    (fun _ _ => 0) (by refine ⟨by simp,by simp,0,by simp⟩)
  refine ⟨display E hr a,⟨fun y => f ((),y),by fun_prop⟩,
    fun x => (display_range E hr a () x).trans (hf () x),?_⟩
  intro p hp
  obtain ⟨b,hb,h0,_⟩ := VectorPaths.lifting W p a (fun x =>
    (hf () x).trans (congrArg Grass.Plane.space (hp x).symm))
  refine ⟨display E hr b,fun t x => (display_range E hr b t x).trans (hb t x),?_⟩
  intro x
  exact congrArg (fun l => LinearMap.comp l (fixedEquiv E hr x).toLinearMap) (h0 x)

section
variable (U : SpatialBundle F) (a : Display (stabilized A k) Time) (c : Family U.W Unit)
  (f : C(Time × M,X))
  (h : ∀ p, LinearMap.range (a.map p.1 (f p)) = LinearMap.range (c.j () p))

def spatialOfDisplay
    (h : ∀ p, LinearMap.range (a.map p.1 (f p)) = LinearMap.range (c.j () p)) :
    Spatial F A k := by
  let L (p : Time × M) := via _ _ (a.inj p.1 (f p)) (c.valid.2.1 () p trivial) (h p)
  refine ⟨f,fun p => (U.inc.i p).comp (L p).toLinearMap,
    fun p => (U.inc.inj p).comp (L p).injective,?_,?_⟩
  · intro p
    exact (LinearMap.range_comp_of_range_eq_top (U.inc.i p)
      (LinearMap.range_eq_top.mpr (L p).surjective)).trans (U.image p)
  · intro Z _ p v hp hv
    apply U.inc.cont.comp (f := fun z => (⟨p z,L (p z) (v z)⟩ : U.W.Total))
    apply family_reflect c p _ hp
    exact ((a.cont _ _ v hp.fst (f.continuous.comp hp)).mp hv).congr
      (fun z => (via_apply _ _ _ _ (h (p z)) (v z)).symm)

lemma spatial_value (h : ∀ p, LinearMap.range (a.map p.1 (f p)) = LinearMap.range (c.j () p))
    (p : Time × M) (v : (stabilized A k).Fiber (f p)) (w : U.W.E p)
    (e : a.map p.1 (f p) v = c.j () p w) :
    (spatialOfDisplay U a c f h).q p v = U.inc.i p w := by
  apply congrArg (U.inc.i p)
  apply c.valid.2.1 () p trivial
  exact (via_apply _ _ _ _ (h p) v).trans e
end

structure Extension (U : SpatialBundle F) (A B : Oriented X) (k l : ℕ)
    (f : C(Time × M,X)) (a : Display (stabilized A k) Unit)
    (b : Display (stabilized B l) Unit) (i : Maps U.W Unit) where
  c : Family U.W Unit
  L : Display (stabilized A k) Time
  start : ∀ x, L.map 0 x = a.map () x
  finish : ∀ x, LinearMap.range (L.map 1 x) = LinearMap.range (b.map () x)
  atZero : ∀ y, c.j () (0,y) = i () (0,y)
  atOne : ∀ y, c.j () (1,y) = i () (1,y)
  along : ∀ p, LinearMap.range (L.map p.1 (f p)) = LinearMap.range (c.j () p)

variable [T2Space X] [CompactSpace X]

theorem extend (desc : Descent) (U : SpatialBundle F) {l : ℕ}
    (e : M ≃ₕ X) {g : C(M,X)} (m : Path e.toFun g)
    (a : Display (stabilized A k) Unit) (b : Display (stabilized B l) Unit)
    (u v : C(X,G U.W))
    (ha : ∀ x, LinearMap.range (a.map () x) = (u x).space)
    (hb : ∀ x, LinearMap.range (b.map () x) = (v x).space)
    (lift : ∀ p : C(I × X,G U.W), (∀ x, p (0,x) = u x) →
      ∃ L : Display (stabilized A k) Time,
        (∀ t x, LinearMap.range (L.map t x) = (p (t,x)).space) ∧
        ∀ x, L.map 0 x = a.map () x)
    (i : Maps U.W Unit) (valid : ValidOn U.W {z | z.2.1 = 0 ∨ z.2.1 = 1} i)
    (h0 : ∀ y, LinearMap.range (i () (0,y)) = LinearMap.range (a.map () (e y)))
    (h1 : ∀ y, LinearMap.range (i () (1,y)) = LinearMap.range (b.map () (g y))) :
    ∃ f : C(Time × M,X), (∀ y, f (0,y) = e y) ∧ (∀ y, f (1,y) = g y) ∧
      Nonempty (Extension U A B k l f a b i) := by
  obtain ⟨p,c,p0,p1,c0,c1,hc⟩ := desc e m U.W u v i valid
    (fun y => (h0 y).trans (ha _)) (fun y => (h1 y).trans (hb _))
  obtain ⟨L,hL,h⟩ := lift p p0
  let f : C(Time × M,X) := ⟨fun z => m z.1 z.2,(m.continuous.comp continuous_fst).eval continuous_snd⟩
  refine ⟨f,fun y => congrArg (fun q : C(M,X) => q y) m.source,
    fun y => congrArg (fun q : C(M,X) => q y) m.target,
    ⟨⟨c,L,h,?_,c0,c1,fun z => (hL z.1 _).trans (hc z.1 z.2).symm⟩⟩⟩
  intro x
  rw [hL,p1,hb]

/- Generalize the chart calculation in the parent's zero-stage presentation
   to arbitrary stabilizations, retaining the extra coordinates. -/
namespace BlockPlots
open Bundle PlaneBundle PlaneBundle.Assembly
variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
open PlaneBundle.Assembly
variable {J : Type} [TopologicalSpace J] [DiscreteTopology J]
    (f : C(Z,J)) (B : ∀ j, JointTopology.VBundle ℝ (Level f j)) (j : J)

def base (x : Level f j) : PlaneBundle.Assembly.Base f B (B j).rank :=
  ⟨x.val,by change (B (f x.val)).rank = _; rw [x.property]⟩

def encode (x : Level f j) :=
  (VectorBundle.continuousLinearEquivAt ℝ (B j).F (B j).E x).trans
    (coordinates (B j) _ rfl)

lemma coord (a x : Level f j) (h : x ∈ (chart (B j) a).baseSet) (v : (B j).E x) :
    let C := core f B (B j).rank
    ((C.localTrivAt (base f B j a))
      ⟨base f B j x,encode f B j x v⟩).2 =
    coordinates (B j) _ rfl ((chart (B j) a) ⟨x,v⟩).2 := by
  let idx (z : Level f j) : Index f B (B j).rank := ⟨j,z,rfl⟩
  have eq (z : Level f j) : (core f B (B j).rank).indexAt (base f B j z) = idx z := by
    obtain ⟨z,hz⟩ := z
    subst j
    rfl
  dsimp only [VectorBundleCore.localTrivAt,VectorBundleCore.localTriv_apply]
  rw [eq,eq]
  change transition f B (B j).rank ⟨j,⟨x,rfl⟩⟩ ⟨j,⟨a,rfl⟩⟩ (base f B j x) _ = _
  rw [same f B (B j).rank _ _ _ x.property]
  change ((coordinates (B j) _ rfl).arrowCongr (coordinates (B j) _ rfl)
    ((chart (B j) x).coordChangeL ℝ (chart (B j) a) x).toContinuousLinearMap)
    (encode f B j x v) = _
  rw [← Trivialization.comp_continuousLinearEquivAt_eq_coord_change _ _
    ⟨FiberBundle.mem_baseSet_trivializationAt _ _ _,h⟩]
  simp only [encode, ContinuousLinearEquiv.arrowCongr_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_apply_apply]
  change coordinates (B j) _ rfl (((chart (B j) a).continuousLinearEquivAt ℝ x h)
    (((chart (B j) x).continuousLinearEquivAt ℝ x _).symm
      (((chart (B j) x).continuousLinearEquivAt ℝ x _) v))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rfl

lemma plot (q : Y → Level f j) (hq : Continuous q) (v : ∀ y, (B j).E (q y)) :
    Continuous (fun y => (⟨base f B j (q y),encode f B j (q y) (v y)⟩ :
      (core f B (B j).rank).TotalSpace)) ↔
    Continuous (fun y => (⟨q y,v y⟩ : (B j).Total)) := by
  have hb : Continuous fun y => base f B j (q y) :=
    (continuous_subtype_val.comp hq).subtype_mk _
  rw [continuous_iff_continuousAt,continuous_iff_continuousAt]
  apply forall_congr'
  intro y
  rw [FiberBundle.continuousAt_totalSpace,FiberBundle.continuousAt_totalSpace,
    and_iff_right hb.continuousAt, and_iff_right hq.continuousAt]
  let e := coordinates (B j) _ rfl
  have he := (e.toHomeomorph.isInducing.continuousAt_iff
    (f := fun z => ((chart (B j) (q y)) ⟨q z,v z⟩).2) (x := y))
  refine Iff.trans ?_ he.symm
  apply Iff.intro <;> intro hc <;> apply hc.congr
  all_goals
    filter_upwards [hq.continuousAt.preimage_mem_nhds
      ((chart (B j) (q y)).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt _ _ _))] with z hz
    first | exact coord f B j (q y) (q z) hz (v z) | exact (coord f B j (q y) (q z) hz (v z)).symm

lemma sigmaBlock (n : ℕ) (x : Level A.bundle.rank n) (v : A.bundle.Fiber x.val) (a : V k) :
    let B := PlaneBundle.trivial ℝ X k
    let f := A.bundle.rank.prodMk B.rank
    let W := fun i => (A.bundle.jointLeft B i).sum (A.bundle.jointRight B i)
    let y : Level f (n,k) := ⟨x.val,Prod.ext x.property rfl⟩
    (stabilized A k).point x.val (block A k x.val (v,a)) =
      (⟨(W (n,k)).rank,⟨base f W (n,k) y,encode f W (n,k) y
        (Transport.atLevel A.bundle n x v,a)⟩⟩ : (stabilized A k).Total) := by
  obtain ⟨x,h⟩ := x
  subst n
  rfl

lemma at_rank (n : ℕ) (q : Y → Level A.bundle.rank n) (hq : Continuous q)
    (v : ∀ y, A.bundle.Fiber (q y).val) (a : Y → V k) :
    Continuous (fun y => (stabilized A k).point (q y).val (block A k (q y).val (v y,a y))) ↔
      Continuous (fun y => A.bundle.point (q y).val (v y)) ∧ Continuous a := by
  let B := PlaneBundle.trivial ℝ X k
  let f := A.bundle.rank.prodMk B.rank
  let W := fun i => (A.bundle.jointLeft B i).sum (A.bundle.jointRight B i)
  let i := (n,k)
  let b : Y → Level f i := fun y => ⟨(q y).val,Prod.ext (q y).property rfl⟩
  have cb : Continuous b := (continuous_subtype_val.comp hq).subtype_mk _
  let u (y : Y) := Transport.atLevel A.bundle n (q y) (v y)
  let w : ∀ y, (W i).E (b y) := fun y => (u y,a y)
  simp_rw [sigmaBlock n (q _) _ _]
  refine ((Topology.IsEmbedding.sigmaMk («σ» := fun j => ((stabilized A k).part j).Total)
    (i := (W i).rank)).isInducing.continuous_iff.symm.trans ?_)
  refine (plot f W i b cb w).trans ?_
  rw [Transport.level_cont A.bundle n q v]
  let L := A.bundle.jointLeft B i
  let R := A.bundle.jointRight B i
  let l : Level f i → Level A.bundle.rank n := fun x => ⟨x.val,congrArg Prod.fst x.property⟩
  let H := FiberBundle.Prod.isInducing_diag L.F L.E R.F R.E
  let U := A.bundle.part n
  let r : Level f i → Level B.rank k := fun x => ⟨x.val,congrArg Prod.snd x.property⟩
  let e := Trivial.homeomorphProd (Level B.rank k) (V k)
  constructor
  · intro c
    exact ⟨(Pullback.continuous_lift U.F U.E l).comp (H.continuous.comp c).fst,
      (e.continuous.comp ((Pullback.continuous_lift (B.part k).F (B.part k).E r).comp
        (H.continuous.comp c).snd)).snd⟩
  · rintro ⟨c,ca⟩
    apply H.continuous_iff.mpr
    have cl : Continuous (fun y => (⟨b y,u y⟩ : L.Total)) :=
      (inducing_pullbackTotalSpaceEmbedding U.F U.E l).continuous_iff.mpr (cb.prodMk c)
    have cr : Continuous (r ∘ b) := (continuous_subtype_val.comp cb).subtype_mk _
    have ar : Continuous (fun y => (⟨b y,a y⟩ : R.Total)) :=
      (inducing_pullbackTotalSpaceEmbedding (B.part k).F (B.part k).E r).continuous_iff.mpr
        (cb.prodMk (e.symm.continuous.comp (cr.prodMk ca)))
    exact cl.prodMk ar

lemma blocks (q : Y → X) (hq : Continuous q)
    (v : ∀ y, A.bundle.Fiber (q y)) (a : Y → V k) :
    Continuous (fun y => (stabilized A k).point (q y) (block A k (q y) (v y,a y))) ↔
      Continuous (fun y => A.bundle.point (q y) (v y)) ∧ Continuous a := by
  let r := A.bundle.rank.comp (⟨q,hq⟩ : C(Y,X))
  have aux (n) := at_rank (A := A) n (fun y : Level r n => ⟨q y.val,y.property⟩)
    ((hq.comp continuous_subtype_val).subtype_mk _) (fun y => v y.val) (fun y => a y.val)
  constructor
  · intro c
    exact ⟨Transport.local_rank r _ fun n => ((aux n).mp (c.comp continuous_subtype_val)).1,
      Transport.local_rank r _ fun n => ((aux n).mp (c.comp continuous_subtype_val)).2⟩
  · rintro ⟨c,h⟩
    exact Transport.local_rank r _ fun n => (aux n).mpr
      ⟨c.comp continuous_subtype_val,h.comp continuous_subtype_val⟩
end BlockPlots

def appendEquiv (l r : ℕ) : (V l × V r) ≃ₗ[ℝ] V (l+r) :=
  LinearEquiv.ofBijective NormalBundles.join ⟨NormalBundles.join_inj,by
    intro v
    refine ⟨(fun i => v (Fin.castAdd r i),fun i => v (Fin.natAdd l i)),?_⟩
    funext i
    cases i using Fin.addCases <;> simp [NormalBundles.join]⟩

def resizeEquiv {l m : ℕ} (h : l = m) : V l ≃ₗ[ℝ] V m where
  toFun := resize h
  invFun := resize h.symm
  left_inv := by subst m; exact fun _ => rfl
  right_inv := by subst m; exact fun _ => rfl
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def more (A : Oriented X) (k l : ℕ) (x : X) :
    ((stabilized A k).Fiber x × V l) ≃ₗ[ℝ] (stabilized A (k+l)).Fiber x :=
  ((block A k x).symm.prodCongr (LinearEquiv.refl ℝ (V l))).trans
    ((LinearEquiv.prodAssoc ℝ _ _ _).trans
      (((LinearEquiv.refl ℝ _).prodCongr (appendEquiv k l)).trans (block A (k+l) x)))

lemma more_apply (A : Oriented X) (x : X) (b : A.bundle.Fiber x) (a : V k) (c : V j) :
    more A k j x (block A k x (b,a),c) = block A (k+j) x (b,Fin.append a c) := by
  simp only [more,LinearEquiv.trans_apply,LinearEquiv.prodCongr_apply,
    LinearEquiv.symm_apply_apply]
  rfl

lemma more_cont {Y : Type} [TopologicalSpace Y] (q : Y → X) (hq : Continuous q)
    (v : ∀ y, (stabilized A k).Fiber (q y)) (c : Y → V j)
    (hv : Continuous fun y => (stabilized A k).point (q y) (v y)) (hc : Continuous c) :
    Continuous fun y => (stabilized A (k+j)).point (q y) (more A k j (q y) (v y,c y)) := by
  choose w hw using fun y => (block A k (q y)).surjective (v y)
  have h := (BlockPlots.blocks (A := A) q hq (fun y => (w y).1) (fun y => (w y).2)).mp
    (hv.congr fun y => congrArg _ (hw y).symm)
  have he := (appendEquiv k j).toLinearMap.continuous_of_finiteDimensional.comp (h.2.prodMk hc)
  apply ((BlockPlots.blocks (A := A) q hq (fun y => (w y).1)
    (fun y => Fin.append (w y).2 (c y))).mpr ⟨h.1,he⟩).congr
  intro y
  rw [← hw y]
  exact congrArg _ (more_apply A _ (w y).1 (w y).2 (c y)).symm

structure EndShape (F : CylinderFamily M o u v j) (R : Representative n B)
    (t : Time) (l : ℕ) where
  coord : M ≃ₜ R.M
  dim : R.b.ambient + l = d+j
  even : Even l
  empty : bd R.M = ∅
  shape : F.e t = padMap dim (R.b.emb ∘ coord)
  smooth : Smooth M R.M coord
  inverse : Smooth R.M M coord.symm

namespace EndShape
variable {l : ℕ} (E : EndShape F R t l)

lemma tangent (y : M) (a : Tangent M y) :
    derivative M (F.e t) y a =
      resize E.dim (Fin.append (derivative R.M R.b.emb (E.coord y)
        (mfderiv M.model R.M.model E.coord y a)) (0 : V l)) := by
  rw [E.shape]
  have h := pull_emb E.coord E.smooth E.inverse R.b.regular
  have hp := NormalBundles.orientedPadding.2 M _ _ h l y a
  have he : derivative M (R.b.emb ∘ E.coord) y a =
      derivative R.M R.b.emb (E.coord y) (mfderiv M.model R.M.model E.coord y a) := by
    unfold derivative
    rw [mfderiv_comp y (R.b.regular.1.mdifferentiable (by simp) _)
      ((show ContMDiff _ _ ∞ _ from E.smooth).mdifferentiable (by simp) _)]
    rfl
  rw [he] at hp
  exact (show ∀ (m : ℕ) (e : R.b.ambient + l = m),
    derivative M (padMap e (R.b.emb ∘ E.coord)) y a =
      resize e (Fin.append (derivative R.M R.b.emb (E.coord y)
        (mfderiv M.model R.M.model E.coord y a)) (0 : V l)) from
          by rintro _ rfl; exact hp) _ E.dim

def split (E : EndShape F R t l) : V (d+j) ≃ₗ[ℝ] (V R.b.ambient × V l) :=
  (resizeEquiv E.dim).symm.trans (appendEquiv _ _).symm

lemma pairing (v : V R.b.ambient) (w : V (d+j)) :
    Frames.pairing (resize E.dim (Fin.append v (0 : V l))) w =
      Frames.pairing v (E.split w).1 := by
  obtain ⟨⟨a,b⟩,hab⟩ := E.split.symm.surjective w
  rw [← hab,LinearEquiv.apply_symm_apply]
  change Frames.pairing _ (resize E.dim (Fin.append a b)) = Frames.pairing v a
  have hr {m n : ℕ} (e : m = n) (x y : V m) :
      Frames.pairing (resize e x) (resize e y) = Frames.pairing x y := by subst n; rfl
  rw [hr,NormalBundles.pairing_append]
  simp [Frames.pairing]

lemma normal_iff (y : M) (w : V (d+j)) :
    w ∈ spatialNormal F (t,y) ↔ (E.split w).1 ∈ normal R.M R.b.emb (E.coord y) := by
  change w ∈ normal M (F.e t) y ↔ _
  rw [normal,normal,NormalBundles.test,NormalBundles.test]
  simp_rw [E.tangent,E.pairing]
  refine ⟨?_,fun h a => h _⟩
  intro h b
  have hd := (show ContMDiff M.model R.M.model ∞ E.coord from E.smooth).mdifferentiable
    (by simp) y
  have hi := (show ContMDiff R.M.model M.model ∞ E.coord.symm from E.inverse).mdifferentiable
    (by simp) (E.coord y)
  have eq := mfderiv_comp_of_eq hd hi (E.coord.symm_apply_apply y)
  have aux : E.coord ∘ E.coord.symm = id := funext E.coord.apply_symm_apply
  rw [aux,mfderiv_id,E.coord.symm_apply_apply] at eq
  have hb := DFunLike.congr_fun eq b
  change b = mfderiv M.model R.M.model E.coord y
    (mfderiv R.M.model M.model E.coord.symm (E.coord y) b) at hb
  rw [hb]
  exact h _

def normalEquiv (y : M) : spatialNormal F (t,y) ≃ₗ[ℝ]
    (normal R.M R.b.emb (E.coord y) × V l) where
  toFun w := (⟨(E.split w.val).1,(E.normal_iff y _).mp w.property⟩,(E.split w.val).2)
  invFun p := ⟨E.split.symm (p.1.val,p.2),by
    rw [E.normal_iff,LinearEquiv.apply_symm_apply]; exact p.1.property⟩
  left_inv w := Subtype.ext (E.split.symm_apply_apply w.val)
  right_inv p := by
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst (E.split.apply_symm_apply (p.1.val,p.2)))
    · exact congrArg (fun z : V R.b.ambient × V l => z.2) (E.split.apply_symm_apply (p.1.val,p.2))
  map_add' a b := Prod.ext (Subtype.ext (congrArg Prod.fst (map_add E.split a.val b.val)))
    (congrArg (fun z : V R.b.ambient × V l => z.2) (map_add E.split a.val b.val))
  map_smul' r a := Prod.ext (Subtype.ext (congrArg Prod.fst (map_smul E.split r a.val)))
    (congrArg (fun z : V R.b.ambient × V l => z.2) (map_smul E.split r a.val))

def identify (y : M) : spatialNormal F (t,y) ≃ₗ[ℝ]
    (stabilized B (R.b.extra+l)).Fiber (R.f (E.coord y)) :=
  (E.normalEquiv y).trans (((R.b.iso (E.coord y)).prodCongr (LinearEquiv.refl ℝ _)).trans
    (more B _ _ _))

lemma identify_val (y : M) (b : B.bundle.Fiber (R.f (E.coord y)))
    (a : V R.b.extra) (c : V l) :
    ((E.identify y).symm (block B (R.b.extra+l) (R.f (E.coord y))
      (b,Fin.append a c))).val =
      resize E.dim (Fin.append ((R.b.iso (E.coord y)).symm
        (block B R.b.extra (R.f (E.coord y)) (b,a))).val c) := by
  rw [← more_apply]
  simp only [identify,LinearEquiv.symm_trans_apply,LinearEquiv.symm_apply_apply]
  rfl

lemma identify_cont {Z : Type} [TopologicalSpace Z] (y : Z → M)
    (w : ∀ z, spatialNormal F (t,y z)) (hy : Continuous y)
    (hw : Continuous fun z => (w z).val) :
    Continuous fun z => (stabilized B (R.b.extra+l)).point (R.f (E.coord (y z)))
      (E.identify (y z) (w z)) := by
  have hs := E.split.toLinearMap.continuous_of_finiteDimensional.comp hw
  have hc := E.coord.continuous.comp hy
  exact more_cont (A := B) _ (R.f.continuous.comp hc)
    (fun z => R.b.iso _ ((E.normalEquiv (y z) (w z)).1))
    (fun z => (E.normalEquiv (y z) (w z)).2)
    (R.b.forward.comp ((hc.prodMk hs.fst).subtype_mk
      (fun z => (E.normal_iff _ _).mp (w z).property))) hs.snd
end EndShape

def SpatialBundle.equiv (U : SpatialBundle F) (p : Time × M) :
    U.W.E p ≃ₗ[ℝ] spatialNormal F p :=
  (LinearEquiv.ofInjective (U.inc.i p) (U.inc.inj p)).trans (LinearEquiv.ofEq _ _ (U.image p))

structure Rim (U : SpatialBundle F) (t : Time) where
  i : ∀ y : M, U.W.E (t,y) →ₗ[ℝ] (ℕ → ℝ)
  inj : ∀ y, Function.Injective (i y)
  cont : ∀ {Z : Type} [TopologicalSpace Z] (y : Z → M)
    (w : ∀ z, U.W.E (t,y z)), Continuous y →
      Continuous (fun z => (⟨(t,y z),w z⟩ : U.W.Total)) → Continuous fun z => i (y z) (w z)
  finite : ∃ n, ∀ y w j, n ≤ j → i y w j = 0

namespace EndShape
variable {l : ℕ} (E : EndShape F R t l) (U : SpatialBundle F)
  (b : Display (stabilized B (R.b.extra+l)) Unit)

def rim (E : EndShape F R t l) (U : SpatialBundle F)
    (b : Display (stabilized B (R.b.extra+l)) Unit) : Rim U t where
  i y := (b.map () (R.f (E.coord y))).comp
    ((U.equiv _).trans (E.identify y)).toLinearMap
  inj y := (b.inj () _).comp ((U.equiv _).trans (E.identify y)).injective
  cont y w hy hw :=
    (b.cont (fun _ => ()) _ _ continuous_const
      (R.f.continuous.comp (E.coord.continuous.comp hy))).mp
        (E.identify_cont y (fun z => U.equiv _ (w z)) hy (U.inc.cont.comp hw))
  finite := by
    obtain ⟨n,hn⟩ := b.finite
    exact ⟨n,fun y w => hn () _ _⟩

lemma rim_range (y : M) :
    LinearMap.range ((E.rim U b).i y) = LinearMap.range (b.map () (R.f (E.coord y))) :=
  LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr
    ((U.equiv _).trans (E.identify y)).surjective)
end EndShape

namespace Rim
variable {U : SpatialBundle F}

lemma slice (a : Rim U t) (i : Maps U.W Unit) (h : ∀ y, i () (t,y) = a.i y) :
    ContinuousOn (fun z : Unit × U.W.Total => i z.1 z.2.1 z.2.2)
      ((VectorSpec.base U.W) ⁻¹' {z | z.2.1 = t}) := by
  let Z := {z : Unit × U.W.Total // z.2.1.1 = t}
  let y (z : Z) := z.val.2.1.2
  have aux (z : Z) : ∃ w : U.W.E (t,y z),
      (⟨(t,y z),w⟩ : U.W.Total) = z.val.2 ∧ a.i (y z) w = i z.val.1 z.val.2.1 z.val.2.2 := by
    obtain ⟨⟨⟨⟩,⟨⟨s,x⟩,w⟩⟩,hs⟩ := z
    change s = t at hs
    subst s
    exact ⟨w,rfl,DFunLike.congr_fun (h x).symm w⟩
  choose w hw he using aux
  have cp : Continuous (fun z : Z => z.val.2) := continuous_subtype_val.snd
  have cy : Continuous y := ((FiberBundle.continuous_proj U.W.F U.W.E).comp cp).snd
  rw [continuousOn_iff_continuous_domRestrict]
  exact (a.cont y w cy (cp.congr fun z => (hw z).symm)).congr he

lemma join (a : Rim U 0) (b : Rim U 1) :
    ∃ i : Maps U.W Unit, ValidOn U.W {z | z.2.1 = 0 ∨ z.2.1 = 1} i ∧
      (∀ y, i () (0,y) = a.i y) ∧ ∀ y, i () (1,y) = b.i y := by
  let i : Maps U.W Unit := fun _ p =>
    if h : p.1 = 0 then (by rw [← Prod.eta p,h]; exact a.i p.2)
    else if g : p.1 = 1 then (by rw [← Prod.eta p,g]; exact b.i p.2)
    else 0
  have h0 (y) : i () (0,y) = a.i y := by simp [i]
  have h1 (y) : i () (1,y) = b.i y := by simp [i]
  obtain ⟨n,hn⟩ := a.finite
  obtain ⟨m,hm⟩ := b.finite
  refine ⟨i,⟨?_,?_,max n m,?_⟩,h0,h1⟩
  · exact ContinuousOn.union_of_isClosed (a.slice i h0) (b.slice i h1)
      ((isClosed_eq continuous_snd.fst continuous_const).preimage (VectorPaths.bc U.W))
      ((isClosed_eq continuous_snd.fst continuous_const).preimage (VectorPaths.bc U.W))
  · rintro ⟨⟩ ⟨s,y⟩ (hs|hs) <;> change s = _ at hs <;> subst s
    · rw [h0]; exact a.inj _
    · rw [h1]; exact b.inj _
  · rintro ⟨⟩ ⟨s,y⟩ (hs|hs) v j hj <;> change s = _ at hs <;> subst s
    · rw [h0]; exact hn _ _ _ ((le_max_left _ _).trans hj)
    · rw [h1]; exact hm _ _ _ ((le_max_right _ _).trans hj)
end Rim

def Preserves (A B : Oriented X) (k l : ℕ)
    (iso : (stabilized A k).Iso (stabilized B l)) : Prop :=
  ∀ x, ∃ h : (A.bundle.part (A.bundle.rank x)).rank + k =
      (B.bundle.part (B.bundle.rank x)).rank + l,
    let a := ((blockFrame A k x).map (Transport.fiberIso iso x)).reindex
      ((finSumFinEquiv.trans (finCongr h)).trans finSumFinEquiv.symm)
    chartSign A x = polarity (((blockFrame B l x).toMatrix a).det) * chartSign B x

def identityStable (A : Oriented X) (k : ℕ) : StableIso A A where
  left := k
  right := k
  iso := ⟨⟨fun _ => LinearMap.id, (continuous_id.congr fun z =>
    (Transport.point_vector _ z).symm)⟩,⟨fun _ => LinearMap.id, (continuous_id.congr fun z =>
    (Transport.point_vector _ z).symm)⟩,fun _ _ => rfl,fun _ _ => rfl⟩
  oriented x := by
    refine ⟨rfl,?_⟩
    intro a
    have e : a = blockFrame A k x := by
      ext i : 1
      simp [a,Transport.fiberIso]
      rfl
    rw [e]
    have aux {J V : Type} [Fintype J] [DecidableEq J] [AddCommGroup V] [Module ℝ V]
        (b : Module.Basis J ℝ V) (s : ℝ) : s = polarity (b.toMatrix b).det * s := by
      rw [b.toMatrix_self]; simp [polarity]
    exact aux (blockFrame A k x) _

lemma inv_transfer {Y : Type} [TopologicalSpace Y] {E H : PlaneBundle ℝ Y}
    (iso : E.Iso H) (a : Display E Time) (b : Display H Unit) (t : Time)
    (eq : ∀ x v, a.map t x (iso.inv.linear x v) = b.map () x v)
    {x y : Y} (h : x = y) (v : H.Fiber y) :
    ∃ z : E.Fiber x, HEq z (iso.inv.linear y v) ∧ a.map t x z = b.map () y v := by
  subst x
  exact ⟨_,HEq.rfl,eq _ _⟩

structure Matches (Q : Spatial F A k) {l : ℕ} (E : EndShape F R t l)
    (iso : (stabilized A k).Iso (stabilized B (R.b.extra+l))) : Prop where
  label : ∀ y, Q.label (t,y) = R.f (E.coord y)
  agree : ∀ y (v : (stabilized B (R.b.extra+l)).Fiber (R.f (E.coord y))),
    ∃ z : (stabilized A k).Fiber (Q.label (t,y)),
      HEq z (iso.inv.linear (R.f (E.coord y)) v) ∧
      Q.q (t,y) z = ((E.identify y).symm v).val

def endData {l : ℕ} (E : EndShape F R t l)
    (iso : (stabilized A k).Iso (stabilized B (R.b.extra+l)))
    (h : Matches Q E iso) (ho : Preserves A B _ _ iso) : EndData Q R t where
  tr := ⟨_,_,iso,ho⟩
  pad := l
  even := E.even
  src := rfl
  dst := rfl
  dim := E.dim
  coord := E.coord
  empty := E.empty
  shape := congrFun E.shape
  lbl := h.label
  value y b a c := by
    obtain ⟨z,hz,eq⟩ := h.agree y (block B _ _ (b,Fin.append a c))
    exact ⟨z,hz,eq.trans (E.identify_val y b a c)⟩

lemma matches_of_display {l : ℕ} (E : EndShape F R t l)
    (U : SpatialBundle F) (a : Display (stabilized A k) Time)
    (b : Display (stabilized B (R.b.extra+l)) Unit) (c : Family U.W Unit)
    (f : C(Time × M,X))
    (h : ∀ p, LinearMap.range (a.map p.1 (f p)) = LinearMap.range (c.j () p))
    (iso : (stabilized A k).Iso (stabilized B (R.b.extra+l)))
    (eq : ∀ x v, a.map t x (iso.inv.linear x v) = b.map () x v)
    (hc : ∀ y, c.j () (t,y) = (E.rim U b).i y)
    (hf : ∀ y, f (t,y) = R.f (E.coord y)) :
    Matches (spatialOfDisplay U a c f h) E iso := by
  refine ⟨hf,?_⟩
  intro y v
  obtain ⟨z,hz,he⟩ := inv_transfer iso a b t eq (hf y) v
  let w := (E.identify y).symm v
  let r := (U.equiv (t,y)).symm w
  refine ⟨z,hz,(spatial_value U a c f h (t,y) z r ?_).trans
    (congrArg Subtype.val ((U.equiv (t,y)).apply_symm_apply w))⟩
  rw [hc]
  change _ = b.map () _ (E.identify y (U.equiv _ ((U.equiv _).symm ((E.identify y).symm v))))
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  exact he

lemma endIso_inv {Y : Type} [TopologicalSpace Y] {E H : PlaneBundle ℝ Y}
    (a : Display E Time) (b : Display H Unit)
    (h : ∀ x, LinearMap.range (a.map 1 x) = LinearMap.range (b.map () x))
    (x : Y) (v : H.Fiber x) :
    a.map 1 x ((endIso a b h).inv.linear x v) = b.map () x v := by
  let L := via _ _ (a.inj 1 x) (b.inj () x) (h x)
  exact (via_apply _ _ _ _ (h x) (L.symm v)).symm.trans
    (congrArg (b.map () x) (L.apply_symm_apply v))

lemma stage_rank {r m : ℕ} (s : Stage A n k m) (h : m = n+r) (x : X) :
    (stabilized A k).rank x = r := by
  have he : A.bundle.rank x + k = r := Nat.add_left_cancel ((s.size x).symm.trans h)
  change Module.finrank ℝ ((A.bundle.part (A.bundle.rank x)).F × V k) = r
  rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin]
  exact (congrArg (· + k) (A.bundle.dimension _)).trans he

lemma SpatialBundle.rank (U : SpatialBundle F) {r : ℕ} (h : d+j = M.dim+r) (y : M) :
    U.W.rank = r := by
  have he := (VectorBundle.continuousLinearEquivAt ℝ U.W.F U.W.E (0,y)).symm.toLinearEquiv
  exact (he.trans (U.equiv _)).finrank_eq.trans (spatialRank F h _)

lemma spatial_comparison {S : Representative n A} {p q : ℕ}
    (P : EndShape F S 0 p) (T : EndShape F R 1 q)
    (hn : M.dim = n) (desc : Descent) (e : M ≃ₕ X)
    (he : ∀ y, e y = S.f (P.coord y))
    (g : C(M,X)) (hg : ∀ y, g y = R.f (T.coord y)) (m : Path e.toFun g)
    [Nonempty M] :
    ∃ (Q : Spatial F A (S.b.extra+p))
      (iso : (stabilized A (S.b.extra+p)).Iso (stabilized B (R.b.extra+q))),
      Matches Q P (identityStable A _).iso ∧ Matches Q T iso := by
  have s := stage_pad S P.dim P.even
  have r := stage_pad R T.dim T.even
  have hd := s.size (Classical.arbitrary X)
  have hd := hd.trans (congrArg (· + (A.bundle.rank (Classical.arbitrary X) + (S.b.extra+p))) hn.symm)
  obtain ⟨U⟩ := Moving.bundle_exists F hd
  have h : d+j = n+U.W.rank := by rw [U.rank hd (Classical.arbitrary M)]; exact s.size _
  obtain ⟨a,u,ha,lift⟩ := display_exists _ _ (stage_rank s h)
  obtain ⟨b,v,hb,_⟩ := display_exists _ _ (stage_rank r h)
  obtain ⟨i,valid,h0,h1⟩ := Rim.join (P.rim U a) (T.rim U b)
  obtain ⟨f,f0,f1,⟨L⟩⟩ := extend desc U e m a b u v ha hb lift i valid
    (fun y => by rw [h0,P.rim_range,he]) (fun y => by rw [h1,T.rim_range,hg])
  refine ⟨spatialOfDisplay U L.L L.c f L.along,endIso L.L b L.finish,?_,?_⟩
  · exact matches_of_display P U L.L a L.c f L.along (identityStable A _).iso
      (fun x w => DFunLike.congr_fun (L.start x) w)
      (fun y => (L.atZero y).trans (h0 y)) (fun y => (f0 y).trans (he y))
  · exact matches_of_display T U L.L b L.c f L.along _ (endIso_inv _ _ _)
      (fun y => (L.atOne y).trans (h1 y)) (fun y => (f1 y).trans (hg y))

/-- The orientation criterion for the constructed comparison. -/
def OrientationCriterion : Prop :=
  ∀ {n : ℕ} {X : TopCat.{0}} [CompactSpace X] [ConnectedSpace X] [T2Space X]
    {A B : Oriented X} (S : Representative n A) (R : Representative n B)
    [ConnectedSpace S.M] [CompactSpace S.M] (D : S.M ≃ₜ R.M)
    (G : Common S R D) (P : EndShape G.F S 0 G.p) (T : EndShape G.F R 1 G.q),
    (∀ y, P.coord y = y) → (∀ y, T.coord y = D y) →
    (∀ y (b : Frame S.M y), ∃ a : Frame R.M (D y),
      (∀ i, a (Fin.cast (S.dim.trans R.dim.symm) i) =
        mfderiv S.M.model R.M.model D y (b i)) ∧
      R.o.sign (D y) a = S.o.sign y b) →
    ∀ (Q : Spatial G.F A (S.b.extra+G.p))
      (iso : (stabilized A (S.b.extra+G.p)).Iso (stabilized B (R.b.extra+G.q))),
      Matches Q P (identityStable A _).iso → Matches Q T iso →
      Preserves A B _ _ iso

theorem compare_of_orientation (criterion : OrientationCriterion) : compareType := by
  intro desc n X _ _ _ z R S _ _ hR hS he D hd hi hh sign
  have := S.rep.compact
  obtain ⟨e,he⟩ := he
  obtain ⟨G⟩ := common S.rep R.rep D hd hi hS
  let P : EndShape G.F S.rep 0 G.p :=
    ⟨Homeomorph.refl _,G.sp,G.ep,hS,G.start,contMDiff_id,contMDiff_id⟩
  let T : EndShape G.F R.rep 1 G.q := ⟨D,G.rq,G.eq,hR,G.finish,hd,hi⟩
  let g := R.rep.f.comp (⟨D,D.continuous⟩ : C(S.rep.M,R.rep.M))
  have hom : Homotopic e.toFun g := by rw [he]; exact hh.symm
  obtain ⟨H⟩ := hom
  let m : Path e.toFun g :=
    ⟨H.curry,ContinuousMap.ext H.apply_zero,ContinuousMap.ext H.apply_one⟩
  obtain ⟨Q,iso,a,b⟩ := spatial_comparison P T S.rep.dim desc e
    (fun y => DFunLike.congr_fun he y) g (fun _ => rfl) m
  exact glue R S S.rep.dim (stage_pad S.rep G.sp G.ep) Q
    (endData P _ a (identityStable S.ξ _).oriented)
    (endData T iso b (criterion S.rep R.rep D G P T (fun _ => rfl) (fun _ => rfl) sign Q iso a b))

namespace Signs
open Module
variable {r : ℕ} {E H : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup H] [Module ℝ H]

abbrev Fr (r : ℕ) (E : Type) [AddCommGroup E] [Module ℝ E] := Basis (Fin r) ℝ E

def rel (a b : Fr r E) := polarity (a.toMatrix b).det

lemma chain (a b c : Fr r E) : rel a c = rel a b * rel b c := by
  unfold rel
  rw [← a.toMatrix_mul_toMatrix b c,Matrix.det_mul,
    NormalBundles.pol_mul (NormalBundles.nz _ _) (NormalBundles.nz _ _)]

lemma mapped (a b : Fr r E) (f : E ≃ₗ[ℝ] H) : rel (a.map f) (b.map f) = rel a b := by
  unfold rel
  congr 2
  ext i j
  simp [Basis.toMatrix_apply]

lemma self (a : Fr r E) : rel a a = 1 := by
  simp [rel,Basis.toMatrix_self,polarity]

lemma unit_rel (a b : Fr r E) : |rel a b| = 1 := by
  unfold rel polarity
  split <;> simp

lemma unit_chart (A : Oriented X) (x : X) : |chartSign A x| = 1 := by
  unfold chartSign
  dsimp
  split <;> simp

lemma sq {a : ℝ} (h : |a| = 1) : a*a = 1 := by
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h with h|h <;> simp [h]

def Ref (A : Oriented X) (k r : ℕ)
    (h : ∀ x, (A.bundle.part (A.bundle.rank x)).rank+k = r) (x : X) :
    Fr r ((stabilized A k).Fiber x) :=
  (blockFrame A k x).reindex (finSumFinEquiv.trans (finCongr (h x)))

variable {Y : Type} [TopologicalSpace Y]
open PlaneBundle Bundle

def sign (A : Oriented X) (k r : ℕ)
    (h : ∀ x, (A.bundle.part (A.bundle.rank x)).rank+k = r) (x : X)
    (b : Fr r ((stabilized A k).Fiber x)) :=
  rel (Ref A k r h x) b * chartSign A x

lemma at_ref (A : Oriented X) (k r : ℕ)
    (h : ∀ x, (A.bundle.part (A.bundle.rank x)).rank+k = r) (x : X) :
    sign A k r h x (Ref A k r h x) = chartSign A x := by
  rw [sign,self,one_mul]

def localFrame (A : Oriented X) {n : ℕ} (a x : Level A.bundle.rank n)
    (hx : x ∈ (chart (A.bundle.part n) a).baseSet) :
    Fr (A.bundle.part n).rank (A.bundle.Fiber x.val) :=
  (finBasis ℝ (A.bundle.part n).F).map
    (((chart (A.bundle.part n) a).continuousLinearEquivAt ℝ x hx).symm.toLinearEquiv.trans
      (Transport.atLevel A.bundle n x).symm)

def localBlock (A : Oriented X) {n : ℕ} (a x : Level A.bundle.rank n)
    (hx : x ∈ (chart (A.bundle.part n) a).baseSet)
    (e : (A.bundle.part n).rank+k = r) : Fr r ((stabilized A k).Fiber x.val) :=
  (((localFrame A a x hx).prod (Pi.basisFun ℝ (Fin k))).map (block A k x.val)).reindex
    (finSumFinEquiv.trans (finCongr e))

lemma chart_matrix {m k : ℕ} {D : Type} [AddCommGroup D] [Module ℝ D]
    (a : Fr m E) (u v : E ≃ₗ[ℝ] H) (f : (H × V k) ≃ₗ[ℝ] D)
    (i : (Fin m ⊕ Fin k) ≃ Fin r) :
    let b := Pi.basisFun ℝ (Fin k)
    let p := (((a.map u).prod b).map f).reindex i
    let q := (((a.map v).prod b).map f).reindex i
    (p.toMatrix q).submatrix i i =
      Matrix.fromBlocks (LinearMap.toMatrix a a (v.trans u.symm).toLinearMap)
        0 0 (1 : Square k) := by
  intro b p q
  ext x y
  cases x <;> cases y <;> simp [p,q,b,Matrix.submatrix_apply,Basis.toMatrix_apply,
    LinearMap.toMatrix_apply,Matrix.one_apply,Pi.single_apply]

lemma local_sign (A : Oriented X) {n : ℕ} (a x : Level A.bundle.rank n)
    (hx : x ∈ (chart (A.bundle.part n) a).baseSet)
    (e : (A.bundle.part n).rank+k = r)
    (h : ∀ x, (A.bundle.part (A.bundle.rank x)).rank+k = r) :
    sign A k r h x.val (localBlock A a x hx e) =
      if (A.orientation n).sign a ⟨x,hx⟩ then 1 else -1 := by
  obtain ⟨x,hx'⟩ := x
  subst n
  let W := A.bundle.part (A.bundle.rank x)
  let y : Level A.bundle.rank (A.bundle.rank x) := ⟨x,rfl⟩
  let hy := FiberBundle.mem_baseSet_trivializationAt W.F W.E y
  let L := (chart W a).coordChangeL ℝ (chart W y) y
  let i := finSumFinEquiv.trans (finCongr e)
  let C := (Ref A k r h x).toMatrix (localBlock A a y hx e)
  have mat : C.submatrix i i = Matrix.fromBlocks
      (LinearMap.toMatrix (finBasis ℝ W.F) (finBasis ℝ W.F) L.toLinearEquiv.toLinearMap)
      0 0 (1 : Square k) := by
    unfold L
    rw [← Trivialization.comp_continuousLinearEquivAt_eq_coord_change _ _ ⟨hx,hy⟩]
    exact chart_matrix (finBasis ℝ W.F)
      ((chart W y).continuousLinearEquivAt ℝ y hy).symm.toLinearEquiv
      ((chart W a).continuousLinearEquivAt ℝ y hx).symm.toLinearEquiv (block A k x) i
  have det : C.det = LinearMap.det L.toLinearEquiv.toLinearMap := by
    rw [← Matrix.det_submatrix_equiv_self i,mat,Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one,mul_one,LinearMap.det_toMatrix (finBasis ℝ W.F)]
  change polarity C.det * (if (A.orientation _).sign y ⟨y,hy⟩ then 1 else -1) = _
  rw [det]
  have t := (A.orientation _).compatible a y y hx hy
  change _ = (if (A.orientation _).sign a ⟨y,hx⟩ then 1 else -1)
  have aux (u v : Bool) (z : ℝ) (t : u = v ↔ 0 < z) :
      polarity z * (if v then 1 else -1) = (if u then 1 else -1) := by
    unfold polarity
    by_cases h : 0 < z
    · rw [ite_eq_left h,t.mpr h]; simp
    · have ne := mt t.mp h
      rw [ite_eq_right h]
      cases u <;> cases v <;> simp_all
  exact aux _ _ _ t

lemma local_plots (A : Oriented X) {n : ℕ} (a : Level A.bundle.rank n)
    (q : Y → Level A.bundle.rank n) (hq : Continuous q)
    (hq' : ∀ y, q y ∈ (chart (A.bundle.part n) a).baseSet)
    (e : (A.bundle.part n).rank+k = r) :
    let L := fun y => localBlock A a (q y) (hq' y) e
    (∀ i, Continuous fun y => (stabilized A k).point (q y).val (L y i)) ∧
    ∀ v : ∀ y, (stabilized A k).Fiber (q y).val,
      Continuous (fun y => (stabilized A k).point (q y).val (v y)) →
      ∀ i, Continuous fun y => (L y).repr (v y) i := by
  intro L
  let W := A.bundle.part n
  let b := finBasis ℝ W.F
  let t := chart W a
  let f := finSumFinEquiv.trans (finCongr e)
  have hp := continuous_subtype_val.comp hq
  have cl (i) : Continuous fun y => A.bundle.point (q y).val
      (localFrame A a (q y) (hq' y) i) := by
    rw [Transport.level_cont A.bundle n q]
    have hv := t.continuousOn_symm.comp_continuous (hq.prodMk (continuous_const (y := b i)))
      (fun y => ⟨hq' y,Set.mem_univ _⟩)
    apply hv.congr
    intro y
    simp [localFrame,Trivialization.continuousLinearEquivAt_symm_apply,b,t,W]; rfl
  constructor
  · intro i
    obtain ⟨i,rfl⟩ := f.surjective i
    simp only [L,localBlock,f,Basis.reindex_apply,Equiv.symm_apply_apply,Basis.map_apply]
    cases i with
    | inl i =>
      simp only [Basis.prod_apply,Sum.elim_inl,Function.comp_apply,LinearMap.inl_apply]
      exact (BlockPlots.blocks (A := A) _ hp _ _).mpr ⟨cl i,continuous_const⟩
    | inr i =>
      simp only [Basis.prod_apply,Sum.elim_inr,Function.comp_apply,LinearMap.inr_apply]
      apply (BlockPlots.blocks (A := A) _ hp _ _).mpr
      refine ⟨?_,continuous_const⟩
      apply (Transport.level_cont A.bundle n q (fun _ => 0)).mpr
      simp only [map_zero]
      exact (Trivialization.continuous_zeroSection (R := ℝ) (F := W.F) (E := W.E)).comp hq
  · intro v hv i
    let w y := (block A k (q y).val).symm (v y)
    have c := (BlockPlots.blocks (A := A) _ hp (fun y => (w y).1) (fun y => (w y).2)).mp
      (hv.congr fun y => congrArg _ ((block A k (q y).val).apply_symm_apply (v y)).symm)
    obtain ⟨i,rfl⟩ := f.surjective i
    cases i with
    | inl i =>
      have h := (Transport.level_cont A.bundle n q (fun y => (w y).1)).mp c.1
      have g := (t.continuousOn.comp_continuous h (fun y => t.mem_source.mpr (hq' y))).snd
      apply ((b.coord i).continuous_of_finiteDimensional.comp g).congr
      intro y
      simp [L,localBlock,localFrame,f,w,t,b,W,Trivialization.continuousLinearEquivAt_apply]; rfl
    | inr i =>
      apply ((continuous_apply i).comp c.2).congr
      intro y
      simp [L,localBlock,f,w]

lemma window (A : Oriented X) (k r : ℕ)
    (h : ∀ x, (A.bundle.part (A.bundle.rank x)).rank+k = r)
    (p : Y → X) (hp : Continuous p) (y : Y) :
    ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧
      ∃ L : ∀ z : U, Fr r ((stabilized A k).Fiber (p z.val)),
        (∀ i, Continuous fun z : U => (stabilized A k).point (p z.val) (L z i)) ∧
        Continuous (fun z : U => sign A k r h (p z.val) (L z)) ∧
        ∀ v : ∀ z : U, (stabilized A k).Fiber (p z.val),
          Continuous (fun z : U => (stabilized A k).point (p z.val) (v z)) →
          ∀ i, Continuous fun z : U => (L z).repr (v z) i := by
  let n := A.bundle.rank (p y)
  have hr (x : X) : A.bundle.rank x = n :=
    Nat.add_right_cancel (by rw [← A.bundle.dimension (A.bundle.rank x),← A.bundle.dimension n]
                             exact (h x).trans (h (p y)).symm : A.bundle.rank x+k = n+k)
  let q := levelMap A.bundle hr ∘ p
  have cq := (levelMap A.bundle hr).continuous.comp hp
  let a := q y
  let U := q ⁻¹' (chart (A.bundle.part n) a).baseSet
  have hu (z : U) : q z.val ∈ (chart (A.bundle.part n) a).baseSet := z.property
  have c := cq.comp (continuous_subtype_val (p := fun x => x ∈ U))
  have hz := local_plots A a (fun z : U => q z.val) c hu (h (p y))
  refine ⟨U,(chart (A.bundle.part n) a).open_baseSet.preimage cq,
    FiberBundle.mem_baseSet_trivializationAt _ _ _,_,hz.1,?_,hz.2⟩
  have cb := ((A.orientation n).sign a).continuous.comp (c.subtype_mk hu)
  let s (b : Bool) : ℝ := if b then 1 else -1
  exact ((continuous_of_discreteTopology (f := s)).comp cb).congr fun z =>
    (local_sign A a (q z.val) (hu z) (h (p y)) h).symm

lemma sign_cont (A : Oriented X) (k r : ℕ)
    (h : ∀ x, (A.bundle.part (A.bundle.rank x)).rank+k = r)
    (p : Y → X) (hp : Continuous p)
    (b : ∀ y, Fr r ((stabilized A k).Fiber (p y)))
    (hb : ∀ i, Continuous fun y => (stabilized A k).point (p y) (b y i)) :
    Continuous fun y => sign A k r h (p y) (b y) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  obtain ⟨U,ho,hy,L,_,cl,hc⟩ := window A k r h p hp y
  apply ContinuousOn.continuousAt _ (ho.mem_nhds hy)
  rw [continuousOn_iff_continuous_domRestrict]
  have cm : Continuous (fun z : U => (L z).toMatrix (b z.val)) := by
    apply continuous_matrix
    intro i j
    exact hc (fun z => b z.val j) ((hb j).comp continuous_subtype_val) i
  have cr : Continuous fun z : U => rel (L z) (b z.val) :=
    continuous_iff_continuousAt.mpr fun z =>
      (NormalBundles.pol_cont (NormalBundles.nz (L z) (b z.val))).comp (f := fun w => ((L w).toMatrix (b w.val)).det) cm.matrix_det.continuousAt
  apply (cr.mul cl).congr
  intro z
  change rel _ _ * sign _ _ _ _ _ _ = sign A k r h (p z.val) (b z.val)
  unfold sign
  rw [chain (Ref A k r h (p z.val)) (L z) (b z.val)]
  ring

lemma unit_sign (A : Oriented X) (k r : ℕ)
    (h : ∀ x, (A.bundle.part (A.bundle.rank x)).rank+k = r) (x : X)
    (a : Fr r ((stabilized A k).Fiber x)) : |sign A k r h x a| = 1 := by
  rw [sign,abs_mul,unit_rel,unit_chart,one_mul]

lemma sign_change (A : Oriented X) (k r : ℕ)
    (h : ∀ x, (A.bundle.part (A.bundle.rank x)).rank+k = r) (x : X)
    (a b : Fr r ((stabilized A k).Fiber x)) :
    sign A k r h x b = rel a b * sign A k r h x a := by
  unfold sign
  rw [chain _ a b]
  ring

lemma propagate [PreconnectedSpace Y] (A : Oriented X) (k r : ℕ)
    (h : ∀ x, (A.bundle.part (A.bundle.rank x)).rank+k = r)
    (p : Y → X) (hp : Continuous p)
    (s : ∀ y, Fr r ((stabilized A k).Fiber (p y)) → ℝ)
    (unit : ∀ y b, |s y b| = 1)
    (change : ∀ y a b, s y b = rel a b * s y a)
    (cont : ∀ U : Set Y,
      ∀ b : ∀ z : U, Fr r ((stabilized A k).Fiber (p z.val)),
        (∀ i, Continuous fun z : U => (stabilized A k).point (p z.val) (b z i)) →
        Continuous fun z : U => s z.val (b z))
    (y : Y) (initial : s y (Ref A k r h (p y)) = chartSign A (p y)) :
    ∀ z, s z (Ref A k r h (p z)) = chartSign A (p z) := by
  let f z := s z (Ref A k r h (p z)) * chartSign A (p z)
  have un (z) : |f z| = 1 := by unfold f; rw [abs_mul,unit,unit_chart,one_mul]
  have cf : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro z
    obtain ⟨U,ho,hz,L,hl,cl,_⟩ := window A k r h p hp z
    apply ContinuousOn.continuousAt _ (ho.mem_nhds hz)
    rw [continuousOn_iff_continuous_domRestrict]
    apply ((cont U L hl).mul cl).congr
    intro w
    let a := Ref A k r h (p w.val)
    change s w.val (L w) * (rel a (L w) * chartSign A _) = s w.val a * chartSign A _
    rw [change _ a (L w)]
    linear_combination s w.val a * chartSign A (p w.val) * sq (unit_rel a (L w))
  have fy : f y = 1 := by unfold f; rw [initial,sq (unit_chart _ _)]
  intro z
  have fz : f z = 1 := by
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (un z) with e|e
    · exact e
    obtain ⟨w,_,hw⟩ := isPreconnected_univ.intermediate_value
      (Set.mem_univ z) (Set.mem_univ y) cf.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (f z) (f y) by rw [e,fy]; constructor <;> norm_num)
    have := un w
    simp [hw] at this
  calc
    _ = f z * chartSign A (p z) := by unfold f; rw [mul_assoc,sq (unit_chart _ _),mul_one]
    _ = _ := by rw [fz,one_mul]

lemma iso_sign {l : ℕ} [ConnectedSpace X]
    (h : ∀ x, (A.bundle.part (A.bundle.rank x)).rank+k = r)
    (g : ∀ x, (B.bundle.part (B.bundle.rank x)).rank+l = r)
    (iso : (stabilized A k).Iso (stabilized B l)) (x : X)
    (initial : sign B l r g x ((Ref A k r h x).map (Transport.fiberIso iso x)) = chartSign A x) :
    Preserves A B k l iso := by
  let s (x : X) (b : Fr r ((stabilized A k).Fiber x)) :=
    sign B l r g x (b.map (Transport.fiberIso iso x))
  have ch (z) (a b : Fr r ((stabilized A k).Fiber z)) :
      s z b = rel a b * s z a := by
    unfold s
    rw [sign_change _ _ _ _ _ (a.map _) (b.map _),mapped]
  have c (U : Set X) (b : ∀ z : U, Fr r ((stabilized A k).Fiber z.val))
      (hb : ∀ i, Continuous fun z : U => (stabilized A k).point z.val (b z i)) :
      Continuous fun z : U => s z.val (b z) := by
    apply sign_cont B l r g _ continuous_subtype_val
    intro i
    simp only [Basis.map_apply]
    exact Transport.hom_cont iso.hom _ _ (hb i)
  have result := propagate A k r h id continuous_id s (fun _ _ => unit_sign ..) ch c x initial
  intro z
  refine ⟨(h z).trans (g z).symm,?_⟩
  intro a
  let i := finSumFinEquiv.trans (finCongr (g z))
  let f := Transport.fiberIso iso z
  have he : a.reindex i = (Ref A k r h z).map f := by
    ext j : 1
    have aux (m t : ℕ) (hm : m+k = r) (ht : t+l = r)
        {E H : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup H] [Module ℝ H]
        (v : Basis (Fin m ⊕ Fin k) ℝ E) (u : E ≃ₗ[ℝ] H) :
        (((v.map u).reindex ((finSumFinEquiv.trans (finCongr (hm.trans ht.symm))).trans
          finSumFinEquiv.symm)).reindex (finSumFinEquiv.trans (finCongr ht))) j =
          ((v.reindex (finSumFinEquiv.trans (finCongr hm))).map u) j := by simp
    exact aux _ _ (h z) (g z) (blockFrame A k z) f
  have hm : ((blockFrame B l z).toMatrix a).det =
      ((Ref B l r g z).toMatrix ((Ref A k r h z).map f)).det := by
    rw [← he,← Matrix.det_submatrix_equiv_self i.symm ((blockFrame B l z).toMatrix a)]
    congr 1
    ext p q
    simp [Matrix.submatrix_apply,Ref,i,Basis.toMatrix_apply] <;> rfl
  rw [hm]
  exact (result z).symm

lemma pad_det {m n a b l c r : ℕ}
    (e : a = m+n) (w : b = c+r) (hd : a+l = b)
    (hm : m = c) (hn : n+l = r)
    (T : Fin m → V a) (N : Fin n → V a)
    (T' : Fin c → V b) (N' : Fin r → V b)
    (ht : ∀ i, T' (Fin.cast hm i) = resize hd (Fin.append (T i) (0 : V l)))
    (hu : ∀ i, N' (Fin.cast hn (Fin.castAdd l i)) =
      resize hd (Fin.append (N i) (0 : V l)))
    (hv : ∀ i, N' (Fin.cast hn (Fin.natAdd n i)) =
      resize hd (Fin.append (0 : V a) (Pi.single i 1))) :
    (show Square b from fun i j => Fin.append T' N' (Fin.cast w j) i).det =
    (show Square a from fun i j => Fin.append T N (Fin.cast e j) i).det := by
  subst c r b a
  let M : Square (m+n) := fun i j => Fin.append T N j i
  let W : Square (m+n+l) := fun i j => Fin.append T' N' (Fin.cast w j) i
  have he : W = padded M 1 := by
    ext i j
    unfold W padded
    cases j using Fin.addCases with
    | left j =>
      rw [Fin.append_left]
      unfold M
      cases j using Fin.addCases with
      | left j =>
        rw [show Fin.cast w (Fin.castAdd l (Fin.castAdd n j)) =
          Fin.castAdd (n+l) j from rfl,Fin.append_left,Fin.append_left]
        exact congrFun (ht j) i
      | right j =>
        rw [show Fin.cast w (Fin.castAdd l (Fin.natAdd m j)) =
          Fin.natAdd m (Fin.castAdd l j) from rfl,Fin.append_right,Fin.append_right]
        exact congrFun (hu j) i
    | right j =>
      rw [Fin.append_right,show Fin.cast w (Fin.natAdd (m+n) j) =
        Fin.natAdd m (Fin.natAdd n j) by ext; simp [add_assoc],Fin.append_right]
      have eq : (fun i => (1 : Square l) i j) = Pi.single j 1 := by
        funext i
        simp [Matrix.one_apply,Pi.single_apply]
      rw [eq]
      exact congrFun (hv j) i
  change W.det = M.det
  have block : (padded M 1).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks M 0 0 (1 : Square l) := by
    ext i j
    cases i <;> cases j <;> simp [Matrix.submatrix_apply,padded]
  rw [he,← Matrix.det_submatrix_equiv_self finSumFinEquiv,block,
    Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mul_one]

lemma more_frame (A : Oriented X) (k l r : ℕ)
    (h : ∀ x, (A.bundle.part (A.bundle.rank x)).rank+(k+l) = r)
    (x : X) :
    let n := (A.bundle.part (A.bundle.rank x)).rank
    let e : n+k+l = r := (Nat.add_assoc n k l).trans (h x)
    let a := (blockFrame A k x).reindex finSumFinEquiv
    let b := Ref A (k+l) r h x
    (∀ i, b (Fin.cast e (Fin.castAdd l i)) = more A k l x (a i,0)) ∧
    (∀ i, b (Fin.cast e (Fin.natAdd (n+k) i)) = more A k l x (0,Pi.single i 1)) := by
  intro n e a b
  have rightBlock {m k : ℕ} {T E : Type} [AddCommGroup T] [Module ℝ T]
      [AddCommGroup E] [Module ℝ E] (v : Fr m T) (u : (T × V k) ≃ₗ[ℝ] E) (i : Fin k) :
      (((v.prod (Pi.basisFun ℝ (Fin k))).map u).reindex finSumFinEquiv) (Fin.natAdd m i) =
      u (0,Pi.single i 1) := by simp
  have left (i : Fin n) :
      a (Fin.castAdd k i) = block A k x (frame A x i,0) := by
    simp [a,blockFrame,block] <;> rfl
  have right (i : Fin k) :
      a (Fin.natAdd n i) = block A k x (0,Pi.single i 1) := by
    exact rightBlock (frame A x) (block A k x) i
  have cast (s : ℕ) (hs : n+(k+l) = s) (j : Fin (n+(k+l))) :
      ((blockFrame A (k+l) x).reindex (finSumFinEquiv.trans (finCongr hs))) (Fin.cast hs j) =
        ((blockFrame A (k+l) x).reindex finSumFinEquiv) j := by
    subst s
    rfl
  have dis (i : Fin k) (j : Fin l) : Fin.castAdd l i ≠ Fin.natAdd k j := by
    intro he
    have := congrArg Fin.val he
    simp at this
    omega
  have lft (i : Fin n) : b (Fin.cast (h x) (Fin.castAdd (k+l) i)) =
      block A (k+l) x (frame A x i,0) := by
        refine (cast r (h x) _).trans ?_
        simp [blockFrame,block,n] <;> rfl
  have rgt (i : Fin (k+l)) : b (Fin.cast (h x) (Fin.natAdd n i)) =
      block A (k+l) x (0,Pi.single i 1) := by
        refine (cast r (h x) _).trans ?_
        exact rightBlock (frame A x) (block A (k+l) x) i
  constructor
  · intro i
    cases i using Fin.addCases with
    | left i =>
      rw [left,more_apply,show Fin.cast e (Fin.castAdd l (Fin.castAdd k i)) =
        Fin.cast (h x) (Fin.castAdd (k+l) i) from rfl,lft]
      congr 2
      funext j
      cases j using Fin.addCases <;> simp
    | right i =>
      rw [right,more_apply,show Fin.cast e (Fin.castAdd l (Fin.natAdd n i)) =
        Fin.cast (h x) (Fin.natAdd n (Fin.castAdd l i)) from rfl,rgt]
      congr 2
      funext j
      cases j using Fin.addCases <;> simp [Pi.single_apply,dis,Ne.symm (dis _ _)]
  · intro i
    rw [show Fin.cast e (Fin.natAdd (n+k) i) =
        Fin.cast (h x) (Fin.natAdd n (Fin.natAdd k i)) by ext; simp [add_assoc],rgt,
        show (0 : (stabilized A k).Fiber x) = block A k x (0,0) from (map_zero _).symm,
        more_apply]
    congr 2
    funext j
    cases j using Fin.addCases <;> simp [Pi.single_apply,dis,Ne.symm (dis _ _)]

variable {l : ℕ}

lemma end_det (P : EndShape F R t l)
    (h : ∀ x, (B.bundle.part (B.bundle.rank x)).rank+(R.b.extra+l) = r)
    (hd : d+j = M.dim+r) (hm : M.dim = R.M.dim)
    (y : M) (b : Frame M y) (a : Frame R.M (P.coord y))
    (ha : ∀ i, a (Fin.cast hm i) = mfderiv M.model R.M.model P.coord y (b i)) :
    R.o.sign (P.coord y) a * chartSign B (R.f (P.coord y)) =
      polarity (ordered hd (derivative M (F.e t) y) b
        ((Ref B _ r h (R.f (P.coord y))).map (P.identify y).symm)).det := by
  let x := P.coord y
  let z := R.f x
  let n := (B.bundle.part (B.bundle.rank z)).rank
  let N := ((blockFrame B R.b.extra z).map (R.b.iso x).symm).reindex finSumFinEquiv
  let N' := (Ref B _ r h z).map (P.identify y).symm
  have hs : n+R.b.extra+l = r := (Nat.add_assoc _ _ _).trans (h z)
  have hl (i : Fin (n+R.b.extra)) :
      (N' (Fin.cast hs (Fin.castAdd l i))).val = resize P.dim (Fin.append (N i).val (0 : V l)) := by
    unfold N'
    rw [Basis.map_apply,(more_frame B _ _ _ h z).1]
    unfold z x
    simp only [EndShape.identify,LinearEquiv.symm_trans_apply,LinearEquiv.symm_apply_apply]
    rfl
  have hr (i : Fin l) :
      (N' (Fin.cast hs (Fin.natAdd (n+R.b.extra) i))).val =
        resize P.dim (Fin.append (0 : V R.b.ambient) (Pi.single i 1)) := by
    unfold N'
    rw [Basis.map_apply,(more_frame B _ _ _ h z).2]
    unfold z x
    simp only [EndShape.identify,LinearEquiv.symm_trans_apply,LinearEquiv.symm_apply_apply,
      LinearEquiv.prodCongr_symm,LinearEquiv.prodCongr_apply,map_zero]
    rfl
  have ht (i) : derivative M (F.e t) y (b (Fin.cast hm.symm i)) =
      resize P.dim (Fin.append (derivative R.M R.b.emb x (a i)) (0 : V l)) := by
    rw [P.tangent,← ha]; rfl
  have e := pad_det (R.b.size x) hd P.dim hm.symm hs
    (fun i => derivative R.M R.b.emb x (a i)) (fun i => (N i).val)
    (fun i => derivative M (F.e t) y (b i)) (fun i => (N' i).val) ht hl hr
  exact (R.b.tangentFirst x a).trans (congrArg polarity e.symm)

def spatialIso (Q : Spatial F A k) (p : Time × M) :
    (stabilized A k).Fiber (Q.label p) ≃ₗ[ℝ] spatialNormal F p :=
  (LinearEquiv.ofInjective _ (Q.inj p)).trans (LinearEquiv.ofEq _ _ (Q.image p))

lemma transfer {E H : PlaneBundle ℝ X} (iso : E.Iso H)
    {N : Type} [AddCommGroup N] [Module ℝ N]
    {x y : X} (he : x = y) (L : E.Fiber x ≃ₗ[ℝ] N) (K : N ≃ₗ[ℝ] H.Fiber y)
    (eq : ∀ v, ∃ w : E.Fiber x, HEq w (iso.inv.linear y v) ∧ L w = K.symm v)
    (b : ∀ z, Fr r (E.Fiber z)) :
    (b x).map L = ((b y).map (Transport.fiberIso iso y)).map K.symm := by
  subst x
  ext i : 1
  obtain ⟨w,hw,h⟩ := eq (iso.hom.linear y (b y i))
  rw [eq_of_heq hw,iso.left] at h
  exact h

lemma transfer_at (Q : Spatial F A k) (P : EndShape F R t l)
    (iso : (stabilized A k).Iso (stabilized B (R.b.extra+l)))
    (m : Matches Q P iso) (b : ∀ z, Fr r ((stabilized A k).Fiber z)) (y : M) :
    (b (Q.label (t,y))).map (spatialIso Q (t,y)) =
      ((b (R.f (P.coord y))).map (Transport.fiberIso iso (R.f (P.coord y)))).map
        (P.identify y).symm := by
  refine transfer iso (m.label y) _ _ ?_ b
  intro v
  obtain ⟨w,hw,e⟩ := m.agree y v
  exact ⟨w,hw,Subtype.ext e⟩

lemma rank_at {m : ℕ} (s : Stage A n k m) (h : m = n+r) (x : X) :
    (A.bundle.part (A.bundle.rank x)).rank + k = r := by
  rw [A.bundle.dimension]
  exact Nat.add_left_cancel ((s.size x).symm.trans h)

theorem criterion : OrientationCriterion := by
  intro n X _ _ _ A B S R _ _ D G P T hp ht hsign Q iso h0 h1
  have p0 : P.coord = Homeomorph.refl _ := Homeomorph.ext hp
  have p1 : T.coord = D := Homeomorph.ext ht
  let y := Classical.arbitrary S.M
  let b : Frame S.M y := Pi.basisFun ℝ _
  let r := A.bundle.rank (S.f y) + (S.b.extra+G.p)
  have sa := stage_pad S G.sp G.ep
  have sb := stage_pad R G.rq G.eq
  have hn : G.base+G.extra = n+r := sa.size _
  have hd : G.base+G.extra = S.M.dim+r := hn.trans (congrArg (· + r) S.dim.symm)
  let h := rank_at sa hn
  let g := rank_at sb hn
  obtain ⟨s,unit,ord,ch,ct⟩ := G.F.induced r hd
  let f := fun p (a : Fr r ((stabilized A (S.b.extra+G.p)).Fiber (Q.label p))) =>
    s p (a.map (spatialIso Q p))
  have start : f (0,y) (Ref A _ r h (Q.label (0,y))) = chartSign A (Q.label (0,y)) := by
    have left : ∃ a : Frame S.M (P.coord y),
        (∀ i, a (Fin.cast (Eq.refl S.M.dim) i) =
          mfderiv S.M.model S.M.model P.coord y (b i)) ∧
        S.o.sign (P.coord y) a = S.o.sign y b := by
      rw [p0]
      refine ⟨b,fun i => ?_,rfl⟩
      change b i = mfderiv S.M.model S.M.model id y (b i)
      rw [mfderiv_id]
      rfl
    obtain ⟨a,ha,hs⟩ := left
    have det := end_det P h hd rfl y b a ha
    rw [hs] at det
    unfold f
    rw [transfer_at Q P _ h0 (Ref A _ r h) y,h0.label]
    have eq : (Ref A _ r h (S.f (P.coord y))).map
        (Transport.fiberIso (identityStable A (S.b.extra+G.p)).iso (S.f (P.coord y))) =
        Ref A _ r h (S.f (P.coord y)) := by ext i : 1; rfl
    rw [eq]
    apply mul_left_cancel₀ (show S.o.sign y b ≠ 0 by
      intro hz; simpa [hz] using S.o.unit y b)
    exact (ord (0,y) b _).trans det.symm
  have change (p a c) : f p c = rel a c * f p a := by
    unfold f
    rw [ch _ (a.map (spatialIso Q p)) (c.map (spatialIso Q p))]
    exact congrArg (· * _) (mapped a c _)
  have cont (U : Set (Time × S.M)) (a : ∀ z : U,
      Fr r ((stabilized A (S.b.extra+G.p)).Fiber (Q.label z.val)))
      (ha : ∀ i, Continuous fun z : U =>
        (stabilized A (S.b.extra+G.p)).point (Q.label z.val) (a z i)) :
      Continuous fun z : U => f z.val (a z) := by
    refine ct U Subtype.val continuous_subtype_val
      (fun z => (a z).map (spatialIso Q z.val)) ?_
    intro i
    simp only [Basis.map_apply]
    exact Q.cont Subtype.val (fun z => a z i) continuous_subtype_val (ha i)
  have finish := propagate A _ r h Q.label Q.label.continuous f
    (fun p a => unit p _) change cont (0,y) start (1,y)
  have right : ∃ a : Frame R.M (T.coord y),
      (∀ i, a (Fin.cast (S.dim.trans R.dim.symm) i) =
        mfderiv S.M.model R.M.model T.coord y (b i)) ∧
      R.o.sign (T.coord y) a = S.o.sign y b := by
    rw [p1]
    exact hsign y b
  obtain ⟨a,ha,hs⟩ := right
  have det := end_det T g hd (S.dim.trans R.dim.symm) y b a ha
  rw [hs] at det
  let x := R.f (T.coord y)
  let L := (T.identify y).symm
  have base : s (1,y) ((Ref B _ r g x).map L) = chartSign B x := by
    apply mul_left_cancel₀ (show S.o.sign y b ≠ 0 by
      intro hz; simpa [hz] using S.o.unit y b)
    exact (ord (1,y) b _).trans det.symm
  unfold f at finish
  rw [transfer_at Q T iso h1 (Ref A _ r h) y,h1.label] at finish
  apply iso_sign h g iso x
  let c := (Ref A _ r h x).map (Transport.fiberIso iso x)
  change s (1,y) (c.map L) = chartSign A x at finish
  rw [ch _ ((Ref B _ r g x).map L) (c.map L),base] at finish
  exact (congrArg (· * chartSign B x) (mapped (Ref B _ r g x) c L).symm).trans finish

end Signs

theorem compare : compareType := compare_of_orientation Signs.criterion

end IndexGeometry.TOP08.MarkedCylinder
