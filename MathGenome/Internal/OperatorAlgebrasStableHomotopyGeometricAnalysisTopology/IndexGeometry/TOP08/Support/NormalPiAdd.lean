import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.GraphFundamentalGroup
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.NormalPiAdd
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.NormalPiHandle
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result2_6
import Mathlib.Analysis.Normed.Module.Connected

noncomputable section
namespace IndexGeometry.TOP08.Support.NormalPiAdd
open NormalSpec NormalMapSpec PDSpec NormalPiSpec Surgery Surgery.Normal Surgery.Effects
open P202Specs.Topology P202.Topology
open scoped unitInterval
set_option maxHeartbeats 1400000

open JointTopology.HandleData (V)
set_option backward.isDefEq.respectTransparency false
variable {M : Geometry.Space} {p q : ℕ}

lemma diskPath (k : ℕ) : PathConnectedSpace (D k) := by
  apply isPathConnected_iff_pathConnectedSpace.mp
  change IsPathConnected {y : V (k+1) | ‖y‖ ≤ 1}
  simpa only [Metric.closedBall,dist_zero_right] using
    (convex_closedBall (0 : V (k+1)) 1).isPathConnected
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩

lemma tracePath (A : Datum M p q) [ConnectedSpace M] (z : S p) :
    PathConnectedSpace (Surgery.Trace A) := by
  have hm := (Covering.manifold M.model M).2.1
  have hi : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0,Set.left_mem_Icc.mpr zero_le_one⟩)
  have hd := diskPath p
  have := diskPath q
  let a := (core A z,(1 : I))
  have h (y : Surgery.Trace A) : Joined (cylinder A a) y := by
    refine Quot.inductionOn y ?_
    rintro (u|u)
    · exact (PathConnectedSpace.joined a u).map
        (show Continuous (cylinder A) from continuous_quot_mk.comp continuous_inl)
    · have e : cylinder A a = block A (edge z,center q) :=
        Quot.sound ⟨(z,center q),rfl,rfl⟩
      rw [e]
      exact (PathConnectedSpace.joined (edge z,center q) u).map
        (show Continuous (block A) from continuous_quot_mk.comp continuous_inr)
  exact ⟨⟨cylinder A a⟩, fun x y => (h x).symm.trans (h y)⟩

lemma reverseConnected (A : Datum M p q) [ConnectedSpace (Surgery.Trace A)]
    (hp : 2 ≤ p) : ConnectedSpace M := by
  have hS : PathConnectedSpace (S p) := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere (Module.one_lt_rank_of_one_lt_finrank
      (by simp [V]; omega)) _ zero_le_one)
  have := diskPath q
  let a : Foot p q := Classical.arbitrary _
  refine { toPreconnectedSpace := ?_, toNonempty := ⟨A.a a⟩ }
  apply preconnectedSpace_of_forall_constant
  intro f hf x y
  let g : Surgery.Trace A → Bool := Quot.lift
    (Sum.elim (fun u : M × I => f u.1) (fun _ => f (A.a a))) (by
      rintro _ _ ⟨z,rfl,rfl⟩
      exact PreconnectedSpace.constant inferInstance (hf.comp A.embedding.continuous)
        (x := z) (y := a))
  have hg : Continuous g := by
    apply continuous_quot_lift
    exact continuous_sum_dom.mpr ⟨hf.comp continuous_fst,continuous_const⟩
  exact PreconnectedSpace.constant inferInstance hg (x := incoming A x) (y := incoming A y)

section Paths
variable {T U : Type} [TopologicalSpace T] [TopologicalSpace U]
lemma mapChange (f : C(T,U)) {a b : T} (e : Path a b) (v : Pi1 T b) :
    piMap f a (changeBasepoint e v) =
      changeBasepoint (e.map f.continuous) (piMap f b v) := by
  obtain ⟨w,rfl⟩ := loopClass_surjective v
  apply pathClass_injective
  simp only [piMap,induced_pathClass,changeBasepoint_pathClass,pathClass_loopClass,
    ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map,
    Path.map_trans, Path.map_symm]
  rfl

lemma changeTrans {a b c : T} (e : Path a b) (d : Path b c) (v : Pi1 T c) :
    changeBasepoint (e.trans d) v = changeBasepoint e (changeBasepoint d v) := by
  apply pathClass_injective
  simp only [changeBasepoint_pathClass, Path.trans_symm,Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.trans_assoc]
end Paths

lemma freeTransport {G H K : Type} [Group G] [Group H] [Group K]
    (u : G →* H) (t : H) (h : freeOn u t) (e : H ≃* K) :
    freeOn (e.toMonoidHom.comp u) (e t) := by
  intro D _ v a
  obtain ⟨w,⟨hw,ha⟩,uniq⟩ := h D v a
  refine ⟨w.comp e.symm.toMonoidHom,⟨?_,by simp [ha]⟩,?_⟩
  · ext x
    simpa using DFunLike.congr_fun hw x
  · rintro l ⟨hl,ht⟩
    have E := uniq (l.comp e.toMonoidHom) ⟨hl,ht⟩
    ext x
    simpa using DFunLike.congr_fun E (e.symm x)

section
variable {T U W X : Type} [TopologicalSpace T] [TopologicalSpace U]
  [TopologicalSpace W] [TopologicalSpace X] {x : X}

def marked (f : C(T,X)) (m : T) (d : Path x (f m)) :=
  (changeBasepoint d).toMonoidHom.comp (piMap f m)

lemma markEnds (i : C(T,W)) (j : C(U,W)) (f : C(W,X))
    (g : C(T,X)) (l : C(U,X)) (hi : f.comp i = g) (hj : f.comp j = l)
    (m : T) (k : U) (d : Path x (g m)) (e : Path (i m) (j k)) :
    ∃ d' : Path x (l k), ∀ b,
      marked f (i m) (d.cast rfl (DFunLike.congr_fun hi m))
        (changeBasepoint e (piMap j k b)) = marked l k d' b := by
  subst g l
  refine ⟨d.trans (e.map f.continuous),?_⟩
  · intro b
    simp only [marked,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,pi_comp,
      mapChange,changeTrans]
    rfl

end

lemma markStart {T W X : Type} [TopologicalSpace T] [TopologicalSpace W]
    [TopologicalSpace X] {x : X} (i : C(T,W)) (f : C(W,X))
    (g : C(T,X)) (hi : f.comp i = g) (m : T) (d : Path x (g m)) :
    (marked f (i m) (d.cast rfl (DFunLike.congr_fun hi m))).comp (piMap i m) =
      marked g m d := by
  subst g
  unfold marked
  rw [pi_comp]
  rfl

variable {X : TopCat.{0}} {Y : Set X} {n : ℕ} {z : H Y n} {ξ : Oriented X}
  {x : X} (B : Based z ξ x) {K : NormalPiSpec.Level z ξ}

lemma upper (hn : 5 ≤ n) (h : Move 0 B.L K) [ConnectedSpace (Surgery.Trace h.a)] :
    ConnectedSpace K.R.M ∧ ∃ (j : C(K.R.M,Surgery.Trace h.a))
      (w : Surgery.Trace h.a ≃ₜ h.w.T.W),
      (∀ a, (w (incoming h.a a)).val = atEnd h.w.bottom a) ∧
      (∀ a, (w (j a)).val = atEnd h.w.top a) ∧
      h.f.comp j = K.R.f ∧ ∀ k, Function.Bijective (piMap j k) := by
  obtain ⟨_,A,E,_,he,_⟩ := h.indices
  obtain ⟨_,J,w,hw,ht,hf,_⟩ := h.realized
  have hr : 2 ≤ h.r := by
    have hd := h.a.dim
    rw [B.L.R.dim] at hd
    omega
  have : ConnectedSpace (Surgery.Trace A) :=
    E.symm.surjective.connectedSpace E.symm.continuous
  have := reverseConnected A hr
  let l := J.toHomeomorph.symm.toHomotopyEquiv.toFun
  let j := E.toHomotopyEquiv.toFun.comp ((start A).comp l)
  have eq (u : Outgoing h.a) : j (J (h.P.level u)) = outgoingMap h.a u := by
    change E (incoming A (J.symm (J (h.P.level u)))) = _
    rw [J.symm_apply_apply,he]
  refine ⟨J.surjective.connectedSpace J.continuous,j,w,hw,?_,?_,?_⟩
  · intro a
    obtain ⟨u,rfl⟩ := (h.P.level.trans J.toHomeomorph).surjective a
    change (w (j (J (h.P.level u)))).val = _
    rw [eq]
    exact ht u
  · apply ContinuousMap.ext
    intro a
    obtain ⟨u,rfl⟩ := (h.P.level.trans J.toHomeomorph).surjective a
    change h.f (j (J (h.P.level u))) = _
    rw [eq]
    exact (hf u).symm
  · intro k
    apply pi_bij_comp
    · apply pi_bij_comp
      · exact homotopyEquiv_induced_bijective J.toHomeomorph.symm.toHomotopyEquiv k _ rfl
      · exact higher A hr _
    · exact homotopyEquiv_induced_bijective E.toHomotopyEquiv _ _ rfl

def traceLabel (h : Move 0 B.L K) :=
  marked h.f (incoming h.a B.m) (B.d.cast rfl (h.glued.1 B.m 0))

lemma transfer (hn : 5 ≤ n) (h : Move 0 B.L K)
    [PathConnectedSpace (Surgery.Trace h.a)]
    (t : Pi1 (Surgery.Trace h.a) (incoming h.a B.m))
    (ht : freeOn (piMap (start h.a) B.m) t) :
    ∃ (C' : Based z ξ x) (u : fundamental B →* fundamental C') (s : fundamental C'),
      Through 0 B C' u ∧ freeOn u s ∧ induced C' s = traceLabel B h t := by
  obtain ⟨hc,j,w,hw,htop,hj,hbij⟩ := upper B hn h
  let k : K.R.M := Classical.arbitrary _
  let i := start h.a
  let e := PathConnectedSpace.somePath (i B.m) (j k)
  let E := (MulEquiv.ofBijective _ (hbij k)).trans (changeBasepoint e)
  have hi : h.f.comp i = B.L.R.f := ContinuousMap.ext (fun a => h.glued.1 a 0)
  obtain ⟨d',hd⟩ := markEnds i j h.f _ _ hi hj B.m k B.d e
  let C' : Based z ξ x := ⟨K,hc,k,d'⟩
  have lab (a : fundamental C') : traceLabel B h (E a) = induced C' a := hd a
  let u := E.symm.toMonoidHom.comp (piMap i B.m)
  have hu (a : fundamental B) : E (u a) = piMap i B.m a := E.apply_symm_apply _
  refine ⟨C',u,E.symm t,⟨?_,?_⟩,freeTransport _ _ ht E.symm,?_⟩
  · apply MonoidHom.ext
    intro a
    change induced C' (u a) = _
    rw [← lab,hu]
    exact DFunLike.congr_fun (markStart i h.f _ hi B.m B.d) a
  · let W := w.toHomotopyEquiv.toFun
    refine ⟨h,W.comp i,W.comp j,hw,htop,
      pi_bij_comp j W k (hbij k) (homotopyEquiv_induced_bijective
        w.toHomotopyEquiv _ _ rfl),e.map W.continuous,?_⟩
    intro a
    change changeBasepoint (e.map W.continuous) (piMap (W.comp j) k (u a)) =
      piMap (W.comp i) B.m a
    rw [pi_comp,pi_comp]
    change changeBasepoint (e.map W.continuous) (piMap W (j k) (piMap j k (u a))) = piMap W (i B.m) (piMap i B.m a)
    rw [← mapChange]
    exact congrArg (piMap W (i B.m)) (hu a)
  · rw [← lab,E.apply_symm_apply]

def pole (s : ℝ) (h : |s| = 1) : S 0 :=
  ⟨EuclideanSpace.single 0 s,mem_sphere_zero_iff_norm.mpr (by simp [h])⟩

def leftEnd := pole (-1) (by simp)
def rightEnd := pole 1 (by simp)

def axis : Path (CoreSpec.rim leftEnd) (CoreSpec.rim rightEnd) where
  toFun t := ⟨EuclideanSpace.single 0 (2*t.val-1),mem_closedBall_zero_iff.mpr (by
    simp only [PiLp.norm_single,Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [t.property.1], by linarith [t.property.2]⟩)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have e : (fun t : I => EuclideanSpace.single (0 : Fin 1) (2*t.val-1)) =
        fun t : I => (2*t.val-1) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      funext t; ext i; fin_cases i; simp
    rw [e]; fun_prop
  source' := by apply Subtype.ext; simp [CoreSpec.rim,leftEnd,pole]
  target' := by apply Subtype.ext; norm_num [CoreSpec.rim,rightEnd,pole]

def parameter (y : CoreSpec.Disk 1) : I :=
  ⟨(y.val 0+1)/2,by
    have h := (PiLp.norm_apply_le y.val 0).trans (mem_closedBall_zero_iff.mp y.property)
    rw [Real.norm_eq_abs,abs_le] at h
    constructor <;> linarith⟩

lemma param_axis (t : I) : parameter (axis t) = t := by
  apply Subtype.ext
  simp [axis,parameter]

lemma param_rim (a : S 0) : parameter (CoreSpec.rim a) = 0 ∨ parameter (CoreSpec.rim a) = 1 := by
  have e := EuclideanSpace.real_norm_sq_eq a.val
  rw [mem_sphere_zero_iff_norm.mp a.property, one_pow, Fin.sum_univ_one] at e
  rcases sq_eq_one_iff.mp e.symm with h|h
  · right; apply Subtype.ext; norm_num [parameter,CoreSpec.rim,h]
  · left; apply Subtype.ext; norm_num [parameter,CoreSpec.rim,h]

def input (l : Path (B.L.R.f B.m) (B.L.R.f B.m)) : CoreSpec.ClassData B.L.R 1 where
  e := ContinuousMap.const _ B.m
  g := ⟨fun y => l (parameter y),by unfold parameter; fun_prop⟩
  matchesRim a := by
    change l (parameter _) = B.L.R.f B.m
    rcases param_rim a with e|e <;> rw [e] <;> simp

lemma castHom {T : Type} [TopologicalSpace T] {a b c d : T}
    {p q : Path a b} (h : p.Homotopic q) (e : c = a) (f : d = b) :
    (p.cast e f).Homotopic (q.cast e f) := by
  subst c d
  exact h

lemma square {T : Type} [TopologicalSpace T] {a b c : T}
    (l : Path a a) (u : Path a b) (v : Path a c) (w : Path b c)
    (G : C(I × I,T)) (hl : ∀ t, G (0,t) = l t)
    (hu : ∀ t, G (t,0) = u t) (hv : ∀ t, G (t,1) = v t)
    (hw : ∀ t, G (1,t) = w t) :
    ((u.trans w).trans v.symm).Homotopic l := by
  let P : Path ((0,0) : I × I) (1,1) :=
    (Path.id.prod (Path.refl 0)).trans ((Path.refl 1).prod Path.id)
  let Q : Path ((0,0) : I × I) (1,1) :=
    ((Path.refl 0).prod Path.id).trans (Path.id.prod (Path.refl 1))
  have e : a = G (0,0) := by rw [hl, l.source]
  have f : c = G (1,1) := by rw [hw, w.target]
  have pq : P.Homotopic Q := by
    unfold P Q
    rw [Path.trans_prod_eq_prod_trans,Path.trans_prod_eq_prod_trans]
    exact ⟨Path.Homotopic.prodHomotopy (.trans (.transRefl _) (.symm <| .reflTrans _))
      (.trans (.reflTrans _) (.symm <| .transRefl _))⟩
  have h := castHom (pq.map G) e f
  have hP : (P.map G.continuous).cast e f = u.trans w := by
    ext t
    change G (P t) = _
    unfold P
    rw [Path.trans_apply,Path.trans_apply]
    split
    · exact hu _
    · exact hw _
  have hQ : (Q.map G.continuous).cast e f = l.trans v := by
    ext t
    change G (Q t) = _
    unfold Q
    rw [Path.trans_apply,Path.trans_apply]
    split
    · exact hl _
    · exact hv _
  rw [hP,hQ] at h
  exact (h.hcomp (Path.Homotopic.refl _)).trans
    ((Path.Homotopic.trans_assoc _ _ _).trans
      (((Path.Homotopic.refl _).hcomp (Path.Homotopic.trans_symm v)).trans
        (Path.Homotopic.trans_refl l)))

def tip (A : Datum M 0 q) (a : S 0) := block A (edge a,center q)

def across (A : Datum M 0 q) : Path (tip A leftEnd) (tip A rightEnd) where
  toFun t := block A (NormalPiHandleSpec.disk (axis t),center q)
  continuous_toFun := by
    apply (show Continuous (block A) from continuous_quot_mk.comp continuous_inr).comp
    unfold NormalPiHandleSpec.disk
    exact (axis.continuous.subtype_val.subtype_mk _).prodMk continuous_const
  source' := by rw [axis.source]; rfl
  target' := by rw [axis.target]; rfl

def arm (A : Datum M 0 q) (m : M) (F : C(I × S 0,M))
    (s : ∀ a, F (0,a) = m) (e : ∀ a, F (1,a) = core A a) (a : S 0) :
    Path (incoming A m) (tip A a) where
  toFun t := cylinder A (F (t,a),t)
  continuous_toFun := by
    apply (show Continuous (cylinder A) from continuous_quot_mk.comp continuous_inl).comp
    fun_prop
  source' := by rw [s]; rfl
  target' := by rw [e]; exact Quot.sound ⟨(a,center q),rfl,rfl⟩

def traverse (A : Datum M 0 q) (m : M) (F : C(I × S 0,M))
    (s : ∀ a, F (0,a) = m) (e : ∀ a, F (1,a) = core A a) :=
  ((arm A m F s e leftEnd).trans (across A)).trans (arm A m F s e rightEnd).symm

lemma castLabel {T : Type} [TopologicalSpace T] {a b c : T} (d : Path a b)
    (l : Path b b) (h : c = b) :
    changeBasepoint (d.cast rfl h) (loopClass (l.cast h h)) =
      changeBasepoint d (loopClass l) := by subst c; rfl

lemma labelled (hn : 5 ≤ n) (b : Pi1 X x) :
    ∃ (K : NormalPiSpec.Level z ξ) (h : Move 0 B.L K) (F : C(I × S 0,B.L.R.M))
      (s : ∀ a, F (0,a) = B.m) (e : ∀ a, F (1,a) = core h.a a),
      traceLabel B h (loopClass (traverse h.a B.m F s e)) = b := by
  obtain ⟨v,rfl⟩ := (changeBasepoint B.d).surjective b
  obtain ⟨l,rfl⟩ := loopClass_surjective v
  obtain ⟨K,h,F,G,s,e,g₀,g₁,rim⟩ := NormalPiHandle.realizeMove B.L hn 0 (.inl rfl) (input B l)
  refine ⟨K,h,F,s,e,?_⟩
  change ∀ a, F (0,a) = B.m at s
  have hc : h.f (incoming h.a B.m) = B.L.R.f B.m := h.glued.1 B.m 0
  refine Eq.trans ?_ (castLabel B.d l hc)
  apply congrArg (changeBasepoint (B.d.cast rfl hc))
  apply pathClass_injective
  simp only [piMap,induced_pathClass,pathClass_loopClass,← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_cast]
  change Path.Homotopic.Quotient.mk ((traverse h.a B.m F s e).map h.f.continuous) =
    Path.Homotopic.Quotient.mk (l.cast hc hc)
  unfold traverse
  rw [Path.map_trans,Path.map_trans,← Path.map_symm]
  apply Quotient.sound
  apply square _ _ _ _ (G.comp ⟨fun p : I × I => (p.1,axis p.2),by fun_prop⟩)
  · intro t
    change G (0,axis t) = l t
    rw [g₀]
    exact congrArg l (param_axis t)
  · intro t
    change G (t,axis 0) = h.f (cylinder h.a (F (t,leftEnd),t))
    rw [axis.source,rim,h.glued.1]
    rfl
  · intro t
    change G (t,axis 1) = h.f (cylinder h.a (F (t,rightEnd),t))
    rw [axis.target,rim,h.glued.1]
    rfl
  · intro t
    change G (1,axis t) = h.f (block h.a (NormalPiHandleSpec.disk (axis t),center h.r))
    rw [g₁,h.glued.2]

def freeTraverse : Prop :=
  ∀ {M : Geometry.Space} [ConnectedSpace M] {q : ℕ} (A : Datum M 0 q)
    (m : M) (F : C(I × S 0,M)) (s : ∀ a, F (0,a) = m)
    (e : ∀ a, F (1,a) = core A a),
    freeOn (piMap (start A) m) (loopClass (traverse A m F s e))

theorem addOfFree (hfree : freeTraverse) : NormalPiSpec.addType := by
  intro X Y n z ξ x hn B b
  obtain ⟨K,h,F,s,e,ht⟩ := labelled B hn b
  have := B.conn
  have := tracePath h.a leftEnd
  rw [← ht]
  exact transfer B hn h _ (hfree h.a B.m F s e)


open P202.Cellular.DiskAttachment
open private shrink radial Data.run Data.cont Data.zero Data.wall scale_center cellMap
  from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result2_5

def collapse (A : Datum M 0 q) := (compareTrace A).invFun

lemma collapse_start (A : Datum M 0 q) (m : M) :
    (piMap (collapse A) (incoming A m)).comp (piMap (start A) m) =
      piMap (inclusion (attach A)) m := by
  exact (pi_comp (start A) (collapse A) m).symm

def chord (A : Datum M 0 q) :
    Path (collapse A (tip A leftEnd)) (collapse A (tip A rightEnd)) where
  toFun t := characteristic (attach A) (axis t)
  continuous_toFun := (characteristic (attach A)).continuous.comp axis.continuous
  source' := by
    rw [axis.source]
    change (compareCell A).symm (cellMap A (edge leftEnd)) =
      (compareCell A).symm (Data.run (radial A) 1 (edge leftEnd) (center q))
    rw [Data.wall]
    simp only [radial,scale_center]
    exact congrArg (compareCell A).symm (Quot.sound ⟨leftEnd,rfl,rfl⟩).symm
  target' := by
    rw [axis.target]
    change (compareCell A).symm (cellMap A (edge rightEnd)) =
      (compareCell A).symm (Data.run (radial A) 1 (edge rightEnd) (center q))
    rw [Data.wall]
    simp only [radial,scale_center]
    exact congrArg (compareCell A).symm (Quot.sound ⟨rightEnd,rfl,rfl⟩).symm

lemma collapse_across (A : Datum M 0 q) :
    (chord A).Homotopic ((across A).map (collapse A).continuous) := by
  let H := fun u : I × I => (compareCell A).symm
    (Data.run (radial A) u.1 (NormalPiHandleSpec.disk (axis u.2)) (center q))
  have hc : Continuous H :=
    (compareCell A).symm.continuous.comp (Data.cont _ continuous_fst
      ((axis.continuous.comp continuous_snd).subtype_val.subtype_mk _) continuous_const)
  refine ⟨{ toFun := H, continuous_toFun := hc, map_zero_left := ?_,
            map_one_left := ?_, prop' := ?_ }⟩
  · intro t
    unfold H
    rw [Data.zero]
    rfl
  · intro t; rfl
  · intro t y hy
    change H (t,y) = chord A y
    rcases hy with h|h
    · change y = 0 at h
      rw [h,(chord A).source]
      unfold H
      rw [axis.source]
      change (compareCell A).symm (Data.run (radial A) t (edge leftEnd) (center q)) =
        (compareCell A).symm (Data.run (radial A) 1 (edge leftEnd) (center q))
      simp only [Data.wall,radial,scale_center]
    · change y = 1 at h
      rw [h,(chord A).target]
      unfold H
      rw [axis.target]
      change (compareCell A).symm (Data.run (radial A) t (edge rightEnd) (center q)) =
        (compareCell A).symm (Data.run (radial A) 1 (edge rightEnd) (center q))
      simp only [Data.wall,radial,scale_center]


def cellFree : Prop :=
  ∀ {T : Type} [TopologicalSpace T] [PathConnectedSpace T]
    (a : C(S 0,T)) (_ha : Function.Injective a) (m : T)
    (F : C(I × S 0,T)) (_s : ∀ z, F (0,z) = m) (_e : ∀ z, F (1,z) = a z)
    (b c : P202.Cellular.DiskAttachment.Space a) (u : Path (inclusion a m) b) (v : Path (inclusion a m) c)
    (w : Path b c), (∀ t, u t = inclusion a (F (t,leftEnd))) →
    (∀ t, v t = inclusion a (F (t,rightEnd))) →
    (∀ t, w t = characteristic a (axis t)) →
    freeOn (piMap (inclusion a) m) (loopClass ((u.trans w).trans v.symm))

lemma ofCellFree (Hcell : cellFree) : freeTraverse := by
  intro M hM q A m F s e
  have := (Covering.manifold M.model M).2.1
  let E := MulEquiv.ofBijective (piMap (collapse A) (incoming A m))
    (homotopyEquiv_induced_bijective (compareTrace A).symm _ _ rfl)
  let u := (arm A m F s e leftEnd).map (collapse A).continuous
  let v := (arm A m F s e rightEnd).map (collapse A).continuous
  have ha : Function.Injective (attach A) := by
    intro x y h
    have he : (x,center q) = (y,center q) := A.embedding.injective h
    exact congrArg Prod.fst he
  have hf := Hcell (attach A) ha m F s e _ _ u v (chord A)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have he : E (loopClass (traverse A m F s e)) =
      loopClass ((u.trans (chord A)).trans v.symm) := by
    apply pathClass_injective
    change pathClass (piMap (collapse A) (incoming A m) (loopClass (traverse A m F s e))) = _
    simp only [piMap,induced_pathClass,pathClass_loopClass,← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast]
    change Path.Homotopic.Quotient.mk ((traverse A m F s e).map (collapse A).continuous) = _
    unfold traverse
    rw [Path.map_trans,Path.map_trans,← Path.map_symm]
    exact Quotient.sound (((Path.Homotopic.refl u).hcomp (collapse_across A).symm).hcomp
      (Path.Homotopic.refl v.symm))
  rw [← he,← collapse_start] at hf
  have h := freeTransport _ _ hf E.symm
  have hu : E.symm.toMonoidHom.comp ((piMap (collapse A) (incoming A m)).comp
      (piMap (start A) m)) = piMap (start A) m := by
    apply MonoidHom.ext; intro x
    exact E.symm_apply_apply (piMap (start A) m x)
  exact (congrArg₂ (fun (g : Pi1 M m →* Pi1 (Surgery.Trace A) (incoming A m)) t => freeOn g t)
    hu (E.symm_apply_apply (loopClass (traverse A m F s e)))).mp h

theorem addOfCellFree (h : cellFree) : NormalPiSpec.addType :=
  addOfFree (ofCellFree h)


namespace Cell
open CategoryTheory VanKampenAssembly
open scoped Classical
set_option backward.isDefEq.respectTransparency.types false

variable {T Y' D' : Type} [TopologicalSpace T] [TopologicalSpace Y'] [Group D']
abbrev Rep (T D' : Type) [TopologicalSpace T] [Group D'] :=
  FundamentalGroupoid T ⥤ OneGroup D'

def val (J : Rep T D') {x y : T} (p : Path x y) : D' :=
  MulOpposite.unop (J.map (X := FundamentalGroupoid.mk x) (Y := FundamentalGroupoid.mk y)
    (Path.Homotopic.Quotient.mk p))

lemma val_trans (J : Rep T D') {x y z : T} (p : Path x y) (q : Path y z) :
    val J (p.trans q) = val J p * val J q := by
  unfold val
  rw [Path.Homotopic.Quotient.mk_trans]
  exact congrArg MulOpposite.unop (J.map_comp
    (X := FundamentalGroupoid.mk x) (Y := FundamentalGroupoid.mk y)
    (Z := FundamentalGroupoid.mk z) (Path.Homotopic.Quotient.mk p) (Path.Homotopic.Quotient.mk q))

lemma val_refl (J : Rep T D') (x : T) : val J (Path.refl x) = 1 :=
  congrArg MulOpposite.unop (J.map_id (FundamentalGroupoid.mk x))

lemma val_hom (J : Rep T D') {x y : T} {p q : Path x y} (h : p.Homotopic q) :
    val J p = val J q := by unfold val; rw [show Path.Homotopic.Quotient.mk p =
      Path.Homotopic.Quotient.mk q from Quotient.sound h]

lemma val_symm (J : Rep T D') {x y : T} (p : Path x y) :
    val J p.symm = (val J p)⁻¹ := by
  symm; apply inv_eq_of_mul_eq_one_right
  rw [← val_trans,val_hom J (Path.Homotopic.trans_symm p),val_refl]

lemma val_ext {J K : Rep T D'} (h : ∀ {x y : T} (p : Path x y), val J p = val K p) :
    J = K := by
  haveI : Subsingleton (OneGroup D') := inferInstanceAs (Subsingleton PUnit)
  refine CategoryTheory.Functor.hext (fun _ => Subsingleton.elim _ _) ?_
  rintro ⟨x⟩ ⟨y⟩ p
  change Path.Homotopic.Quotient x y at p
  obtain ⟨p,rfl⟩ := Quotient.exists_rep p
  have e := MulOpposite.unop_injective (h p)
  exact heq_of_eq e

def potential (f : T → D') : Rep T D' where
  obj _ := PUnit.unit
  map {x y} _ := MulOpposite.op ((f x.as)⁻¹ * f y.as)
  map_id x := by change MulOpposite.op _ = 1; simp
  map_comp {x y z} p q := by
    change MulOpposite.op _ = MulOpposite.op (_ * _)
    simp [mul_assoc]

lemma restrict_val (J : Rep T D') (f : C(Y',T)) {x y : Y'} (p : Path x y) :
    val (FundamentalGroupoid.map f ⋙ J) p = val J (p.map f.continuous) := rfl

lemma local_ext (U V : Set T) (hu : IsOpen U) (hv : IsOpen V) (hc : U ∪ V = Set.univ)
    {J K : Rep T D'} (h : ∀ {x y : T} (p : Path x y),
      (∀ t, p t ∈ U) ∨ (∀ t, p t ∈ V) → val J p = val K p) : J = K := by
  have eq : VanKampenAssembly.inclusion (Set.inter_subset_left : U ∩ V ⊆ U) ⋙ (ambient U ⋙ J) =
      VanKampenAssembly.inclusion (Set.inter_subset_right : U ∩ V ⊆ V) ⋙ (ambient V ⋙ J) := by
    rw [← Functor.assoc,← Functor.assoc,inclusion_ambient,inclusion_ambient]
  obtain ⟨L,_,uniq⟩ := binaryGroupoid (⟨U,hu⟩ : TopologicalSpace.Opens T)
    (⟨V,hv⟩ : TopologicalSpace.Opens T) (fun y => by change y ∈ U ∪ V; rw [hc]; trivial)
      _ _ eq
  refine (uniq J ⟨rfl,rfl⟩).trans (uniq K ⟨?_,?_⟩).symm
  · symm
    apply val_ext
    intro x y p
    exact h (p.map continuous_subtype_val) (.inl fun t => (p t).property)
  · symm
    apply val_ext
    intro x y p
    exact h (p.map continuous_subtype_val) (.inr fun t => (p t).property)

lemma val_same (J : Rep T D') {x y x' y' : T} {p : Path x y} {q : Path x' y'}
    (h : ∀ t, p t = q t) : val J p = val J q := by
  have e : x = x' := by simpa using h 0
  have f : y = y' := by simpa using h 1
  subst x' y'
  rw [show p = q from Path.ext (funext h)]

lemma val_const (J : Rep T D') {x y z : T} {p : Path x y} (h : ∀ t, p t = z) :
    val J p = 1 := (val_same J (q := Path.refl z) h).trans (val_refl J z)

open DiskAttachmentProof
abbrev Disk := CoreSpec.Disk 1
abbrev Adj (a : C(S 0,T)) := P202.Cellular.DiskAttachment.Space a
variable (a : C(S 0,T))

def liftDisk : C(diskOpen a,Disk) :=
  ⟨fun y => P202.Cellular.interiorInclusion 1 ((diskOpenHomeomorph a).symm y),
    (diskOpenHomeomorph a).symm.continuous.subtype_val.subtype_mk _⟩

lemma liftDisk_val (y : diskOpen a) :
    characteristic a (liftDisk a y) = y.val :=
  congrArg Subtype.val ((diskOpenHomeomorph a).apply_symm_apply y)

lemma liftDisk_eq (z : Disk) (hz : characteristic a z ∈ diskOpen a) :
    liftDisk a ⟨characteristic a z,hz⟩ = z := by
  exact (Sum.inr.inj ((quotientMap_eq_interior_iff a (.inr z)
    ((diskOpenHomeomorph a).symm ⟨_,hz⟩)).mp (liftDisk_val a ⟨_,hz⟩).symm)).symm

def weight (g : D') (z : Disk) : D' :=
  if h : 1/2 < ‖z.val‖ then if diskDirection z h = leftEnd then 1 else g else 1

lemma weight_ends (g : D') :
    weight g (CoreSpec.rim leftEnd) = 1 ∧ weight g (CoreSpec.rim rightEnd) = g := by
  have ne : rightEnd ≠ leftEnd := by
    intro e
    have := congrArg (fun z : S 0 => z.val 0) e
    norm_num [leftEnd,rightEnd,pole] at this
  have ht (z : S 0) : 1/2 < ‖(P202.Cellular.boundaryInclusion 1 z).val‖ := by
    change 1/2 < ‖z.val‖
    rw [mem_sphere_zero_iff_norm.mp z.property]; norm_num
  unfold weight
  change (if h : 1/2 < ‖(P202.Cellular.boundaryInclusion 1 leftEnd).val‖ then
    if diskDirection (P202.Cellular.boundaryInclusion 1 leftEnd) h = leftEnd then 1 else g else 1) = 1 ∧
    (if h : 1/2 < ‖(P202.Cellular.boundaryInclusion 1 rightEnd).val‖ then
    if diskDirection (P202.Cellular.boundaryInclusion 1 rightEnd) h = leftEnd then 1 else g else 1) = g
  simp only [dite_eq_left (ht _),diskDirection_boundary,if_neg ne,ite_true,and_true]

lemma direction_constant {x y : Disk} (p : Path x y) (hp : ∀ t, 1/2 < ‖(p t).val‖) (t : I) :
    diskDirection (p t) (hp t) = diskDirection (p 0) (hp 0) := by
  let d : C(I,DiskAttachmentProof.Collar 1) := ⟨fun s => ⟨p s,hp s⟩,by apply Continuous.subtype_mk; exact p.continuous⟩
  have hd : DiscreteTopology (P202.Cellular.Sphere 1) := RelativeCore.Completion.zeroDiscrete
  exact PreconnectedSpace.constant (inferInstance : PreconnectedSpace I)
    ((collarDirection 1).comp d).continuous (x := t) (y := 0)

lemma weight_constant (g : D') {x y : Disk} (p : Path x y) (hp : ∀ t, 1/2 < ‖(p t).val‖) :
    weight g x = weight g y := by
  have hw (t : I) : weight g (p t) = weight g (p 0) := by
    unfold weight
    rw [dite_eq_left (hp t),dite_eq_left (hp 0),direction_constant p hp t]
  exact (congrArg (weight g) p.source.symm).trans ((hw 1).symm.trans (congrArg (weight g) p.target))

lemma collar_val (J : Rep T D') (g : D') {x y : Disk} (p : Path x y)
    {b c : oldOpen a} (q : Path b c)
    (h : ∀ t, (q t).val = characteristic a (p t)) :
    val (FundamentalGroupoid.map (oldRetraction a) ⋙ J) q =
      val (potential (weight g)) p := by
  have hp (t : I) : 1/2 < ‖(p t).val‖ :=
    (characteristic_mem_oldOpen_iff a (p t)).mp (by rw [← h t]; exact (q t).property)
  refine (val_const J (p := q.map (oldRetraction a).continuous) (z := a (diskDirection (p 0) (hp 0))) ?_).trans ?_
  · intro t
    have hh : q t = ⟨characteristic a (p t),(characteristic_mem_oldOpen_iff a (p t)).mpr (hp t)⟩ := Subtype.ext (h t)
    exact (congrArg (oldRetraction a) hh).trans ((oldRetraction_characteristic a (p t) (hp t)).trans (congrArg a (direction_constant p hp t)))
  · change 1 = (weight g x)⁻¹ * weight g y
    rw [weight_constant g p hp,inv_mul_cancel]

lemma extend (J : Rep T D') (g : D') :
    ∃ K : Rep (Adj a) D',
      ambient (oldOpen a) ⋙ K = FundamentalGroupoid.map (oldRetraction a) ⋙ J ∧
      FundamentalGroupoid.map (characteristic a) ⋙ K = potential (weight g) := by
  let U := oldOpen a
  let V := diskOpen a
  let A := FundamentalGroupoid.map (oldRetraction a) ⋙ J
  let B := FundamentalGroupoid.map (liftDisk a) ⋙ potential (weight g)
  have eq : VanKampenAssembly.inclusion (Set.inter_subset_left : U ∩ V ⊆ U) ⋙ A =
      VanKampenAssembly.inclusion (Set.inter_subset_right : U ∩ V ⊆ V) ⋙ B := by
    apply val_ext
    intro x y p
    let q := p.map (inclusionMap (Set.inter_subset_left : U ∩ V ⊆ U)).continuous
    let r := p.map (inclusionMap (Set.inter_subset_right : U ∩ V ⊆ V)).continuous
    exact collar_val a J g (r.map (liftDisk a).continuous) q (fun t => (liftDisk_val a (r t)).symm)
  obtain ⟨K,⟨hA,hB⟩,_⟩ := binaryGroupoid (⟨U,oldOpen_isOpen a⟩ : TopologicalSpace.Opens _)
    (⟨V,diskOpen_isOpen a⟩ : TopologicalSpace.Opens _) (fun y => by
      change y ∈ oldOpen a ∪ diskOpen a
      rw [openCover]; trivial) A B eq
  change ambient U ⋙ K = A at hA
  change ambient V ⋙ K = B at hB
  refine ⟨K,hA,?_⟩
  apply local_ext (characteristic a ⁻¹' U) (characteristic a ⁻¹' V)
    ((oldOpen_isOpen a).preimage (characteristic a).continuous)
    ((diskOpen_isOpen a).preimage (characteristic a).continuous)
  · rw [← Set.preimage_union,show U ∪ V = Set.univ from openCover a,Set.preimage_univ]
  intro x y p hp
  let r := p.map (characteristic a).continuous
  rcases hp with hp|hp
  · have hr : ∀ t, r t ∈ U := hp
    let q := pathIn U (by simpa using hr 0) (by simpa using hr 1) r hr
    change val (ambient U ⋙ K) q = _
    rw [hA]
    exact collar_val a J g p q (fun t => rfl)
  · have hr : ∀ t, r t ∈ V := hp
    let q := pathIn V (by simpa using hr 0) (by simpa using hr 1) r hr
    change val (ambient V ⋙ K) q = _
    rw [hB]
    exact val_same (potential (weight g)) (p := q.map (liftDisk a).continuous)
      (q := p) (fun t => liftDisk_eq a (p t) (hr t))

abbrev atPt (J : Rep T D') (m : T) : Pi1 T m →* D' :=
  extractHom J (FundamentalGroupoid.mk m)

lemma val_loop (J : Rep T D') {x : T} (p : Path x x) :
    atPt J x (loopClass p) = val J p := rfl

lemma pi_loop (f : C(T,Y')) {x : T} (p : Path x x) :
    piMap f x (loopClass p) = loopClass (p.map f.continuous) := by
  apply pathClass_injective
  simp only [piMap,induced_pathClass,pathClass_loopClass,← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_cast]
  rfl

lemma old_val {J : Rep T D'} {K : Rep (Adj a) D'}
    (h : ambient (oldOpen a) ⋙ K = FundamentalGroupoid.map (oldRetraction a) ⋙ J)
    {x y : Adj a} (p : Path x y) (hp : ∀ t, p t ∈ oldOpen a)
    {x' y' : T} (q : Path x' y') (e : ∀ t, p t = P202.Cellular.DiskAttachment.inclusion a (q t)) :
    val K p = val J q := by
  let r := pathIn (oldOpen a) (by simpa using hp 0) (by simpa using hp 1) p hp
  change val (ambient (oldOpen a) ⋙ K) r = _
  rw [h,restrict_val]
  apply val_same
  intro t
  change oldRetraction a (r t) = _
  rw [show r t = oldInclusion a (q t) from Subtype.ext (e t),oldRetraction_oldInclusion]

lemma represent [PathConnectedSpace T] (m : T) (f : Pi1 T m →* D') :
    ∃ J : Rep T D', atPt J m = f := by
  let d : ∀ y : T, Path m y := fun y => if h : y = m then (Path.refl m).cast rfl h
    else PathConnectedSpace.somePath m y
  exact ⟨evaluateAmbient m d f,extract_evaluateAmbient m d (by simp [d]) f⟩

local notation "inc" => P202.Cellular.DiskAttachment.inclusion

lemma existence [PathConnectedSpace T] (m : T) {b c : Adj a}
    (u : Path (inc a m) b) (v : Path (inc a m) c) (w : Path b c)
    {l r : T} (L : Path m l) (R : Path m r)
    (hu : ∀ t, u t = inc a (L t)) (hv : ∀ t, v t = inc a (R t))
    (hw : ∀ t, w t = characteristic a (axis t))
    (f : Pi1 T m →* D') (g : D') :
    ∃ k : Pi1 (Adj a) (inc a m) →* D', k.comp (piMap (inc a) m) = f ∧
      k (loopClass ((u.trans w).trans v.symm)) = g := by
  obtain ⟨J,hJ⟩ := represent m f
  let t := (val J L)⁻¹ * g * val J R
  obtain ⟨K,hA,hB⟩ := extend a J t
  refine ⟨atPt K _,?_,?_⟩
  · apply MonoidHom.ext
    intro y
    obtain ⟨p,rfl⟩ := loopClass_surjective y
    rw [MonoidHom.comp_apply,pi_loop,← hJ,val_loop,val_loop]
    exact old_val a hA _ (fun s => inclusion_mem_oldOpen a (p s)) p (fun s => rfl)
  · have hu' := old_val a hA u (fun s => by rw [hu]; exact inclusion_mem_oldOpen a _) L hu
    have hv' := old_val a hA v (fun s => by rw [hv]; exact inclusion_mem_oldOpen a _) R hv
    have hw' : val K w = t := by
      rw [val_same K (q := axis.map (characteristic a).continuous) hw,← restrict_val,hB]
      change (weight t (CoreSpec.rim leftEnd))⁻¹ * weight t (CoreSpec.rim rightEnd) = _
      rw [(weight_ends t).1,(weight_ends t).2,inv_one,one_mul]
    rw [val_loop,val_trans,val_trans,val_symm,hu',hv',hw']
    simp [t,mul_assoc]

lemma ends (z : S 0) : z = leftEnd ∨ z = rightEnd := by
  have e := EuclideanSpace.real_norm_sq_eq z.val
  rw [mem_sphere_zero_iff_norm.mp z.property, one_pow, Fin.sum_univ_one] at e
  rcases sq_eq_one_iff.mp e.symm with h|h
  · right; apply Subtype.ext; ext i; fin_cases i; simp [rightEnd,pole,h]
  · left; apply Subtype.ext; ext i; fin_cases i; simp [leftEnd,pole,h]

lemma disk_unique (J K : Rep Disk D')
    (haxis : val J axis = val K axis)
    (h : ∀ z : Disk, ∃ (x : S 0) (p : Path (CoreSpec.rim x) z), val J p = val K p) :
    J = K := by
  haveI : ContractibleSpace Disk :=
    (convex_closedBall (0 : CoreSpec.E 1) 1).contractibleSpace
      ⟨0,Metric.mem_closedBall_self zero_le_one⟩
  have H (z : Disk) : ∃ p : Path (CoreSpec.rim leftEnd) z, val J p = val K p := by
    obtain ⟨x,p,hp⟩ := h z
    rcases ends x with rfl|rfl
    · exact ⟨p,hp⟩
    · exact ⟨axis.trans p,by rw [val_trans,val_trans,haxis,hp]⟩
  apply val_ext
  intro x y p
  obtain ⟨q,hq⟩ := H x
  obtain ⟨r,hr⟩ := H y
  have e := SimplyConnectedSpace.paths_homotopic p (q.symm.trans r)
  rw [val_hom J e,val_hom K e,val_trans,val_trans,val_symm,val_symm,hq,hr]

lemma adj_ext {J K : Rep (Adj a) D'} (h : ambient (oldOpen a) ⋙ J = ambient (oldOpen a) ⋙ K)
    (e : FundamentalGroupoid.map (characteristic a) ⋙ J =
      FundamentalGroupoid.map (characteristic a) ⋙ K) : J = K := by
  apply local_ext _ _ (oldOpen_isOpen a) (diskOpen_isOpen a) (openCover a)
  intro x y p hp
  rcases hp with hp|hp
  · let q := pathIn (oldOpen a) (by simpa using hp 0) (by simpa using hp 1) p hp
    exact congrArg (fun F : Rep (oldOpen a) D' => val F q) h
  · let q := pathIn (diskOpen a) (by simpa using hp 0) (by simpa using hp 1) p hp
    let r := q.map (liftDisk a).continuous
    have he (t : I) : (r.map (characteristic a).continuous) t = p t := liftDisk_val a (q t)
    rw [← val_same J he,← val_same K he,← restrict_val,← restrict_val,e]
    rfl

lemma old_agree {J K : Rep (Adj a) D'} (h : ambient (oldOpen a) ⋙ J = ambient (oldOpen a) ⋙ K)
    {x y : Adj a} (p : Path x y) (hp : ∀ t, p t ∈ oldOpen a) : val J p = val K p :=
  congrArg (fun F : Rep (oldOpen a) D' => val F
    (pathIn (oldOpen a) (by simpa using hp 0) (by simpa using hp 1) p hp)) h

lemma evaluate_reference {C : Type} [Groupoid.{0} C] (x : C) (d : ∀ y, x ⟶ y) (hd : d x = 𝟙 x)
    (f : (End x)ᵐᵒᵖ →* D') (y : C) :
    MulOpposite.unop ((evaluate x d f).map (d y)) = 1 := by
  change f (MulOpposite.op (End.of (d x ≫ d y ≫ inv (d y)))) = 1
  have he : End.of (d x ≫ d y ≫ inv (d y)) = (1 : End x) := by ext; simp [hd]
  rw [he]
  exact f.map_one

lemma normalized {x : T} (d : ∀ y, Path x y) (hd : d x = Path.refl x)
    (f : Pi1 T x →* D') (y : T) : val (evaluateAmbient x d f) (d y) = 1 := by
  let r : ∀ z : FundamentalGroupoid T, FundamentalGroupoid.mk x ⟶ z := fun z =>
    Path.Homotopic.Quotient.mk (d z.as)
  have he : r (FundamentalGroupoid.mk x) = 𝟙 _ := by
    change Path.Homotopic.Quotient.mk (d x) = Path.Homotopic.Quotient.mk (Path.refl x)
    rw [hd]
  exact evaluate_reference (FundamentalGroupoid.mk x) r he f (FundamentalGroupoid.mk y)

lemma same_old (m : T) (d : ∀ y, Path (inc a m) y)
    (hd : ∀ y ∈ oldOpen a, ∀ t, d y t ∈ oldOpen a)
    (f g : Pi1 (Adj a) (inc a m) →* D')
    (he : f.comp (piMap (inc a) m) = g.comp (piMap (inc a) m)) :
    ambient (oldOpen a) ⋙ evaluateAmbient _ d f = ambient (oldOpen a) ⋙ evaluateAmbient _ d g := by
  rw [evaluateAmbient_restrict _ _ (inclusion_mem_oldOpen a m) d hd f,
      evaluateAmbient_restrict _ _ (inclusion_mem_oldOpen a m) d hd g]
  apply congrArg (evaluateIn _ _ _ d hd)
  apply MonoidHom.ext
  intro x
  obtain ⟨b,rfl⟩ := (homotopyEquiv_induced_bijective
    (oldRetractionHomotopyEquiv a).symm m (oldInclusion a m) rfl).surjective x
  let i := oldInclusion a
  let j : C(oldOpen a,Adj a) := ⟨Subtype.val,continuous_subtype_val⟩
  change f (piMap j (i m) (piMap i m b)) = g (piMap j (i m) (piMap i m b))
  have eq := DFunLike.congr_fun (pi_comp i j m) b
  change piMap (inc a) m b = piMap j (i m) (piMap i m b) at eq
  rw [← eq]
  exact DFunLike.congr_fun he b

lemma reference [PathConnectedSpace T] (m : T) (l : Path (inc a m) (characteristic a (CoreSpec.rim leftEnd))) :
    ∃ d : ∀ y : Adj a, Path (inc a m) y, d (inc a m) = Path.refl _ ∧
      (∀ y ∈ oldOpen a, ∀ t, d y t ∈ oldOpen a) ∧
      ∀ z : Disk, characteristic a z ∉ oldOpen a →
        ∃ p : Path (CoreSpec.rim leftEnd) z,
          d (characteristic a z) = l.trans (p.map (characteristic a).continuous) := by
  haveI := oldOpen_pathConnectedSpace a
  haveI : PathConnectedSpace Disk := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_closedBall (0 : CoreSpec.E 1) 1).isPathConnected
      ⟨0,Metric.mem_closedBall_self zero_le_one⟩)
  have hv (y : Adj a) (hy : y ∉ oldOpen a) : y ∈ diskOpen a :=
    Or.resolve_left (show y ∈ oldOpen a ∪ diskOpen a by rw [openCover]; trivial) hy
  let p (z : Disk) := PathConnectedSpace.somePath (CoreSpec.rim leftEnd) z
  let d : ∀ y : Adj a, Path (inc a m) y := fun y =>
    if h : y = inc a m then (Path.refl _).cast rfl h
    else if hy : y ∈ oldOpen a then
      (PathConnectedSpace.somePath (oldInclusion a m) (⟨y,hy⟩ : oldOpen a)).map continuous_subtype_val
    else (l.trans ((p (liftDisk a ⟨y,hv y hy⟩)).map (characteristic a).continuous)).cast rfl
      (liftDisk_val a ⟨y,hv y hy⟩).symm
  refine ⟨d,by simp [d],?_,?_⟩
  · intro y hy t
    unfold d
    split
    · exact inclusion_mem_oldOpen a m
    · exact (PathConnectedSpace.somePath (oldInclusion a m) (⟨y,hy⟩ : oldOpen a) t).property
  · intro z hz
    have ne : characteristic a z ≠ inc a m := fun e => hz (e.symm ▸ inclusion_mem_oldOpen a m)
    refine ⟨p z,?_⟩
    unfold d
    rw [dite_eq_right ne,dite_eq_right hz]
    have aux (w : Disk) (ew : w = z) (e : characteristic a z = characteristic a w) :
        (l.trans ((p w).map (characteristic a).continuous)).cast rfl e =
        l.trans ((p z).map (characteristic a).continuous) := by subst w; rfl
    exact aux _ (liftDisk_eq a z (hv _ hz)) (liftDisk_val a ⟨_,hv _ hz⟩).symm

lemma radial_agree {J K : Rep (Adj a) D'} (h : ambient (oldOpen a) ⋙ J = ambient (oldOpen a) ⋙ K)
    (z : Disk) (hz : characteristic a z ∈ oldOpen a) :
    ∃ (x : S 0) (p : Path (CoreSpec.rim x) z),
      val (FundamentalGroupoid.map (characteristic a) ⋙ J) p =
      val (FundamentalGroupoid.map (characteristic a) ⋙ K) p := by
  have ht := (characteristic_mem_oldOpen_iff a z).mp hz
  let p : Path z (CoreSpec.rim (diskDirection z ht)) :=
    ⟨⟨_,radialPoint_continuous z ht⟩,radialPoint_zero z ht, radialPoint_one z ht⟩
  exact ⟨_,p.symm,old_agree a h (p.symm.map (characteristic a).continuous)
    (fun t => radialPoint_mem_oldOpen a z ht (unitInterval.symm t))⟩

lemma unique [PathConnectedSpace T] (m : T) {b c : Adj a}
    (u : Path (inc a m) b) (v : Path (inc a m) c) (w : Path b c)
    (hu : ∀ t, u t ∈ oldOpen a) (hv : ∀ t, v t ∈ oldOpen a)
    (hw : ∀ t, w t = characteristic a (axis t))
    (f g : Pi1 (Adj a) (inc a m) →* D')
    (he : f.comp (piMap (inc a) m) = g.comp (piMap (inc a) m))
    (ht : f (loopClass ((u.trans w).trans v.symm)) = g (loopClass ((u.trans w).trans v.symm))) :
    f = g := by
  have hb : b = characteristic a (CoreSpec.rim leftEnd) := by simpa using hw 0
  let l := u.cast rfl hb.symm
  obtain ⟨d,hd,hU,hV⟩ := reference a m l
  let J := evaluateAmbient _ d f
  let K := evaluateAmbient _ d g
  have hf : atPt J (inc a m) = f := extract_evaluateAmbient _ d hd f
  have hg : atPt K (inc a m) = g := extract_evaluateAmbient _ d hd g
  have h : ambient (oldOpen a) ⋙ J = ambient (oldOpen a) ⋙ K := same_old a m d hU f g he
  have H : J = K := by
    apply adj_ext a h
    apply disk_unique
    · rw [← hf,← hg,val_loop,val_loop,val_trans,val_trans,val_trans,val_trans,
        val_symm,val_symm,old_agree a h u hu,old_agree a h v hv] at ht
      have ew : val J w = val K w := mul_left_cancel (mul_right_cancel ht)
      rw [restrict_val,restrict_val,← val_same J (p := w) (q := axis.map (characteristic a).continuous) hw,← val_same K (p := w) (q := axis.map (characteristic a).continuous) hw]
      exact ew
    · intro z
      by_cases hz : characteristic a z ∈ oldOpen a
      · exact radial_agree a h z hz
      obtain ⟨p,hp⟩ := hV z hz
      have E : val J (d (characteristic a z)) = val K (d (characteristic a z)) :=
        (normalized d hd f _).trans (normalized d hd g _).symm
      rw [hp,val_trans,val_trans,old_agree a h l hu] at E
      exact ⟨leftEnd,p,mul_left_cancel E⟩
  exact hf.symm.trans ((congrArg (fun L => atPt L (inc a m)) H).trans hg)

theorem free : cellFree := by
  intro T _ _ a _ m F s e b c u v w hu hv hw G _ f g
  let p (x : S 0) : Path m (a x) :=
    ⟨⟨fun t => F (t,x),by fun_prop⟩,s x,e x⟩
  obtain ⟨k,hk,ht⟩ := existence a m u v w (p leftEnd) (p rightEnd) hu hv hw f g
  refine ⟨k,⟨hk,ht⟩,?_⟩
  rintro j ⟨hj,hg⟩
  exact unique a m u v w (fun t => by rw [hu]; exact inclusion_mem_oldOpen a _)
    (fun t => by rw [hv]; exact inclusion_mem_oldOpen a _) hw j k
    (hj.trans hk.symm) (hg.trans ht.symm)

end Cell

theorem addLoop : NormalPiSpec.addType := addOfCellFree Cell.free

end IndexGeometry.TOP08.Support.NormalPiAdd
