import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result3_3
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_2
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result3_2
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Gluing

noncomputable section
open JointGeometry.Spectra.Specs P202.Cellular
open scoped unitInterval
namespace IndexGeometry.TOP05.RelativeSequence
open BundleKSpec GluingSpec CofiberSpec
universe u v
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
variable {A X B Y : BasedSpace.{u}}

structure Good (X : BasedSpace.{u}) : Prop where
  compact : CompactSpace X
  sep : T2Space X
  shrink : ∃ H : C(I × X,X), (∀ x, H (0,x) = x) ∧ (∀ s, H (s,X.point) = X.point) ∧
    ∃ U : Set X, IsOpen U ∧ X.point ∈ U ∧ ∀ x ∈ U, H (1,x) = X.point

variable {T : Type u} [TopologicalSpace T] [T2Space T] [CompactSpace T]

lemma plusGood (T : Type u) [TopologicalSpace T] [T2Space T] [CompactSpace T] :
    Good (pointed T) := by
  refine ⟨inferInstanceAs (CompactSpace (T ⊕ PUnit.{u+1})),
    inferInstanceAs (T2Space (T ⊕ PUnit.{u+1})),ContinuousMap.snd,fun _ => rfl,fun _ => rfl,
    Set.range (Sum.inr : PUnit.{u+1} → T ⊕ PUnit.{u+1}),isOpen_range_inr,⟨_,rfl⟩,?_⟩
  rintro _ ⟨⟨⟩,rfl⟩
  rfl

def deform (s t : I) : I := Set.projIcc 0 1 zero_le_one
  ((t : ℝ) + s * (t - 1/2))

lemma d0 (s : I) : deform s 0 = 0 := by
  apply Subtype.ext
  simp [deform,Set.projIcc,s.property.1]

lemma d1 (s : I) : deform s 1 = 1 := by
  apply Subtype.ext
  simp [deform,Set.projIcc]
  rw [min_eq_left (by linarith [s.property.1]), max_eq_right zero_le_one]

lemma susGood (h : Good X) : Good (suspension X) := by
  let := h.compact
  let := h.sep
  let D : Set (I × X) := {p | p.1 = 0 ∨ p.1 = 1 ∨ p.2 = X.point}
  have hd : IsClosed D := (isClosed_eq continuous_fst continuous_const).union
    ((isClosed_eq continuous_fst continuous_const).union (isClosed_eq continuous_snd continuous_const))
  have ht : T2Space (suspension X) := Gluing.hausdorffQuot hd
  refine ⟨inferInstanceAs (CompactSpace (Quot (collapseRel (· ∈ D)))),ht,?_⟩
  obtain ⟨H,h0,hp,U,ho,hu,he⟩ := h.shrink
  let F : C(I × I × X,suspension X) :=
    ⟨fun p => suspMk X (deform p.1 p.2.1) (H (p.1,p.2.2)),
    (continuous_suspMk X).comp ((show Continuous (fun p : I × I × X => deform p.1 p.2.1) by
      unfold deform; fun_prop).prodMk (H.continuous.comp (continuous_fst.prodMk continuous_snd.snd)))⟩
  let L := Cofiber.susFamily (X := X) (Y := suspension X) F
    (fun s _ => suspMk_eq_point (.inl (d0 s)))
    (fun s _ => suspMk_eq_point (.inr (.inl (d1 s))))
    (fun s _ => suspMk_eq_point (.inr (.inr (hp s))))
  have eq (s t : I) (x : X) : L (s,suspMk X t x) = suspMk X (deform s t) (H (s,x)) := rfl
  let V : Set (I × X) := {p | (p.1 : ℝ) < 1/4 ∨ 3/4 < (p.1 : ℝ) ∨ p.2 ∈ U}
  have vo : IsOpen V := (isOpen_lt continuous_fst.subtype_val continuous_const).union
    ((isOpen_lt continuous_const continuous_fst.subtype_val).union (ho.preimage continuous_snd))
  let q := fun p : I × X => suspMk X p.1 p.2
  refine ⟨L,Cofiber.susInd X ?_,fun s => suspMk_eq_point (.inl (d0 s)),
    (q '' Vᶜ)ᶜ, (vo.isClosed_compl.isCompact.image (continuous_suspMk X)).isClosed.isOpen_compl,?_,?_⟩
  · intro t x
    rw [eq,h0,show deform 0 t = t by simp [deform]]
  · rintro ⟨⟨t,x⟩,hn,e⟩
    have ee : (t = 0 ∨ t = 1 ∨ x = X.point) := by
      let z := fun p : I × X => p ∈ D
      have c : ∀ a b, collapseRel (· ∈ D) a b → z a = z b :=
        fun _ _ hab => propext ⟨fun _ => hab.2,fun _ => hab.1⟩
      exact (congrArg (Quot.lift z c) e).mpr (.inl rfl)
    apply hn
    change (t : ℝ) < 1/4 ∨ 3/4 < (t : ℝ) ∨ x ∈ U
    rcases ee with rfl|rfl|rfl
    · left; norm_num
    · right; left; norm_num
    exact Or.inr (Or.inr hu)
  · refine Cofiber.susInd X ?_
    intro t x hx
    have m : (t,x) ∈ V := by by_contra n; exact hx ⟨(t,x),n,rfl⟩
    rw [eq]
    apply suspMk_eq_point
    change (t : ℝ) < 1/4 ∨ 3/4 < (t : ℝ) ∨ x ∈ U at m
    rcases m with m|m|m
    · left; apply Subtype.ext
      simp [deform,Set.projIcc]; right; linarith
    · right; left; apply Subtype.ext
      simp [deform,Set.projIcc]; rw [min_eq_left (by linarith),max_eq_right zero_le_one]
    exact Or.inr (Or.inr (he x m))

lemma move (h : Good X) {Z : Type v} [TopologicalSpace Z] (f : C(X,Z)) (p : C(I,Z))
    (hp : p 0 = f X.point) :
    ∃ g : C(X,Z), ∃ H : f.Homotopy g, g X.point = p 1 ∧
      ∀ t, ∃ s, H (t,X.point) = p s := by
  classical
  let := h.compact
  let := h.sep
  obtain ⟨L,h0,hx,U,ho,hu,he⟩ := h.shrink
  obtain ⟨a,ha,hb,hc⟩ := exists_continuous_zero_one_of_isClosed ho.isClosed_compl
    (isClosed_singleton (x := X.point)) (by simp [hu])
  let k : C(X,I) := ⟨fun x => ⟨a x,hc x⟩,a.continuous.subtype_mk _⟩
  let d : C(X,X) := ⟨fun x => L (1,x),L.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let v := fun z : I × X => if z.2 ∈ U then p (z.1 * k z.2) else f (d z.2)
  have cv : Continuous v := by
    refine Continuous.if ?_ (p.continuous.comp (continuous_fst.mul (k.continuous.comp continuous_snd)))
      (f.continuous.comp (d.continuous.comp continuous_snd))
    intro z hz
    have hn : z.2 ∉ U := by
      intro m
      apply hz.2
      change z ∈ interior (Prod.snd ⁻¹' U)
      rw [(ho.preimage continuous_snd).interior_eq]; exact m
    have eq : d z.2 = X.point :=
      closure_minimal (t := {w : I × X | d w.2 = X.point}) (fun w hw => he w.2 hw)
        (isClosed_eq (d.continuous.comp continuous_snd) continuous_const) hz.1
    rw [show k z.2 = 0 from Subtype.ext (ha hn),mul_zero,hp,eq]
  let g : C(X,Z) := ⟨fun x => v (1,x),cv.comp (continuous_const.prodMk continuous_id)⟩
  let H : f.Homotopy (f.comp d) := ⟨f.comp L,fun x => congrArg f (h0 x),fun _ => rfl⟩
  let K : (f.comp d).Homotopy g := ⟨⟨v,cv⟩,by
    intro x
    change v (0,x) = f (d x)
    by_cases m : x ∈ U
    · simp [v,m,hp,show d x = X.point from he x m]
    simp [v,m],fun _ => rfl⟩
  have vk (t : I) : K (t,X.point) = p t := by
    change v (t,X.point) = _
    simp [v,hu,show k X.point = 1 from Subtype.ext (hb (Set.mem_singleton _))]
  refine ⟨g,H.trans K,vk 1,fun t => ?_⟩
  rw [ContinuousMap.Homotopy.trans_apply]
  split
  · exact ⟨0,(congrArg f (hx _)).trans hp.symm⟩
  · exact ⟨_,vk _⟩

open StableGrass GrassSpec
variable {U : Tower}

lemma straighten {Z : Type} [TopologicalSpace Z] [SimplyConnectedSpace Z]
    (h : Good X) {a b : C(X,Z)} (e : a X.point = b X.point) (l : a.Homotopic b) :
    a.HomotopicRel b {X.point} := by
  obtain ⟨H⟩ := l
  let P : C(X,C(I,Z)) := ContinuousMap.curry
    (⟨fun z => H (z.2,z.1),H.continuous.comp continuous_swap⟩ : C(X × I,Z))
  let p : Path (a X.point) (a X.point) :=
    ⟨P X.point,H.apply_zero _,(H.apply_one _).trans e.symm⟩
  obtain ⟨D⟩ := SimplyConnectedSpace.paths_homotopic p (Path.refl _)
  let K := ContinuousMap.curry (⟨D,D.continuous⟩ : C(I × I,Z))
  obtain ⟨Q,L,hQ,hL⟩ := move h P K (ContinuousMap.ext fun t => D.apply_zero t)
  let F (s : I) : C(X,Z) := ⟨fun x => Q x s,Q.continuous.eval continuous_const⟩
  have side (s : I) (c : C(X,Z)) (hc : ∀ x, H (s,x) = c x)
      (fix : ∀ t, D (t,s) = c X.point) : c.HomotopicRel (F s) {X.point} := by
    refine ⟨⟨⟨⟨fun z => L z s,L.continuous.eval continuous_const⟩,?_,?_⟩,?_⟩⟩
    · exact fun x => (congrArg (fun f : C(I,Z) => f s) (L.apply_zero x)).trans (hc x)
    · exact fun x => congrArg (fun f : C(I,Z) => f s) (L.apply_one x)
    · rintro t _ rfl
      obtain ⟨r,hr⟩ := hL t
      exact (congrArg (fun f : C(I,Z) => f s) hr).trans (fix r)
  have mid : (F 0).HomotopicRel (F 1) {X.point} := by
    refine ⟨⟨⟨⟨fun z => Q z.2 z.1,(Q.continuous.comp continuous_snd).eval continuous_fst⟩,
      fun _ => rfl,fun _ => rfl⟩,?_⟩⟩
    rintro t _ rfl
    change Q X.point t = Q X.point 0
    rw [hQ]
    exact (D.apply_one t).trans (D.apply_one 0).symm
  exact (side 0 a H.apply_zero (Path.Homotopy.source D)).trans
    (mid.trans (side 1 b H.apply_one (fun t => (Path.Homotopy.target D t).trans e)).symm)

def dest (w : U.space) : BasedSpace.{u} :=
  based (ULift.{u} (Target U)) (ULift.up (0,w))

variable {w : U.space}

def down (b : BasedMap X (dest w)) : C(X,Target U) :=
  ⟨fun x => (b x).down,continuous_uliftDown.comp b.hom.continuous⟩

lemma repBased (ht : ordinaryTower.{u} ℂ U) (w : U.space) (h : Good X) (z : R X) :
    ∃ b : BasedMap X (dest w), StableGrass.Represents U z.val (down b) := by
  let := h.compact
  let := h.sep
  let := Grassmann.connected.2.2 U ht
  obtain ⟨f,hf⟩ := exists_rep U z.val
  have r := (rank_rep hf X.point).trans ((eval_zero _ _).mp z.property)
  let p := PathConnectedSpace.somePath (f X.point).2 w
  let q : C(I,Target U) := ⟨fun s => (0,p s),continuous_const.prodMk p.continuous⟩
  obtain ⟨g,H,e,_⟩ := move h f q (Prod.ext r.symm p.source)
  have eg : g X.point = (0,w) := e.trans (Prod.ext rfl p.target)
  refine ⟨⟨⟨fun x => ULift.up (g x),continuous_uliftUp.comp g.continuous⟩,
    congrArg ULift.up eg⟩,?_⟩
  obtain ⟨E,s,eq,N,j,d,hd,L⟩ := hf
  exact ⟨E,s,eq,N,j,d,hd,(ContinuousMap.Homotopic.symm ⟨H⟩).trans L⟩

lemma basedRep (ht : ordinaryTower.{u} ℂ U) (h : Good X) (b : BasedMap X (dest w)) :
    ∃ z : R X, StableGrass.Represents U z.val (down b) := by
  let := h.compact
  let := h.sep
  obtain ⟨z,hz⟩ := (classification ht (X := X)).2.1 (down b)
  exact ⟨⟨z,(eval_zero _ _).mpr ((rank_rep hz _).symm.trans
    (congrArg (fun a : ULift.{u} (Target U) => a.down.1) b.point_eq))⟩,hz⟩

lemma repEq (ht : ordinaryTower.{u} ℂ U) (h : Good X) {z y : R X}
    {b c : BasedMap X (dest w)} (hb : StableGrass.Represents U z.val (down b))
    (hc : StableGrass.Represents U y.val (down c)) :
    z = y ↔ cls b = cls c := by
  let := h.compact
  let := h.sep
  let := Grassmann.connected.2.2 U ht
  have iff := (classification ht (X := X)).2.2.1 _ _ _ _ hb hc
  constructor
  · rintro rfl
    let π : C(Target U,U.space) := ContinuousMap.snd
    obtain ⟨H⟩ := straighten h (a := π.comp (down b)) (b := π.comp (down c))
      (congrArg (fun a : ULift.{u} (Target U) => a.down.2) (b.point_eq.trans c.point_eq.symm))
      ((ContinuousMap.Homotopic.refl π).comp (iff.mp rfl))
    refine Cofiber.rel ⟨fun p => ULift.up (((down b) p.2).1,H p),
      continuous_uliftUp.comp (((down b).continuous.comp continuous_snd).fst.prodMk H.continuous)⟩
      (fun x => congrArg ULift.up (Prod.ext rfl (H.apply_zero x)))
      (fun x => congrArg ULift.up (Prod.ext ((rank_rep hb x).trans (rank_rep hc x).symm) (H.apply_one x))) ?_
    exact fun s => Eq.trans (b := b X.point) (congrArg ULift.up (Prod.ext rfl (H.eq_fst s (Set.mem_singleton _)))) b.point_eq
  · intro e
    let d : C(dest w,Target U) := ⟨ULift.down,continuous_uliftDown⟩
    exact Subtype.ext (iff.mpr ((ContinuousMap.Homotopic.refl d).comp (Cofiber.hom e).homotopic))

lemma induced (ha : Good A) (hx : Good X) (f : BasedMap A X) :
    ∃ p, Induced f p := by
  let := ha.compact
  let := ha.sep
  let := hx.compact
  let := hx.sep
  obtain ⟨P,hP,_⟩ := BundleGroup.pull f.hom
  have ker (z : R X) : P z.val ∈ (evaluation ℂ A.point).ker := by
    apply (eval_zero _ _).mpr
    have e := (eval_zero _ _).mp z.property
    obtain ⟨E,n,eq⟩ := BundleGroup.normal z.val
    rw [eq,map_sub,hP,hP,map_sub,Gluing.rankBundle,Gluing.rankBundle]
    rw [eq,map_sub,Gluing.rankBundle,Gluing.rankBundle] at e
    change (E.rank (f A.point) : ℤ) - (n : ℤ) = 0
    rw [BasedMap.point_eq]
    exact e
  exact ⟨(P.comp (evaluation ℂ X.point).ker.subtype).codRestrict _ ker,P,hP,fun _ => rfl⟩

lemma repPull (ha : Good A) (hx : Good X) {f : BasedMap A X} {p : R X →+ R A}
    (hp : Induced f p) {z : R X} {b : BasedMap X (dest w)}
    (hb : StableGrass.Represents U z.val (down b)) :
    StableGrass.Represents U (p z).val (down (b.comp f)) := by
  let := ha.compact
  let := ha.sep
  let := hx.compact
  let := hx.sep
  obtain ⟨P,hP,e⟩ := hp
  rw [e]
  exact natural f.hom P hP hb

lemma kExact (ha : Good A) (hx : Good X) (hb : Good B)
    {f : BasedMap A X} {g : BasedMap X B} (h : Exact f g) : KExact f g := by
  obtain ⟨p,hp⟩ := induced ha hx f
  obtain ⟨q,hq⟩ := induced hx hb g
  obtain ⟨U,w,ht,_⟩ := representation.{u}
  let W := U.inc 0 w
  obtain ⟨a,ea⟩ := repBased ht W ha 0
  obtain ⟨s,hs⟩ := induced ha ha (.const A A)
  have ez := repPull ha ha hs ea
  rw [map_zero] at ez
  have en : a.comp (.const A A) = BasedMap.const _ _ := BasedMap.ext fun _ => a.point_eq
  rw [en] at ez
  refine ⟨p,q,hp,hq,fun z => ?_⟩
  obtain ⟨b,eb⟩ := repBased ht W hx z
  rw [repEq ht ha (repPull ha hx hp eb) ez]
  change pull f (dest W) (cls b) = _ ↔ _
  rw [(h (dest W)).2.2]
  constructor
  · rintro ⟨⟨c⟩,ec⟩
    obtain ⟨y,ey⟩ := basedRep ht hb c
    exact ⟨y,(repEq ht hx (repPull hx hb hq ey) eb).mpr ec⟩
  · rintro ⟨y,ey⟩
    obtain ⟨c,ec⟩ := repBased ht W hb y
    exact ⟨cls c,(repEq ht hx (repPull hx hb hq ec) eb).mp ey⟩

lemma allK (ha : Good A) (hx : Good X) (hb : Good B)
    {f : BasedMap A X} {g : BasedMap X B} (h : Exact f g) (n : ℕ) :
    AllStages f g n := by
  induction n generalizing A X B with
  | zero => exact kExact ha hx hb h
  | succ n ih => exact ih (susGood ha) (susGood hx) (susGood hb) (Cofiber.suspendExact h)

variable {D : Set T}

lemma descendPath (h : IsClosed D) (H : C(I × T,Y)) (he : ∀ s (a : D), H (s,a.val) = Y.point) :
    ∃ L : C(I × pairSpace D h,Y), (∀ s x, L (s,collapse D h x) = H (s,x)) ∧
      ∀ s, L (s,(pairSpace D h).point) = Y.point := by
  let K : C(T × I,Y) := ⟨fun p => H (p.2,p.1),H.continuous.comp continuous_swap⟩
  obtain ⟨m,hm,hp⟩ := Gluing.Descent.liftPair h K.curry (ContinuousMap.const I Y.point)
    (fun a => ContinuousMap.ext fun s => he s a)
  exact ⟨⟨fun p => m p.2 p.1,(m.continuous.comp continuous_snd).eval continuous_fst⟩,
    fun s x => DFunLike.congr_fun (hm x) s,fun s => DFunLike.congr_fun hp s⟩

variable [CWStructure T] (S : Subcomplex T) (h : IsClosed S.carrier)

lemma pairGood : Good (pairSpace S.carrier h) := by
  let Q := pairSpace S.carrier h
  let j := collapse S.carrier h
  let W := {p : I × Q // p.1 = 0 ∨ p.2 = Q.point}
  let f : C(T,W) := ⟨fun x => ⟨(0,j x),Or.inl rfl⟩,
    (continuous_const.prodMk j.continuous).subtype_mk _⟩
  let g := ContinuousMap.const S (⟨(1,Q.point),Or.inr rfl⟩ : W)
  obtain ⟨F,H,e⟩ := P202.Topology.cwHomotopyExtension T W S f g
    ⟨⟨fun p => ⟨(p.1,Q.point),Or.inr rfl⟩,(continuous_fst.prodMk continuous_const).subtype_mk _⟩,
      fun a => Subtype.ext (Prod.ext rfl (Gluing.collapse_on h a).symm),fun _ => rfl⟩
  have eq (s : I) (a : S) : (H (s,a.val)).val = (s,Q.point) := congrArg Subtype.val (e s a)
  let K : C(I × T,Q) := ⟨fun p => (H p).val.2,H.continuous.subtype_val.snd⟩
  obtain ⟨L,hL,ep⟩ := descendPath (Y := Q) h K (fun s a => congrArg Prod.snd (eq s a))
  let height : C(T,I) := ⟨fun x => (H (1,x)).val.1,
    (H.continuous.comp (continuous_const.prodMk continuous_id)).subtype_val.fst⟩
  obtain ⟨u,hu,hp⟩ := Gluing.Descent.liftPair h height 1 (fun a => congrArg Prod.fst (eq 1 a))
  refine ⟨Gluing.compactPair h,Gluing.hausdorffPair h,L,?_,ep,
    {y | u y ≠ 0},isOpen_ne_fun u.continuous continuous_const,?_,?_⟩
  · intro y
    rcases Gluing.Classification.cover h y with rfl|⟨x,rfl⟩
    · exact ep 0
    rw [hL]
    exact congrArg (fun p : W => p.val.2) (H.apply_zero x)
  · exact fun e => one_ne_zero (hp.symm.trans e)
  · intro y hy
    rcases Gluing.Classification.cover h y with rfl|⟨x,rfl⟩
    · exact ep 1
    rw [hL]
    exact (H (1,x)).property.resolve_left (fun m => hy ((hu x).trans m))

omit [T2Space T] [CompactSpace T] [CWStructure T] in
lemma plusPath (H : C(I × T,Y)) : ∃ L : C(I × pointed T,Y),
    (∀ s x, L (s,Sum.inl x) = H (s,x)) ∧ ∀ s, L (s,(pointed T).point) = Y.point := by
  let K : C(T × I,Y) := ⟨fun p => H (p.2,p.1),H.continuous.comp continuous_swap⟩
  let m : C(pointed T,C(I,Y)) := ⟨Sum.elim K.curry (fun _ => ContinuousMap.const _ Y.point),
    continuous_sum_dom.mpr ⟨K.curry.continuous,continuous_const⟩⟩
  exact ⟨⟨fun p => m p.2 p.1,(m.continuous.comp continuous_snd).eval continuous_fst⟩,
    fun _ _ => rfl,fun _ => rfl⟩

lemma compareCone :
    let i := incl S.carrier
    let Q := pairSpace S.carrier h
    ∃ (q : BasedMap (mappingCone i) Q) (r : BasedMap Q (mappingCone i)),
      q.comp (coneInclusion i) = extend (collapse S.carrier h) ∧
      (∀ t a, q (coneCylinder i (t,a)) = Q.point) ∧
      cls (q.comp r) = cls (.id _) ∧ cls (r.comp q) = cls (.id _) := by
  let i := incl S.carrier
  let Q := pairSpace S.carrier h
  let j := extend (collapse S.carrier h)
  let k := coneInclusion i
  let q := Cofiber.glue i j (ContinuousMap.const _ Q.point)
    (by rintro (a|⟨⟩); exact (Gluing.collapse_on h a).symm; rfl)
    (fun _ => rfl) (fun _ => rfl)
  let f : C(T,mappingCone i) := ⟨fun x => k (Sum.inl x),k.hom.continuous.comp continuous_inl⟩
  obtain ⟨F,H,e⟩ := P202.Topology.cwHomotopyExtension T (mappingCone i) S f
    (ContinuousMap.const _ (mappingCone i).point)
    ⟨⟨fun z => coneCylinder i (z.1,Sum.inl z.2),
      (coneCylinder i).continuous.comp (continuous_fst.prodMk (continuous_inl.comp continuous_snd))⟩,
      fun a => coneCylinder_zero i (Sum.inl a),fun a => coneCylinder_one i (Sum.inl a)⟩
  have he (s : I) (a : S) : H (s,a.val) = coneCylinder i (s,Sum.inl a) := e s a
  obtain ⟨R₀,hr,hp⟩ := Gluing.Descent.liftPair h F (mappingCone i).point
    (fun a => (H.apply_one _).symm.trans ((he 1 a).trans (coneCylinder_one i _)))
  let r : BasedMap Q (mappingCone i) := ⟨R₀,hp⟩
  refine ⟨q,r,rfl,fun _ _ => rfl,Eq.symm ?_,Eq.symm ?_⟩
  · obtain ⟨L,hl,ep⟩ := descendPath (Y := Q) h (q.hom.comp H.toContinuousMap)
      (fun s a => congrArg q (he s a))
    refine Cofiber.rel L ?_ ?_ ep
    · intro y
      rcases Gluing.Classification.cover h y with rfl|⟨x,rfl⟩
      · exact ep 0
      exact (hl 0 x).trans (congrArg q (H.apply_zero x))
    · intro y
      rcases Gluing.Classification.cover h y with rfl|⟨x,rfl⟩
      · exact (ep 1).trans (q.comp r).point_eq.symm
      exact (hl 1 x).trans (congrArg q ((H.apply_one x).trans (hr x).symm))
  · obtain ⟨M,hm,mp⟩ := plusPath (Y := mappingCone i) H.toContinuousMap
    have seam (s : I) (a : pointed S.carrier) : M (s,i a) = coneCylinder i (s,a) := by
      rcases a with a|⟨⟩
      · exact (hm s a.val).trans (he s a)
      exact (mp s).trans (coneCylinder_point i s).symm
    let v : C(I × I × pointed S.carrier,mappingCone i) :=
      ⟨fun z => coneCylinder i (max z.1 z.2.1,z.2.2),
        (coneCylinder i).continuous.comp ((continuous_fst.max continuous_snd.fst).prodMk continuous_snd.snd)⟩
    let L := Cofiber.family i M v (fun s a => by
      change coneCylinder i (max s 0,a) = M (s,i a)
      rw [max_eq_left (show 0 ≤ s from s.property.1),seam]) (fun s a => by
      change coneCylinder i (max s 1,a) = M (s,(pointed T).point)
      rw [max_eq_right (show s ≤ 1 from s.property.2),coneCylinder_one,mp])
      (fun s t => (coneCylinder_point i _).trans (mp s).symm)
    refine Cofiber.rel L (Cofiber.coneInd i ?_ ?_) (Cofiber.coneInd i ?_ ?_) mp
    · rintro (x|⟨⟩)
      · exact (hm 0 x).trans (H.apply_zero x)
      exact mp 0
    · intro t a
      exact congrArg (fun u => coneCylinder i (u,a)) (max_eq_right (show 0 ≤ t from t.property.1))
    · rintro (x|⟨⟩)
      · exact (hm 1 x).trans ((H.apply_one x).trans (hr x).symm)
      exact (mp 1).trans hp.symm
    · intro t a
      change coneCylinder i (max 1 t,a) = r Q.point
      rw [max_eq_left (show t ≤ 1 from t.property.2),coneCylinder_one,r.point_eq]

lemma pullComp (f : BasedMap A X) (g : BasedMap X B) (z : Spaces.Classes B Y) :
    pull (g.comp f) Y z = pull f Y (pull g Y z) := by
  induction z using Quotient.inductionOn with
  | _ b => rfl

lemma undo {f : BasedMap A X} {g : BasedMap X A} (e : cls (g.comp f) = cls (.id _))
    (z : Spaces.Classes A Y) : pull f Y (pull g Y z) = z := by
  induction z using Quotient.inductionOn with
  | _ b => exact Quotient.sound ((Cofiber.hom e).comp_continuousMap b.hom)

lemma transfer {C : BasedSpace.{u}} (f : BasedMap A X) (q : BasedMap (mappingCone f) C)
    (r : BasedMap C (mappingCone f)) (eq : cls (q.comp r) = cls (.id _))
    (er : cls (r.comp q) = cls (.id _)) :
    Exact f (q.comp (coneInclusion f)) ∧
    Exact (q.comp (coneInclusion f)) ((Cofiber.boundary f).comp r) ∧
    Exact ((Cofiber.boundary f).comp r) (suspMap f) := by
  let k := coneInclusion f
  let b := Cofiber.boundary f
  refine ⟨fun Y => ⟨rfl,rfl,fun z => ?_⟩,fun Y => ⟨rfl,rfl,fun z => ?_⟩,
    fun Y => ⟨rfl,rfl,fun z => ?_⟩⟩
  · rw [((Cofiber.first f) Y).2.2]
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨pull r Y y,(pullComp k q _).trans (congrArg (pull k Y) (undo er y))⟩
    · rintro ⟨y,rfl⟩
      exact ⟨pull q Y y,(pullComp k q _).symm⟩
  · rw [pullComp,((Cofiber.second f) Y).2.2]
    constructor
    · rintro ⟨y,hy⟩
      exact ⟨y,(pullComp r b _).trans ((congrArg (pull r Y) hy).trans (undo eq z))⟩
    · rintro ⟨y,rfl⟩
      rw [pullComp,undo er]
      exact ⟨y,rfl⟩
  · rw [pullComp,← ((Cofiber.third f) Y).2.2]
    constructor
    · intro e
      exact (undo er (pull b Y z)).symm.trans (congrArg (pull q Y) e)
    · intro e
      rw [e]; rfl

omit [CWStructure T] in
lemma plusIso (T : Type u) [TopologicalSpace T] [T2Space T] [CompactSpace T] :
    ∃ e, restricts T e := by
  have hx := plusGood T
  let := hx.compact
  let := hx.sep
  let i : C(T,pointed T) := ⟨Sum.inl,continuous_inl⟩
  obtain ⟨P,hP,_⟩ := BundleGroup.pull i
  let p : R (pointed T) →+ K0 T := P.comp (evaluation ℂ (pointed T).point).ker.subtype
  obtain ⟨U,w,ht,_⟩ := representation.{u}
  let W := U.inc 0 w
  have inj : Function.Injective p := by
    intro z y e
    obtain ⟨b,hb⟩ := repBased ht W hx z
    obtain ⟨c,hc⟩ := repBased ht W hx y
    obtain ⟨H⟩ := ((classification ht (X := T)).2.2.1 _ _ _ _
      (natural i P hP hb) (natural i P hP hc)).mp e
    obtain ⟨L,hl,hp⟩ := plusPath (Y := dest W)
      ⟨fun t => ULift.up (H t),continuous_uliftUp.comp H.continuous⟩
    apply (repEq ht hx hb hc).mpr
    refine Cofiber.rel L ?_ ?_ hp
    · rintro (x|⟨⟩)
      · exact (hl 0 x).trans (congrArg ULift.up (H.apply_zero x))
      exact (hp 0).trans b.point_eq.symm
    · rintro (x|⟨⟩)
      · exact (hl 1 x).trans (congrArg ULift.up (H.apply_one x))
      exact (hp 1).trans c.point_eq.symm
  have sur : Function.Surjective p := by
    intro z
    obtain ⟨f,hf⟩ := exists_rep U z
    let b : BasedMap (pointed T) (dest W) :=
      extend ⟨fun x => ULift.up (f x),continuous_uliftUp.comp f.continuous⟩
    obtain ⟨y,hy⟩ := basedRep ht hx b
    exact ⟨y,((classification ht (X := T)).2.2.1 _ _ _ _ (natural i P hP hy) hf).mpr (.refl _)⟩
  exact ⟨AddEquiv.ofBijective p ⟨inj,sur⟩,P,hP,fun _ => rfl⟩

theorem sequence : sequenceType.{u} := by
  intro T _ _ _ _ S h
  let D := S.carrier
  let i := incl D
  let j := extend (collapse D h)
  let : CompactSpace D := isCompact_iff_compactSpace.mp h.isCompact
  have ha := plusGood D
  have hx := plusGood T
  have hb := pairGood S h
  obtain ⟨q,r,eq,cyl,eqr,erq⟩ := compareCone S h
  obtain ⟨e₁,e₂,e₃⟩ := transfer i q r eqr erq
  rw [eq] at e₁ e₂
  refine ⟨q,r,Cofiber.boundary i,eq,cyl,Cofiber.hom eqr,⟨fun _ => rfl,fun _ _ => rfl⟩,
    fun n => ⟨allK ha hx hb e₁ n,allK hx hb (susGood ha) e₂ n,
      allK hb (susGood ha) (susGood hx) e₃ n⟩,?_⟩
  obtain ⟨e,he⟩ := plusIso T
  obtain ⟨a,ea⟩ := plusIso D
  obtain ⟨p,hp⟩ := induced ha hx i
  obtain ⟨v,hv⟩ := induced hx hb j
  let := ha.compact
  let := ha.sep
  let := hx.compact
  let := hx.sep
  let := hb.compact
  let := hb.sep
  obtain ⟨P,hP,_⟩ := BundleGroup.pull (RelativeKSpec.inc D)
  obtain ⟨V,hV,_⟩ := BundleGroup.pull (collapse D h)
  refine ⟨e,a,p,v,P,V,he,ea,hp,hv,hP,hV,?_⟩
  obtain ⟨E,hE,re⟩ := he
  obtain ⟨L,hL,rl⟩ := ea
  obtain ⟨M,hM,rm⟩ := hp
  obtain ⟨N,hN,rn⟩ := hv
  let t : C(T,pointed T) := ⟨Sum.inl,continuous_inl⟩
  let d : C(D,pointed D) := ⟨Sum.inl,continuous_inl⟩
  constructor
  · have c : L.comp M = P.comp E := (BundleGroup.pull (i.hom.comp d)).unique
      (BundleGroup.composition d i.hom L M hL hM)
      (BundleGroup.composition (RelativeKSpec.inc D) t P E hP hE)
    intro z
    rw [rl,rm,re]
    exact DFunLike.congr_fun c z.val
  · have c : E.comp N = V := (BundleGroup.pull (collapse D h)).unique
      (BundleGroup.composition t j.hom E N hE hN) hV
    intro z
    rw [re,rn]
    exact DFunLike.congr_fun c z.val

theorem relativeGluing : relativeType.{u} := ⟨sequence,Gluing.gluing⟩


/-- The hypotheses used for the quotient follow from the finite CW pair alone. -/
theorem finitePair {Z : Type u} [TopologicalSpace Z] [CWStructure Z]
    [Finite (Σ n, Cell Z n)] (D : Subcomplex Z) :
    CompactSpace Z ∧ IsClosed D.carrier := by
  refine ⟨⟨?_⟩,P202.Topology.subcomplexClosed D⟩
  have eq : (Set.univ : Set Z) = ⋃ c : Σ n, Cell Z n, closedCell Z c.1 c.2 := by
    apply Set.Subset.antisymm _ (Set.subset_univ _)
    intro z hz
    rw [← CWStructure.cover (X := Z)] at hz
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hz
    obtain ⟨c,x,rfl⟩ := Set.mem_iUnion.mp hn
    exact Set.mem_iUnion.mpr ⟨⟨n,c⟩,interiorInclusion n x,rfl⟩
  rw [eq]
  apply isCompact_iUnion
  intro c
  exact isCompact_range (characteristic Z c.1 c.2).continuous

/-- Overlap of successive exact fragments uses a unique additive map. -/
theorem inducedUnique (ha : Good A) (hx : Good X) {f : BasedMap A X}
    {p q : R X →+ R A} (hp : Induced f p) (hq : Induced f q) : p = q := by
  let := ha.compact
  let := ha.sep
  let := hx.compact
  let := hx.sep
  obtain ⟨P,hP,ep⟩ := hp
  obtain ⟨Q,hQ,eq⟩ := hq
  have e : P = Q := (BundleGroup.pull f.hom).unique hP hQ
  exact AddMonoidHom.ext fun z => Subtype.ext ((ep z).trans
    ((DFunLike.congr_fun e z.val).trans (eq z).symm))
end IndexGeometry.TOP05.RelativeSequence
