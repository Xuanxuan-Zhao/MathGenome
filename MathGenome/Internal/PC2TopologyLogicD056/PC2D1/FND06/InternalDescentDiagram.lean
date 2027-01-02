import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalDescentDiagram
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Hulls
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalCuts
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.DescentCutLegal
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.DescentEdgeTruth

import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.DescentCutLegal
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.DescentEdgeTruth
open JointFoundations.FND02 JointFoundations.FND02.Core Core.Truth Core.Omega Codes
universe u
namespace PC2D1.FND06.InternalDescentDiagram
open InternalIteration InternalCuts
variable {M : Type u} [Nonempty M] {E : M → M → Prop} {o : M}
  {I : Machine E o} {p : Programs}

theorem embeddingInstances (Z : modelsZF E) (ho : leastInductive E o)
    (Lw : I.Laws) (R : I.represents p) (A B f : M) (h : Embedding E I A B f) :
    Instances E A B f := by
  obtain ⟨_,a,b,U,V,ha,hb,ga,gb,agree⟩ := h
  intro n φ s t maps
  obtain ⟨x,hx,vx⟩ := (finiteSat E Z o ho I p Lw R A a ha.1 n φ s).1
  obtain ⟨y,hy,vy,hxy⟩ := agree x hx
  have hc : I.accepts false I.ops.zero (I.ops.num (code (tree Fin.val φ))) :=
    (Lw.accept_num false 0 _).mpr ((treeAgreement.2.2 _ _ _).mpr
      ⟨_,rfl,formulaAgreement.1 Fin.val φ⟩)
  have ctx : Context I p := ⟨Z,ho,Lw,R⟩
  have ea := standardSat E Z o ho I p Lw R A a ha.1 (fun x y => E x.val y.val)
    (fun x y => (ha.2 _ _).trans (by simp only [x.property,y.property,true_and]))
    φ Fin.val s x hx vx
  have eb := standardSat E Z o ho I p Lw R B b hb.1 (fun x y => E x.val y.val)
    (fun x y => (hb.2 _ _).trans (by simp only [x.property,y.property,true_and]))
    φ Fin.val t y hy (fun i => vy _ _ _ (vx i) (maps i))
  rw [trueSpec ctx ha.1 ga] at ea
  rw [trueSpec ctx hb.1 gb] at eb
  exact ea.symm.trans ((hxy _ hc).trans eb)


theorem membershipCode (C : Context I p) {v : M} (hv : ¬ voidSet E v) :
    ∃ e, Membership E v e := by
  obtain ⟨e,h,he,_⟩ := setSatGuard E C.H o C.ho I p C.Lw C.R v hv
  refine ⟨e,h,fun x y => ⟨?_,fun ⟨hx,hy,t⟩ => (he x y hx hy).mpr t⟩⟩
  intro g
  obtain ⟨z,hz,hxy⟩ := g
  obtain ⟨a,ha,b,hb,hab⟩ := h.2.1 z hz
  obtain ⟨rfl,rfl⟩ := (pairEquality E C.H _ _ _ _ _ _ hxy hab).mp rfl
  exact ⟨ha,hb,(he _ _ ha hb).mp ⟨z,hz,hxy⟩⟩

theorem hullInstances (C : Context I p) {v e H : M} (me : Membership E v e)
    (h : Hull.Elementary I p H v e) :
    ∀ n (φ : TupleForm n) (s : Fin n → {x // E x H}) (t : Fin n → {x // E x v}),
      (∀ i, (s i).val = (t i).val) →
      (Core.truth (fun x y => E x.val y.val) φ s ↔ Core.truth (fun x y => E x.val y.val) φ t) := by
  obtain ⟨a,sub,ag,_⟩ := h
  intro n φ s t same
  obtain ⟨x,hx,vx⟩ := (finiteSat E C.H o C.ho I p C.Lw C.R H a sub.1 n φ s).1
  have hy : finiteSeq E v o x := ⟨hx.1,fun i y g => sub.2.2.1 y (hx.2 i y g)⟩
  have hc : I.accepts false I.ops.zero (I.ops.num (code (tree Fin.val φ))) :=
    (C.Lw.accept_num false 0 _).mpr ((treeAgreement.2.2 _ _ _).mpr
      ⟨_,rfl,formulaAgreement.1 Fin.val φ⟩)
  have edge (i j : {x // E x v}) : graphValue E e i.val j.val ↔ E i.val j.val :=
    (me.2 _ _).trans (by simp only [i.property,j.property,true_and])
  have ea := standardSat E C.H o C.ho I p C.Lw C.R H a sub.1 (fun x y => E x.val y.val)
    (fun i j => ((sub.2.2.2 _ i.property).2 _ j.property).trans
      (edge ⟨_,sub.2.2.1 _ i.property⟩ ⟨_,sub.2.2.1 _ j.property⟩)) φ Fin.val s x hx vx
  have eb := standardSat E C.H o C.ho I p C.Lw C.R v e me.1 (fun x y => E x.val y.val)
    edge φ Fin.val t x hy (fun i => by rw [← same]; exact vx i)
  exact ea.symm.trans (((finiteAgreement C sub).mpr ag _ hc x hx).trans eb)

theorem hullExtensional (C : Context I p) {v e H a : M} (tv : Core.transSet E v)
    (me : Membership E v e) (h : Hull.Elementary I p H v e) (ma : Membership E H a) :
    Core.Collapse.extensional (fun x => E x H) (graphValue E a) := by
  intro x hx y hy same
  have inc := h.choose_spec.1.2.2.1
  let : Nonempty {x // E x H} := ⟨⟨x,hx⟩⟩
  let : Nonempty {x // E x v} := ⟨⟨x,inc x hx⟩⟩
  let φ : TupleForm 2 := Core.univ ((Core.mem none (some 0)).iff (Core.mem none (some 1)))
  have transfer := hullInstances C me h 2 φ ![⟨x,hx⟩,⟨y,hy⟩]
    ![⟨x,inc x hx⟩,⟨y,inc y hy⟩] (by intro i; fin_cases i <;> rfl)
  change Core.satisfies _ _ _ ↔ Core.satisfies _ _ _ at transfer
  simp only [φ,sat_all,sat_iff,memClause,Option.elim] at transfer
  have ht : ∀ z : {z // E z H}, E z.val x ↔ E z.val y := by
    intro z
    simpa only [ma.2,z.property,hx,hy,true_and] using same z.val z.property
  have hv : ∀ z : {z // E z v}, E z.val x ↔ E z.val y := transfer.mp ht
  apply (extensionalitySemantics E).mp (C.H _ (by simp [Core.ZF])) x y
  exact fun z => ⟨fun g => (hv ⟨z,tv _ (inc _ hx) z g⟩).mp g,
    fun g => (hv ⟨z,tv _ (inc _ hy) z g⟩).mpr g⟩

theorem countableCollapse (Z : SetTheory.models E Core.ZFC) (C : Context I p)
    {v d : M} (tv : Core.transSet E v) (nv : ¬ voidSet E v) (dv : incl E d v)
    (small : injectsInto E d o) :
    ∃ e H a T q, Membership E v e ∧ incl E d H ∧ Hull.Elementary I p H v e ∧
      injectsInto E H o ∧ Membership E H a ∧ Core.Collapse.setIso E H a T q ∧
      Core.Collapse.equation E (fun x => E x H) (graphValue E a) (graphValue E q) := by
  obtain ⟨e,me⟩ := membershipCode C nv
  obtain ⟨H,dh,el,sz,_⟩ := Hulls.internalHull E Z o C.ho I p C.Lw C.R v e me.1 d dv
  obtain ⟨a,ma⟩ := membershipCode C el.choose_spec.1.1.1
  have wf : Core.Recursion.minimalProperty E H a := by
    intro b _ ne
    obtain ⟨x,hx,minimal⟩ := (foundationSemantics E).mp (C.H _ (by simp [Core.ZF])) b ne
    exact ⟨x,hx,fun y hy g => minimal y ((ma.2 _ _).mp g).2.2 hy⟩
  obtain ⟨T,q,iso,eqn,_⟩ := Mostowski.sets E C.H H a wf (hullExtensional C tv me el ma)
  exact ⟨e,H,a,T,q,me,dh,el,sz small,ma,iso,eqn⟩


theorem fixesOmega (Z : modelsZF E) (ho : leastInductive E o) {H a T q : M}
    (oh : E o H) (inc : setIncl E o H) (ma : Membership E H a)
    (iso : Core.Collapse.setIso E H a T q)
    (eqn : Core.Collapse.equation E (fun x => E x H) (graphValue E a) (graphValue E q)) :
    graphValue E q o o ∧ ∀ i, E i o → graphValue E q i i := by
  have step (x) (hx : E x H) (sub : setIncl E x H)
      (ih : ∀ y, E y x → graphValue E q y y) : graphValue E q x x := by
    obtain ⟨b,hb,_⟩ := iso.1.1.2 _ hx
    have e : b = x := by
      apply (extensionalitySemantics E).mp (Z _ (by simp [Core.ZF]))
      intro y
      rw [eqn x b hb y]
      constructor
      · rintro ⟨z,hz,g,v⟩
        have zx := ((ma.2 _ _).mp g).2.2
        exact (iso.1.1.2 _ hz).unique (ih z zx) v ▸ zx
      · exact fun t => ⟨y,sub y t,(ma.2 _ _).mpr ⟨sub y t,hx,t⟩,ih y t⟩
    exact e ▸ hb
  have tr := (omegaOrder E Z o ho).1
  have fixed : ∀ i, E i o → graphValue E q i i := by
    let φ : Form (Option (Fin 1)) := (Core.eval (some 0) none none).not
    obtain ⟨b,hb,_⟩ := exactSubset E Z φ ![q] o
    have test (x) : E x b ↔ E x o ∧ ¬ graphValue E q x x :=
      (hb x).trans (and_congr Iff.rfl ((sat_not ..).trans (not_congr (Grid.sat_eval ..))))
    intro i hi
    by_contra bad
    obtain ⟨x,hx,min⟩ := (foundationSemantics E).mp (Z _ (by simp [Core.ZF])) b
      ⟨i,(test i).mpr ⟨hi,bad⟩⟩
    obtain ⟨xo,fail⟩ := (test x).mp hx
    apply fail
    apply step x (inc x xo) (fun y hy => inc y (tr x xo y hy))
    intro y hy
    by_contra n
    exact min y hy ((test y).mpr ⟨tr x xo y hy,n⟩)
  exact ⟨step o oh inc fixed,fixed⟩

open Core.ClassRec
theorem largeLimit (Z : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    (ho : leastInductive E o) {a : M} (oa : isOrdSet E a) :
    ∃ b, isOrdSet E b ∧ E a b ∧ Core.OrdinalRec.limitAt E b := by
  have oo := (omegaInitial Z ac ho).1
  obtain ⟨d,da,do'⟩ : ∃ d, setIncl E a d ∧ setIncl E o d := by
    rcases (ordinalComparison E Z a o oa oo).1 with h|h|h
    · exact ⟨o,oo.1 _ h,fun _ => id⟩
    · subst a; exact ⟨o,fun _ => id,fun _ => id⟩
    · exact ⟨a,fun _ => id,oa.1 _ h⟩
  obtain ⟨b,ob,notInj,_,test,_⟩ := hartogs E Z d
  have init : isInitial E b := ⟨ob,fun x hx eq =>
    notInj (injectionTrans Z (sizeInjections Z eq).1 ((test x).mp hx).2)⟩
  exact ⟨b,ob,(test a).mpr ⟨oa,inclusionInjection Z da⟩,
    infiniteInitialLimit E Z b o init ho (ob.1 _ ((test o).mpr ⟨oo,inclusionInjection Z do'⟩))⟩

open private successorOrd from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
open FirstOrder FirstOrder.Language
open private limSpec from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Hierarchy

/-- Reflect a finite list of sentences into a limit rank above the supplied set. -/
theorem reflectingHeight (Z : modelsZF E) {q : BinaryForm (Fin 0)} {R : M → M → Prop}
    (hh : hierarchy E R (instanceRel E q Fin.elim0)) {a : M} (oa : isOrdSet E a)
    (F : Finset L.Sentence) (ok : ∀ σ ∈ F, Core.truth E σ default) :
    ∃ b, isOrdSet E b ∧ E a b ∧ Core.OrdinalRec.limitAt E b ∧
      ∃ v, instanceRel E q Fin.elim0 b v ∧
        ∀ σ ∈ F, Core.truth (fun x y : {z // E z v} => E x.val y.val) σ default := by
  classical
  let c : ClassCode M := ⟨0,Core.eq none none,Fin.elim0⟩
  have all (x : M) : x ∈ Core.classSet E c := by
    change Core.satisfies E (Core.eq none none) (fun i => i.elim x Fin.elim0)
    exact (sat_eq ..).mpr rfl
  let swap : Option (Option (Fin 0)) → Option (Option (Fin 0)) :=
    fun i => i.elim (some none) (fun j => j.elim none (fun k => some (some k)))
  let g := Formula.relabel swap q
  have sp (b v : M) : Core.stageAt E g Fin.elim0 b v ↔ instanceRel E q Fin.elim0 b v := by
    let _ := Core.interpret E
    unfold Core.stageAt g instanceRel Core.satisfies
    rw [Formula.realize_relabel]
    apply iff_of_eq
    congr 1
    funext i
    rcases i with _|(_|_) <;> rfl
  have tower : Core.continuousExhaustion E (Core.classSet E c) g Fin.elim0 := by
    unfold Core.continuousExhaustion
    simp only [sp,Reflection.ordIff]
    refine ⟨hh.2.2.1,fun b v _ hv => (hh.2.2.2.1 b v hv).1,
      fun b d v w _ _ bd hv hw => (hh.2.2.2.1 b v hv).2.2.2.2.1 d w hw bd,?_,?_⟩
    · intro b v lim hv x
      rw [(hh.2.2.2.1 b v hv).2.2.2.1 ((limSpec (E := E) (fun _ => b) ()).mp lim).2 x]
      exact exists_congr fun i => ⟨fun ⟨ib,W,hW,hx⟩ => ⟨W,ib,hW,hx⟩,
        fun ⟨W,ib,hW,hx⟩ => ⟨ib,W,hW,hx⟩⟩
    · intro x
      obtain ⟨i,U,hU,hx⟩ := hh.2.2.2.2 x
      exact iff_of_true (all x) ⟨i,U,hh.2.1 _ _ hU,hU,hx⟩
  let lift : L.Sentence → Σ n, TupleForm n := fun σ => ⟨0,Formula.relabel Empty.elim σ⟩
  obtain ⟨v,hv,_⟩ := hh.2.2.1 a oa
  have ord := (Reflection.ordIff E a).mpr oa
  obtain ⟨b,w,lim,ab,hw,_,_,inc,ag,_⟩ :=
    classReflection E Z c ⟨a,all a⟩ (fun x _ _ _ => all x) g Fin.elim0 tower
      (F.toList.map lift) a ord v ⟨a,v,ord,(sp _ _).mpr hv,fun _ => id⟩
  obtain ⟨ob,l⟩ := (limSpec (E := E) (fun _ => b) ()).mp lim
  refine ⟨b,ob,ab,l,w,(sp _ _).mp hw,?_⟩
  intro σ hσ
  have insideC : Core.inside E (Core.classSet E c) σ default := by
    let _ := Core.interpret E
    let _ := Core.interpret (Core.Absolute.sub E (Core.classSet E c))
    let j : M ≃[L] (Core.classSet E c) :=
      { toFun := fun x => ⟨x,all x⟩
        invFun := Subtype.val
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_fun' := fun f => nomatch f
        map_rel' := fun _ _ => Iff.rfl }
    have e := StrongHomClass.realize_formula j σ (v := default)
    rw [show j ∘ (default : Empty → M) = default from Subsingleton.elim _ _] at e
    exact e.mpr (ok σ hσ)
  have mem : lift σ ∈ F.toList.map lift :=
    List.mem_map.mpr ⟨σ,Finset.mem_toList.mpr hσ,rfl⟩
  exact (Condense.sentRel _ σ default).mp
    ((ag 0 _ mem default).mp ((Condense.sentRel _ σ _).mpr insideC))

theorem reflectedRank (Z : modelsZF E) (x : M)
    (S : Finset L.Sentence) (ok : ∀ σ ∈ S, Core.truth E σ default) :
    ∃ v, Bound E v ∧ Core.transSet E v ∧ E x v ∧
      ∀ σ ∈ S, Core.truth (fun x y : {z // E z v} => E x.val y.val) σ default := by
  obtain ⟨r,q,h⟩ := cumulativeHierarchy.{u}
  have hh := h E Z Fin.elim0
  obtain ⟨a,A,ha,hx⟩ := hh.2.2.2.2 x
  obtain ⟨b,ob,ab,lim,v,hv,model⟩ := reflectingHeight Z hh (hh.2.1 a A ha) S ok
  obtain ⟨d,od,hd⟩ := successorOrd Z ob
  obtain ⟨F,⟨gf,values⟩,_⟩ := exactGraph E Z q Fin.elim0 d
    (fun i hi => hh.2.2.1 i (ordMember od hi))
  refine ⟨v,?_,(hh.2.2.2.1 b v hv).1,(hh.2.2.2.1 a A ha).2.2.2.2.1 b v hv ab x hx,model⟩
  have verifyLimit (i) (hi : E i b) : ∃ j, E j b ∧ E i j := by
    obtain ⟨j,oj,s⟩ := successorOrd Z (ordMember ob hi)
    refine ⟨j, (ordinalComparison E Z j b oj ob).2.2.2.2.mpr ⟨?_,fun e => lim.2 ⟨i,e ▸ s⟩⟩,
      (s i).mpr (.inr rfl)⟩
    intro t ht
    exact ((s t).mp ht).elim (ob.1 i hi t) (fun e => e.symm ▸ hi)
  refine ⟨b,d,F,ob,lim.1,verifyLimit,
    hd,gf,(values _ _).mpr ⟨(hd b).mpr (.inr rfl),hv⟩,?_⟩
  intro i U g y
  obtain ⟨id',ui⟩ := (values _ _).mp g
  obtain ⟨z,hz,_⟩ := hh.1.1 y
  rw [(hh.2.2.2.1 i U ui).2.2.2.2.2 y z hz]
  have rank := hh.1.2 y z hz
  constructor
  · intro zi
    obtain ⟨W,hw,_⟩ := hh.2.2.1 z rank.1
    refine ⟨z,W,zi,(values _ _).mpr ⟨od.1 _ id' _ zi,hw⟩,?_⟩
    intro t ht
    obtain ⟨s,hs,_⟩ := hh.1.1 t
    exact ((hh.2.2.2.1 z W hw).2.2.2.2.2 t s hs).mpr
      ((rank.2.1 s).mpr ⟨t,ht,s,hs,.inr rfl⟩)
  · rintro ⟨j,W,ji,w,sub⟩
    have hw := ((values _ _).mp w).2
    have oj := hh.2.1 _ _ hw
    have zj := (rank.2.2.2 j oj).mpr fun t ht s hs =>
      ((hh.2.2.2.1 j W hw).2.2.2.2.2 t s hs).mp (sub t ht)
    rcases (ordinalComparison E Z z j rank.1 oj).2.2.2.1.mp zj with l|l
    · exact (ordMember od id').1 _ ji _ l
    · exact l.symm ▸ ji


theorem rankBound (Z : modelsZF E) (_ac : Core.satisfies E Core.choiceAx default)
    (_ho : leastInductive E o) (x : M) : ∃ v, Bound E v ∧ Core.transSet E v ∧ E x v := by
  obtain ⟨v,h,t,e,_⟩ := reflectedRank Z x ∅ (by simp)
  exact ⟨v,h,t,e⟩

structure HullPart (E : M → M → Prop) {o : M} (I : Machine E o) (p : Programs)
    (t D v H T q u G : M) : Prop where
  rank : Bound E v ∧ Core.transSet E v
  hull : ∃ e, Membership E v e ∧ Hull.Elementary I p H v e
  size : injectsInto E H o
  contains : E t H ∧ E D H ∧ E o H ∧ setIncl E o H
  collapse : ∃ a, Membership E H a ∧ Core.Collapse.setIso E H a T q ∧
    Core.Collapse.equation E (fun x => E x H) (graphValue E a) (graphValue E q)
  fixed : graphValue E q o o ∧ ∀ i, E i o → graphValue E q i i
  images : graphValue E q t u ∧ graphValue E q D G

open private two from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

theorem reflectedHull (Z : SetTheory.models E Core.ZFC) (C : Context I p) (t D : M) :
    ∀ S : Finset L.Sentence, (∀ σ ∈ S, Core.truth E σ default) →
    ∃ v H T q u G, HullPart E I p t D v H T q u G ∧
      ∀ σ ∈ S, Core.truth (fun x y : {z // E z v} => E x.val y.val) σ default := by
  intro S ok
  have ac := Z _ (Set.mem_insert Core.choiceAx Core.ZF)
  obtain ⟨x,hx⟩ := two C.H t D
  obtain ⟨y,hy⟩ := two C.H x o
  obtain ⟨v,bd,tv,yv,model⟩ := reflectedRank C.H y S ok
  have xv := tv _ yv x ((hy x).mpr (.inl rfl))
  have ov := tv _ yv o ((hy o).mpr (.inr rfl))
  have b : Hull.Bound E o o := ⟨C.H,C.ho,ac,omegaInitial C.H ac C.ho,fun _ => id⟩
  obtain ⟨d,vd,sd,od,do'⟩ := GCHProof.adjoin b (inclusionInjection C.H b.le) (tv _ ov) ov
  obtain ⟨l,vl,sl,dl,tl⟩ := GCHProof.adjoin b sd vd (tv _ xv t ((hx t).mpr (.inl rfl)))
  obtain ⟨m,vm,sm,lm,Dm⟩ := GCHProof.adjoin b sl vl (tv _ xv D ((hx D).mpr (.inr rfl)))
  obtain ⟨e,H,a,T,q,me,mh,el,sz,ma,iso,eqn⟩ :=
    countableCollapse Z C tv (fun empty => empty y yv) vm sm
  have oh := mh _ (lm _ (dl _ do'))
  have inc : setIncl E o H := fun i hi => mh i (lm i (dl i (od i hi)))
  have th := mh _ (lm _ tl)
  have Dh := mh _ Dm
  obtain ⟨u,tu,_⟩ := iso.1.1.2 _ th
  obtain ⟨G,DG,_⟩ := iso.1.1.2 _ Dh
  exact ⟨v,H,T,q,u,G,⟨⟨bd,tv⟩,⟨e,me,el⟩,sz,⟨th,Dh,oh,inc⟩,⟨a,ma,iso,eqn⟩,
    fixesOmega C.H C.ho oh inc ma iso eqn,tu,DG⟩,model⟩

theorem diagramHull (Z : SetTheory.models E Core.ZFC) (C : Context I p) (t D : M) :
    ∃ v H T q u G, HullPart E I p t D v H T q u G := by
  obtain ⟨v,H,T,q,u,G,h,_⟩ := reflectedHull Z C t D ∅ (by simp)
  exact ⟨v,H,T,q,u,G,h⟩

theorem inverseRestriction {t D v H T q u G : M} (Z : modelsZF E)
    (h : HullPart E I p t D v H T q u G) {A B : M} (ba : graphValue E q B A) :
    injectsInto E A o ∧ ∃ f, Into E f A B ∧
      (∀ x y, graphValue E f x y ↔ E x A ∧ graphValue E q y x) ∧
      ∀ x y, graphValue E f x y → E y H := by
  obtain ⟨a,ma,iso,eqn⟩ := h.collapse
  let φ : Form (Option (Option (Fin 1))) := Core.eval (some (some 0)) none (some none)
  have spec (x y : M) : instanceRel E φ ![q] x y ↔ graphValue E q y x :=
    Grid.sat_eval ..
  have fn (x) (hx : E x A) : ∃! y, instanceRel E φ ![q] x y := by
    obtain ⟨y,_,_,g⟩ := (eqn B A ba x).mp hx
    exact ⟨y,(spec _ _).mpr g,fun z hz => iso.2.2.2.2.2.1 _ _ _ ((spec _ _).mp hz) g⟩
  obtain ⟨f,⟨gf,r⟩,_⟩ := exactGraph E Z φ ![q] A fn
  have iff' (x y) : graphValue E f x y ↔ E x A ∧ graphValue E q y x :=
    (r _ _).trans (and_congr Iff.rfl (spec _ _))
  have into (x y) (g : graphValue E f x y) := iso.2.2.1 _ _ ((iff' x y).mp g).2
  have inj : injectsInto E A H := by
    refine ⟨f,gf,into,fun x y z hx hy => ?_⟩
    exact (iso.1.1.2 z (into _ _ hx)).unique ((iff' _ _).mp hx).2 ((iff' _ _).mp hy).2
  refine ⟨injectionTrans Z inj h.size,f,⟨gf,?_⟩,iff',into⟩
  intro x y g
  obtain ⟨hx,gy⟩ := (iff' _ _).mp g
  obtain ⟨z,_,hz,gz⟩ := (eqn B A ba x).mp hx
  have e := iso.2.2.2.2.2.1 _ _ _ gz gy
  exact e ▸ ((ma.2 _ _).mp hz).2.2

theorem initialHull_conditional (truncate : InternalCuts.Expected.truncate.{u}) :
    ∀ {V : Type u} [Nonempty V] (r : V → V → Prop), SetTheory.models r Core.ZFC →
    ∀ o, leastInductive r o → ∀ t, OmegaTree r o t →
    (∀ i, r i o → ∃ b k s g, Active r t i b k s g) →
    Descent r o t → ∃ D, Diagram r o t D ∧
      ∃ (I : Machine r o) (p : Programs), I.Laws ∧ I.represents p ∧
        (∀ A B f, Embedding r I A B f → Instances r A B f) ∧
        ∃ v H T q u G, HullPart r I p t D v H T q u G := by
  intro V _ r Z o ho t tree act desc
  obtain ⟨D,d⟩ := truncate r Z o ho t tree act desc
  have zf : modelsZF r := fun σ h => Z σ (Set.mem_insert_of_mem _ h)
  obtain ⟨p,m⟩ := internalCodes.{u}
  obtain ⟨I,laws,rep,_⟩ := m r zf o ho
  exact ⟨D,d,I,p,laws,rep,embeddingInstances zf ho laws rep,
    diagramHull Z (show Context I p from ⟨zf,ho,laws,rep⟩) t D⟩


open FirstOrder FirstOrder.Language
local notation "El" A:max => {x // E x A}
local notation "Rel" A:max => (fun x y : El A => E (Subtype.val x) (Subtype.val y))

variable {t D v H T q u G : M}

/-- Transfer from the transitive collapse to the chosen rank. -/
theorem HullPart.transfer (h : HullPart E I p t D v H T q u G) (C : Context I p)
    {α : Type} [Finite α] (φ : Form α) (s : α → El T) (w : α → El v)
    (maps : ∀ i, graphValue E q (w i).val (s i).val) :
    Core.truth (Rel T) φ s ↔ Core.truth (Rel v) φ w := by
  classical
  obtain ⟨a,ma,iso,_⟩ := h.collapse
  obtain ⟨e,me,el⟩ := h.hull
  let b : α → El H := fun i => ⟨(w i).val,iso.2.2.1 _ _ (maps i)⟩
  have hw : Core.truth (Rel H) φ b ↔ Core.truth (Rel v) φ w := by
    let := Fintype.ofFinite α
    let l := Fintype.equivFin α
    have ag := hullInstances C me el _ (Formula.relabel l φ) (b ∘ l.symm) (w ∘ l.symm)
      (fun _ => rfl)
    let _ := Core.interpret (Rel H)
    let _ := Core.interpret (Rel v)
    unfold Core.truth at ag ⊢
    rw [Formula.realize_relabel,Formula.realize_relabel] at ag
    simpa only [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] using ag
  choose g hg hu using fun x : El H =>
    show ∃ y, graphValue E q x.val y ∧ ∀ z, graphValue E q x.val z → z = y from
      iso.1.1.2 _ x.property
  let f : El H → El T := fun x => ⟨g x,(iso.2.2.2.2.1 _).mpr ⟨_,hg x⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · intro x y he
      have eq : g x = g y := congrArg Subtype.val he
      exact Subtype.ext (iso.2.2.2.2.2.1 _ _ _ (hg x) (eq.symm ▸ hg y))
    · intro y
      obtain ⟨x,hx⟩ := (iso.2.2.2.2.1 _).mp y.property
      exact ⟨⟨x,iso.2.2.1 _ _ hx⟩,Subtype.ext (hu _ _ hx).symm⟩
  have rel (x y : El H) : E (g x) (g y) ↔ E x.val y.val :=
    (iso.2.2.2.2.2.2 _ _ _ _ (hg x) (hg y)).symm.trans
      ((ma.2 _ _).trans (by simp only [x.property,y.property,true_and]))
  let _ := Core.interpret (Rel H)
  let _ := Core.interpret (Rel T)
  let j : (El H) ≃[L] (El T) :=
    { toEquiv := Equiv.ofBijective f bij
      map_fun' := fun f => nomatch f
      map_rel' := fun r z => rel (z (Fin.cast r.down.symm 0)) (z (Fin.cast r.down.symm 1)) }
  have eq : s = j ∘ b := funext fun i => Subtype.ext (hu (b i) _ (maps i))
  rw [eq]
  exact (StrongHomClass.realize_formula j φ (v := b)).trans hw

theorem HullPart.restrictInstances (h : HullPart E I p t D v H T q u G) (C : Context I p)
    {A B f : M} (ba : graphValue E q B A)
    (inv : ∀ x y, graphValue E f x y ↔ E x A ∧ graphValue E q y x) :
    Instances E A B f := by
  obtain ⟨a,_,iso,_⟩ := h.collapse
  obtain ⟨_,_,el⟩ := h.hull
  let X : El T := ⟨A,(iso.2.2.2.2.1 A).mpr ⟨_,ba⟩⟩
  let Y : El v := ⟨B,el.choose_spec.1.2.2.1 _ (iso.2.2.1 _ _ ba)⟩
  intro n φ s w m
  let S : Fin n → {x : El T // E x.val X.val} :=
    fun i => ⟨⟨(s i).val,iso.2.1 A X.property _ (s i).property⟩,(s i).property⟩
  let W : Fin n → {x : El v // E x.val Y.val} :=
    fun i => ⟨⟨(w i).val,h.rank.2 B Y.property _ (w i).property⟩,(w i).property⟩
  have tr := h.transfer C (Core.translate (Core.mem none (some none)) some φ)
    (fun i => i.elim X (Subtype.val ∘ S)) (fun i => i.elim Y (Subtype.val ∘ W))
    (by rintro (_|i); exact ba; exact ((inv _ _).mp (m i)).2)
  have lift {R : M} (U : El R) (down : Core.transSet E R) (z : Fin n → El U.val)
      (Z : Fin n → {x : El R // E x.val U.val}) (eq : ∀ i, (Z i).val.val = (z i).val) :
      Core.truth (Rel U.val) φ z ↔ Core.inside (Rel R) {x | E x.val U.val} φ Z := by
    let _ := Core.interpret (Rel U.val)
    let _ := Core.interpret (fun x y : {x : El R // E x.val U.val} => E x.val.val y.val.val)
    let j : (El U.val) ≃[L] {x : El R // E x.val U.val} :=
      { toFun := fun x => ⟨⟨x.val,down _ U.property _ x.property⟩,x.property⟩
        invFun := fun x => ⟨x.val.val,x.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_fun' := fun f => nomatch f
        map_rel' := fun _ _ => Iff.rfl }
    have eq' : Z = j ∘ z := funext fun i => Subtype.ext (Subtype.ext (eq i))
    rw [eq']
    exact (StrongHomClass.realize_formula j φ (v := z)).symm
  exact (lift X iso.2.1 s S (fun _ => rfl)).trans ((setInterpretation (Rel T) X φ S).trans
    (tr.trans ((setInterpretation (Rel v) Y φ W).symm.trans
      (lift Y h.rank.2 w W (fun _ => rfl)).symm)))


open Core.Absolute
namespace HullPart
variable (h : HullPart E I p t D v H T q u G) (C : Context I p)
include h

theorem bounds {x X : M} (g : graphValue E q X x) : E x T ∧ E X v := by
  obtain ⟨_,_,iso,_⟩ := h.collapse
  exact ⟨(iso.2.2.2.2.1 _).mpr ⟨_,g⟩,h.hull.choose_spec.2.choose_spec.1.2.2.1 _
    (iso.2.2.1 _ _ g)⟩

theorem down : Down E {x | E x T} := fun x y m hy => h.collapse.choose_spec.2.1.2.1 y hy x m
theorem rankDown : Down E {x | E x v} := fun x y m hy => h.rank.2 y hy x m

theorem liftMem {x : M} (hx : E x T) : ∃ X, graphValue E q X x :=
  (h.collapse.choose_spec.2.1.2.2.2.2.1 _).mp hx

include C
theorem graphAt {f F k K : M} (g : graphValue E q F f) (a : graphValue E q K k) :
    graphOn E f k ↔ graphOn E F K := by
  obtain ⟨hf,hF⟩ := h.bounds g
  obtain ⟨ho,hO⟩ := h.bounds a
  let : Nonempty (El v) := ⟨⟨F,hF⟩⟩
  let : Nonempty (El T) := ⟨⟨f,hf⟩⟩
  have w := h.transfer C (Core.functionGraph (0 : Fin 2) 1)
    ![⟨f,hf⟩,⟨k,ho⟩] ![⟨F,hF⟩,⟨K,hO⟩] (by intro i; fin_cases i; exact g; exact a)
  change Core.satisfies _ _ _ ↔ Core.satisfies _ _ _ at w
  exact (graphIff h.down ⟨f,hf⟩ ⟨k,ho⟩).symm.trans
    (((graphFormulas (Rel T) ![⟨f,hf⟩,⟨k,ho⟩] 0 1 0).2.2.1).symm.trans
      (w.trans (((graphFormulas (Rel v) ![⟨F,hF⟩,⟨K,hO⟩] 0 1 0).2.2.1).trans
        (graphIff h.rankDown ⟨F,hF⟩ ⟨K,hO⟩))))

theorem graph {f F : M} (g : graphValue E q F f) : graphOn E f o ↔ graphOn E F o :=
  h.graphAt C g h.fixed.1

theorem value {f F i j x X : M} (g : graphValue E q F f) (a : graphValue E q j i)
    (b : graphValue E q X x) : graphValue E f i x ↔ graphValue E F j X := by
  obtain ⟨hf,hF⟩ := h.bounds g
  obtain ⟨hi,hj⟩ := h.bounds a
  obtain ⟨hx,hX⟩ := h.bounds b
  let : Nonempty (El v) := ⟨⟨F,hF⟩⟩
  let : Nonempty (El T) := ⟨⟨f,hf⟩⟩
  have w := h.transfer C (Core.eval (0 : Fin 3) 1 2)
    ![⟨f,hf⟩,⟨i,hi⟩,⟨x,hx⟩] ![⟨F,hF⟩,⟨j,hj⟩,⟨X,hX⟩]
    (by intro l; fin_cases l; exact g; exact a; exact b)
  change Core.satisfies _ _ _ ↔ Core.satisfies _ _ _ at w
  simp only [Grid.sat_eval] at w
  exact (valueIff h.down ⟨f,hf⟩ ⟨i,hi⟩ ⟨x,hx⟩).symm.trans
    (w.trans (valueIff h.rankDown ⟨F,hF⟩ ⟨j,hj⟩ ⟨X,hX⟩))

theorem readValue {f F i x : M} (g : graphValue E q F f) (hi : E i o)
    (gf : graphOn E F o) (val : graphValue E F i x) :
    ∃ y, graphValue E f i y ∧ graphValue E q x y := by
  obtain ⟨y,hy,_⟩ := ((h.graph C g).mpr gf).1.2 i hi
  have yt := (valueMem h.down (f := ⟨f,(h.bounds g).1⟩) hy).2
  obtain ⟨X,hX⟩ := h.liftMem yt
  have eq := (gf.1.2 i hi).unique ((h.value C g (h.fixed.2 _ hi) hX).mp hy) val
  exact ⟨y,hy,eq ▸ hX⟩

theorem splitPair {z Z X Y : M} (g : graphValue E q Z z) (k : kuratowski E X Y Z) :
    ∃ x y, kuratowski E x y z ∧ graphValue E q X x ∧ graphValue E q Y y := by
  obtain ⟨hz,hZ⟩ := h.bounds g
  let : Nonempty (El v) := ⟨⟨Z,hZ⟩⟩
  let : Nonempty (El T) := ⟨⟨z,hz⟩⟩
  let φ : TupleForm 1 := Core.exist (Core.exist
    (Core.pair (some none) none (some (some 0))))
  have w := h.transfer C φ (fun _ => ⟨z,hz⟩) (fun _ => ⟨Z,hZ⟩) (fun _ => g)
  change Core.satisfies _ _ _ ↔ Core.satisfies _ _ _ at w
  simp only [φ,sat_ex,Grid.sat_pair,Option.elim] at w
  obtain ⟨hX,hY⟩ := components h.rankDown hZ k
  obtain ⟨x,y,hxy⟩ := w.mpr ⟨⟨X,hX⟩,⟨Y,hY⟩,pairDown h.rankDown k⟩
  obtain ⟨a,ha⟩ := h.liftMem x.property
  obtain ⟨b,hb⟩ := h.liftMem y.property
  have tr := h.transfer C (Core.pair (0 : Fin 3) 1 2)
    ![x,y,⟨z,hz⟩] ![⟨a,(h.bounds ha).2⟩,⟨b,(h.bounds hb).2⟩,⟨Z,hZ⟩]
    (by intro l; fin_cases l; exact ha; exact hb; exact g)
  change Core.satisfies _ _ _ ↔ Core.satisfies _ _ _ at tr
  simp only [Grid.sat_pair] at tr
  have ab : kuratowski E a b Z := pairUp h.rankDown (tr.mp hxy)
  obtain ⟨rfl,rfl⟩ := (pairEquality E C.H _ _ _ _ _ _ k ab).mp rfl
  exact ⟨x.val,y.val,pairUp h.down hxy,ha,hb⟩


theorem readRow {i β B F W K : M} (d : Diagram E o t D) (hi : E i o)
    (r : Row E D i β B F W K) :
    ∃ γ A L U J, Row E G i γ A L U J ∧ graphValue E q β γ ∧ graphValue E q B A ∧
      graphValue E q F L ∧ graphValue E q W U ∧ graphValue E q K J := by
  obtain ⟨x,y,z,w,g,a,b,c,e⟩ := r
  obtain ⟨x',g',gx⟩ := h.readValue C h.images.2 hi d.graph g
  obtain ⟨γ,y',a',gβ,gy⟩ := h.splitPair C gx a
  obtain ⟨A,z',b',gB,gz⟩ := h.splitPair C gy b
  obtain ⟨L,w',c',gF,gw⟩ := h.splitPair C gz c
  obtain ⟨U,J,e',gW,gK⟩ := h.splitPair C gw e
  exact ⟨γ,A,L,U,J,⟨x',y',z',w',g',a',b',c',e'⟩,gβ,gB,gF,gW,gK⟩

theorem readActive {i b k r g : M} (tree : OmegaTree E o t) (hi : E i o)
    (hb : E b o) (a : Active E t i b k r g) :
    ∃ l s f, Active E u i b l s f ∧ graphValue E q k l ∧ graphValue E q r s ∧
      graphValue E q g f := by
  obtain ⟨x,y,z,vx,a,b',c⟩ := a
  obtain ⟨x',gx,qx⟩ := h.readValue C h.images.1 hi tree.2.1 vx
  obtain ⟨m,y',a',qb,qy⟩ := h.splitPair C qx a
  obtain ⟨l,z',p',qk,qz⟩ := h.splitPair C qy b'
  obtain ⟨s,f,c',qr,qg⟩ := h.splitPair C qz c
  obtain rfl : m = b := (h.collapse.choose_spec.2.1.1.1.2 _ (h.contains.2.2.2 _ hb)).unique
    qb (h.fixed.2 _ hb)
  exact ⟨l,s,f,⟨x',y',z',gx,a',p',c'⟩,qk,qr,qg⟩

omit C in
theorem mem {x X y Y : M} (a : graphValue E q X x) (b : graphValue E q Y y) :
    E x y ↔ E X Y := by
  obtain ⟨_,ma,iso,_⟩ := h.collapse
  exact (iso.2.2.2.2.2.2 _ _ _ _ a b).symm.trans
    ((ma.2 _ _).trans (by simp only [iso.2.2.1 _ _ a,iso.2.2.1 _ _ b,true_and]))

omit C in
theorem transitiveImage {x X : M} (a : graphValue E q X x) (tr : Core.transSet E X) :
    Core.transSet E x := by
  intro y hy z hz
  have yt := h.down _ _ hy (h.bounds a).1
  obtain ⟨Y,b⟩ := h.liftMem yt
  obtain ⟨Z,c⟩ := h.liftMem (h.down _ _ hz yt)
  exact (h.mem c a).mpr (tr _ ((h.mem b a).mp hy) _ ((h.mem c b).mp hz))

end HullPart

omit [Nonempty M] in
theorem noPad {i b k r g : M} (graph : graphOn E t o) (hi : E i o)
    (a : Active E t i b k r g) : ¬ Pad E t i := by
  obtain ⟨x,y,z,hx,⟨s,_,w,_,hw⟩,_⟩ := a
  rintro ⟨l,hl,empty⟩
  obtain rfl := (graph.1.2 _ hi).unique hl hx
  exact empty s ((hw s).mpr (.inl rfl))

theorem activeUnique (Z : modelsZF E) {i b k r g b' k' r' g' : M}
    (graph : graphOn E t o) (hi : E i o)
    (a : Active E t i b k r g) (a' : Active E t i b' k' r' g') :
    b = b' ∧ k = k' ∧ r = r' ∧ g = g' := by
  obtain ⟨x,y,z,hx,p1,p2,p3⟩ := a
  obtain ⟨x',y',z',hx',p1',p2',p3'⟩ := a'
  obtain ⟨e1,ey⟩ := (pairEquality E Z _ _ _ _ _ _ p1 p1').mp ((graph.1.2 _ hi).unique hx hx')
  obtain ⟨e2,ez⟩ := (pairEquality E Z _ _ _ _ _ _ p2 p2').mp ey
  exact ⟨e1,e2,(pairEquality E Z _ _ _ _ _ _ p3 p3').mp ez⟩

variable (h : HullPart E I p t D v H T q u G) (C : Context I p)
  (tree : OmegaTree E o t) (act : ∀ i, E i o → ∃ b k r g, Active E t i b k r g)
include h C tree act

theorem HullPart.activeAt {i : M} (hi : E i o) :
    ∃ b k r g l s f, Le E b i ∧ Active E t i b k r g ∧ Mark E t i b k ∧
      Active E u i b l s f ∧ graphValue E q k l ∧ graphValue E q r s ∧ graphValue E q g f := by
  obtain ⟨_,_,_,_,ai⟩ := act _ hi
  obtain ⟨b,k,r,g,a,le,_,mark,_⟩ := (tree.2.2 _ hi).resolve_left (noPad tree.2.1 hi ai)
  have hb := le.elim ((omegaOrder E C.H o C.ho).1 i hi b) (fun e => e.symm ▸ hi)
  obtain ⟨l,s,f,w⟩ := h.readActive C tree hi hb a
  exact ⟨b,k,r,g,l,s,f,le,a,mark,w⟩

theorem HullPart.jump {i b k r g a l s f : M} (hi : E i o) (bi : E b i)
    (ai : Active E u i b k r g) (ab : Active E u b a l s f) : E k s := by
  have ug := (h.graph C h.images.1).mpr tree.2.1
  obtain ⟨b',K,R,F,k',r',g',_,_,mark,ai',qk,_⟩ := h.activeAt C tree act hi
  obtain ⟨rfl,rfl,_,_⟩ := activeUnique C.H ug hi ai' ai
  have bo := (omegaOrder E C.H o C.ho).1 i hi _ bi
  obtain ⟨j,c,m,S,L,le,_,aj,ks,pads⟩ := mark bi
  obtain rfl : j = b' := by
    rcases le with lt|eq
    · obtain ⟨_,_,_,_,w⟩ := act _ bo
      exact (noPad tree.2.1 bo w (pads _ (.inr rfl) lt)).elim
    · exact eq.symm
  have co : E c o := by
    obtain ⟨d,_,_,_,ad,di,_⟩ := (tree.2.2 _ bo).resolve_left (noPad tree.2.1 bo aj)
    obtain ⟨rfl,_⟩ := activeUnique C.H tree.2.1 bo ad aj
    exact di.elim ((omegaOrder E C.H o C.ho).1 _ bo _) (fun e => e.symm ▸ bo)
  obtain ⟨m',s',f',ab',_,qs,_⟩ := h.readActive C tree bo co aj
  obtain ⟨_,_,rfl,_⟩ := activeUnique C.H ug bo ab' ab
  exact (h.mem qk qs).mpr ks

theorem HullPart.rows (d : Diagram E o t D) (i : M) (hi : E i o) :
    ∃ b k r g β A L U J, Active E u i b k r g ∧ Le E b i ∧
      Row E G i β A L U J ∧ Core.transSet E A ∧ injectsInto E A o := by
  obtain ⟨b,K,R,F,k,r,g,le,ai,_,ai',_⟩ := h.activeAt C tree act hi
  obtain ⟨γ,B,C',W,N,row⟩ := d.rows i hi
  obtain ⟨β,A,L,U,J,row',_,ba,_⟩ := h.readRow C d hi row
  have bo := le.elim ((omegaOrder E C.H o C.ho).1 i hi b) (fun e => e.symm ▸ hi)
  obtain ⟨j,hj,nj⟩ := C.ho.1.2 i hi
  obtain ⟨_,_,_,_,_,rb⟩ := d.rows _ bo
  obtain ⟨_,_,_,_,_,rj⟩ := d.rows _ hj
  have step := d.steps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi nj ai row rb rj
  exact ⟨b,k,r,g,β,A,L,U,J,ai',le,row',h.transitiveImage ba step.supplier.1,
    (inverseRestriction C.H h ba).1⟩


omit h C tree act in
theorem nameTest (Z : modelsZF E) {P k r g L : M}
    (c : InternalIteration.Collapse E P k r g L) (f a : M) :
    Rep E P k r f a ↔ ∃! x, Name E L f a x := by
  obtain ⟨_,d,_,_,dom,graph,_⟩ := c
  constructor
  · intro rep
    obtain ⟨z,hz,uniq⟩ := pairExists E Z f a
    obtain ⟨x,hx,u⟩ := graph.1.2 z ((dom z).mpr ⟨f,a,rep,hz⟩)
    refine ⟨x,⟨z,hz,hx⟩,?_⟩
    rintro y ⟨w,hw,g⟩
    exact u y (uniq w hw ▸ g)
  · rintro ⟨x,⟨z,hz,v⟩,_⟩
    obtain ⟨l,b,rep,eq⟩ := (dom z).mp ((graph.1.1 z).mpr ⟨x,v⟩)
    obtain ⟨rfl,rfl⟩ := (pairEquality E Z _ _ _ _ _ _ hz eq).mp rfl
    exact rep

omit h C tree act in
theorem rootDomain (Z : SetTheory.models E Core.ZFC) (ho : leastInductive E o)
    {i : M} (hi : E i o) (zi : Zero E i) (t : M) : Domain E o t i = (fun _ => True) := by
  have zf : modelsZF E := fun σ w => Z σ (Set.mem_insert_of_mem _ w)
  funext x
  apply propext
  refine iff_true_intro ?_
  obtain ⟨V,hv,_,hx⟩ := rankBound zf (Z _ (Set.mem_insert Core.choiceAx Core.ZF)) ho x
  obtain ⟨j,_,nj⟩ := ho.1.2 i hi
  let φ : BinaryForm (Fin 1) := Core.eq none (some (some 0))
  have sp (a b) : instanceRel E φ ![V] a b ↔ b = V := by rfl
  obtain ⟨F,⟨gf,val⟩,_⟩ := exactGraph E zf φ ![V] j
    (fun a _ => ⟨V,(sp _ _).mpr rfl,fun b hb => (sp _ _).mp hb⟩)
  have fi := (val i V).mpr ⟨(nj i).mpr (.inr rfl),(sp _ _).mpr rfl⟩
  have empty : graphOn E i i := by
    refine ⟨⟨fun a => ⟨fun k => (zi a k).elim,?_⟩,fun a k => (zi a k).elim⟩,
      fun a k => (zi a k).elim⟩
    rintro ⟨b,z,hz,_⟩
    exact (zi z hz).elim
  refine ⟨⟨hi,.inl zi⟩,V,F,i,V,⟨hv,⟨j,nj,gf⟩,empty,?_,fun l k => (zi l k).elim⟩,fi,hx⟩
  intro a za
  have eq : i = a := (extensionalitySemantics E).mp (zf _ (by simp [Core.ZF])) i a
    (fun z => iff_of_false (zi z) (za z))
  exact eq ▸ fi

omit h C tree act in
theorem regularLimit (Z : modelsZF E) {β : M} (ho : leastInductive E o)
    (reg : Regular E (fun _ => True) o β) (a : M) (ha : E a β) :
    ∃ b, E b β ∧ E a b := by
  obtain ⟨z,hz,_⟩ := ho.1.1
  let φ : BinaryForm (Fin 1) := Core.eq none (some (some 0))
  have sp (x y) : instanceRel E φ ![a] x y ↔ y = a := by rfl
  obtain ⟨F,⟨gf,val⟩,_⟩ := exactGraph E Z φ ![a] o
    (fun x _ => ⟨a,(sp _ _).mpr rfl,fun y hy => (sp _ _).mp hy⟩)
  have into : Into E F o β := ⟨gf,fun x y g => ((sp x y).mp ((val _ _).mp g).2).symm ▸ ha⟩
  obtain ⟨b,hb,small⟩ := reg.2.2.2.2 o F reg.2.2.1 trivial into
  exact ⟨b,hb,small.2 z a ((val z a).mpr ⟨hz,(sp _ _).mpr rfl⟩)⟩


section Closure
omit h C tree act
local notation "up2" x:max => some (some x)
local notation "up3" x:max => some (some (some x))
local notation "up4" x:max => some (some (some (some x)))

private def coversValue {α : Type} (F L i j : α) : Form α :=
  Core.exist (Core.exist (Core.eval (up2 F) (up2 i) (some none) ⊓
    (Core.eval (up2 L) (up2 j) none ⊓ Core.subset (some none) none)))

private def CoversValue (E : M → M → Prop) (F L i j : M) :=
  ∃ x U, graphValue E F i x ∧ graphValue E L j U ∧ setIncl E x U

private theorem coversValue_iff {α : Type} (F L i j : α) (s : α → M) :
    Core.satisfies E (coversValue F L i j) s ↔ CoversValue E (s F) (s L) (s i) (s j) := by
  simp only [coversValue,CoversValue,Core.subset,Core.ball,sat_ex,sat_inf,Grid.sat_eval,
    sat_all,sat_imp,memClause,Option.elim,setIncl]

private theorem boundValues (Z : modelsZF E) {β F L : M}
    (reg : Regular E (fun _ => True) o β)
    (total : ∀ i, E i o → ∃ j, E j β ∧ CoversValue E F L i j) :
    ∃ b, E b β ∧ ∀ i, E i o → ∃ j, E j b ∧ CoversValue E F L i j := by
  let φ : BinaryForm (Fin 3) :=
    Core.mem none (up2 2) ⊓ (coversValue (up2 0) (up2 1) (some none) none ⊓
      Core.ball none (coversValue (up3 0) (up3 1) (up2 none) none).not)
  have sp (i j) : instanceRel E φ ![F,L,β] i j ↔ E j β ∧ CoversValue E F L i j ∧
      ∀ l, E l j → ¬ CoversValue E F L i l := by
    simp only [instanceRel,φ,Core.ball,sat_inf,memClause,coversValue_iff,sat_all,
      sat_imp,sat_not,Option.elim]
    rfl
  have ord := reg.2.1
  have fn (i) (hi : E i o) : ∃! j, instanceRel E φ ![F,L,β] i j := by
    obtain ⟨a,ha,ca⟩ := total _ hi
    obtain ⟨d,hd,_⟩ := exactSubset E Z (coversValue (some 0) (some 1) (some 2) none)
      ![F,L,i] β
    have test (j) : E j d ↔ E j β ∧ CoversValue E F L i j :=
      (hd _).trans (and_congr Iff.rfl (coversValue_iff ..))
    obtain ⟨j,hj,m⟩ := ord.2.1 d (fun l hl => ((test l).mp hl).1)
      ⟨a,(test a).mpr ⟨ha,ca⟩⟩
    obtain ⟨jb,cj⟩ := (test j).mp hj
    refine ⟨j,(sp i j).mpr ⟨jb,cj,fun l lj cl => m l ((test l).mpr
      ⟨ord.1 j jb l lj,cl⟩) lj⟩,?_⟩
    intro k hk
    obtain ⟨kb,ck,n⟩ := (sp _ _).mp hk
    rcases ord.2.2.2.1 k kb j jb with eq|kj|jk
    · exact eq
    · exact (m k ((test k).mpr ⟨kb,ck⟩) kj).elim
    · exact (n _ jk cj).elim
  obtain ⟨f,⟨gf,val⟩,_⟩ := exactGraph E Z φ ![F,L,β] o fn
  obtain ⟨b,hb,small⟩ := reg.2.2.2.2 o f reg.2.2.1 trivial
    ⟨gf,fun i j g => ((sp _ _).mp ((val i j).mp g).2).1⟩
  refine ⟨b,hb,?_⟩
  intro i hi
  obtain ⟨j,g,_⟩ := gf.1.2 _ hi
  exact ⟨j,small.2 _ _ g,((sp _ _).mp ((val i j).mp g).2).2.1⟩

open private indBy from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
theorem rootClosed (Z : modelsZF E) (ho : leastInductive E o) {β B : M}
    (reg : Regular E (fun _ => True) o β) (level : Level E (fun _ => True) β B) :
    Closed E o B := by
  obtain ⟨_,_,ord,d,L,_,_,nd,gL,vB,levels⟩ := level
  have ob := reg.2.2.1
  have tr := (omegaOrder E Z o ho).1
  have get (i) (hi : E i β) := gL.1.2 _ ((nd i).mpr (.inl hi))
  have mono {i j U W} (gi : graphValue E L i U) (gj : graphValue E L j W)
      (jb : E j β) (ij : E i j) : setIncl E U W := by
    intro x hx
    obtain ⟨_,a,A,ai,v,sub⟩ := (levels i U gi x).mp hx
    exact (levels j W gj x).mpr ⟨trivial,a,A,(ordMember ord jb).1 _ ij _ ai,v,sub⟩
  have nat (i) (hi : E i o) : ∃ U, graphValue E L i U ∧ setIncl E i U := by
    apply indBy Z ho (fun i => ∃ U, graphValue E L i U ∧ setIncl E i U)
      (Core.exist (Core.eval (up2 0) (some none) none ⊓ Core.subset (some none) none))
      ![L] _ _ _ i hi
    · intro x
      simp only [sat_ex,sat_inf,Grid.sat_eval,Core.subset,Core.ball,sat_all,sat_imp,
        memClause,Option.elim,setIncl]
      rfl
    · intro z hz
      obtain ⟨a,ha,za⟩ := ho.1.1
      have eq := (extensionalitySemantics E).mp (Z _ (by simp [Core.ZF])) a z
        (fun x => iff_of_false (za x) (hz x))
      obtain ⟨U,g,_⟩ := get z (ord.1 _ ob _ (eq ▸ ha))
      exact ⟨U,g,fun x h => (hz x h).elim⟩
    · rintro x y hx ny ⟨U,gx,s⟩
      obtain ⟨w,hw,nw⟩ := ho.1.2 _ hx
      have eq := (extensionalitySemantics E).mp (Z _ (by simp [Core.ZF])) w y
        (fun i => (nw i).trans (ny i).symm)
      have yb := ord.1 _ ob y (eq ▸ hw)
      obtain ⟨W,gy,_⟩ := get _ yb
      have xy := (ny x).mpr (.inr rfl)
      refine ⟨W,gy,?_⟩
      intro z hz
      rcases (ny z).mp hz with e|rfl
      · exact mono gx gy yb xy z (s z e)
      · exact (levels _ _ gy _).mpr ⟨trivial,_,_,xy,gx,s⟩
  intro F f
  obtain ⟨a,ab,hf⟩ := boundValues (F := F) (L := L) Z reg (by
    intro i hi
    obtain ⟨x,g,_⟩ := f.1.1.2 _ hi
    obtain ⟨_,j,U,jb,v,s⟩ := (levels _ _ vB _).mp (f.2 _ _ g)
    exact ⟨j,jb,x,U,g,v,s⟩)
  obtain ⟨b,bb,ob',ab'⟩ : ∃ b, E b β ∧ E o b ∧ E a b := by
    rcases ord.2.2.2.1 o ob a ab with eq|oa|ao
    · obtain ⟨b,hb,l⟩ := regularLimit Z ho reg a ab
      exact ⟨b,hb,eq.symm ▸ l,l⟩
    · obtain ⟨b,hb,l⟩ := regularLimit Z ho reg a ab
      exact ⟨b,hb,(ordMember ord hb).1 _ l _ oa,l⟩
    · obtain ⟨b,hb,l⟩ := regularLimit Z ho reg o ob
      exact ⟨b,hb,l,(ordMember ord hb).1 _ l _ ao⟩
  obtain ⟨c,cb,bc⟩ := regularLimit Z ho reg b bb
  obtain ⟨e,eb,ce⟩ := regularLimit Z ho reg c cb
  obtain ⟨U,gu,_⟩ := get b bb
  obtain ⟨W,gw,_⟩ := get c cb
  obtain ⟨Y,gy,_⟩ := get e eb
  refine (levels _ _ vB _).mpr ⟨trivial,e,Y,eb,gy,?_⟩
  intro z hz
  obtain ⟨i,hi,x,k⟩ := f.1.2 _ hz
  obtain ⟨j,ja,y,V,g,v,s⟩ := hf _ hi
  obtain rfl := (f.1.1.2 _ hi).unique g (show graphValue E F i x from ⟨z,hz,k⟩)
  have xu := (levels _ _ gu _).mpr ⟨trivial,j,V,(ordMember ord bb).1 _ ab' _ ja,v,s⟩
  obtain ⟨A,ga,sa⟩ := nat _ hi
  have iu := (levels _ _ gu i).mpr ⟨trivial,i,A,(ordMember ord bb).1 _ ob' _ hi,ga,sa⟩
  obtain ⟨l,hl,m,hm,pair⟩ := k
  have lw := (levels _ _ gw l).mpr ⟨trivial,b,U,bc,gu,fun t ht =>
    ((hl t).mp ht).elim (fun e => e.symm ▸ iu) (fun e => e.symm ▸ iu)⟩
  have mw := (levels _ _ gw m).mpr ⟨trivial,b,U,bc,gu,fun t ht =>
    ((hm t).mp ht).elim (fun e => e.symm ▸ iu) (fun e => e.symm ▸ xu)⟩
  exact (levels _ _ gy z).mpr ⟨trivial,c,W,ce,gw,fun t ht =>
    ((pair t).mp ht).elim (fun e => e.symm ▸ lw) (fun e => e.symm ▸ mw)⟩


theorem enumerate (Z : modelsZF E) {A : M} (small : injectsInto E A o) (ne : ∃ x, E x A) :
    ∃ f, Into E f o A ∧ ∀ x, E x A → ∃ i, graphValue E f i x := by
  classical
  obtain ⟨g,gf,into,inj⟩ := small
  obtain ⟨a,ha⟩ := ne
  let φ : BinaryForm (Fin 2) := Core.eval (up2 0) none (some none) ⊔
    ((Core.exist (Core.eval (up3 0) none (up2 none))).not ⊓ Core.eq none (up2 1))
  have sp (i x) : instanceRel E φ ![g,a] i x ↔
      graphValue E g x i ∨ (¬ ∃ y, graphValue E g y i) ∧ x = a := by
    simp only [instanceRel,φ,sat_or,sat_inf,sat_not,sat_ex,Grid.sat_eval,sat_eq,Option.elim]
    rfl
  have fn (i) (_ : E i o) : ∃! x, instanceRel E φ ![g,a] i x := by
    by_cases e : ∃ y, graphValue E g y i
    · obtain ⟨y,v⟩ := e
      refine ⟨y,(sp _ _).mpr (.inl v),fun x w => ?_⟩
      exact inj _ _ _ (((sp _ _).mp w).resolve_right (fun n => n.1 ⟨y,v⟩)) v
    exact ⟨a,(sp _ _).mpr (.inr ⟨e,rfl⟩),fun x w =>
      (((sp _ _).mp w).resolve_left (fun v => e ⟨_,v⟩)).2⟩
  obtain ⟨f,⟨hf,r⟩,_⟩ := exactGraph E Z φ ![g,a] o fn
  refine ⟨f,⟨hf,?_⟩,?_⟩
  · intro i x w
    rcases (sp _ _).mp ((r _ _).mp w).2 with v|⟨_,rfl⟩
    · exact (gf.1.1 x).mpr ⟨i,v⟩
    · exact ha
  · intro x hx
    obtain ⟨i,w,_⟩ := gf.1.2 _ hx
    exact ⟨i,(r _ _).mpr ⟨into _ _ w,(sp _ _).mpr (.inl w)⟩⟩

variable {β B : M}

theorem rangeMem (Z : modelsZF E) (reg : Regular E (fun _ => True) o β)
    (level : Level E (fun _ => True) β B) {F X : M} (seq : Into E F o B)
    (sub : ∀ x, E x X → ∃ i, graphValue E F i x) : E X B := by
  obtain ⟨_,_,_,d,L,_,_,nd,gL,vB,levels⟩ := level
  obtain ⟨b,hb,small⟩ := boundValues (F := F) (L := L) Z reg (by
    intro i hi
    obtain ⟨x,g,_⟩ := seq.1.1.2 _ hi
    obtain ⟨_,j,U,jb,v,s⟩ := (levels _ _ vB _).mp (seq.2 _ _ g)
    exact ⟨j,jb,x,U,g,v,s⟩)
  obtain ⟨U,gu,_⟩ := gL.1.2 _ ((nd b).mpr (.inl hb))
  refine (levels _ _ vB X).mpr ⟨trivial,b,U,hb,gu,?_⟩
  intro x hx
  obtain ⟨i,g⟩ := sub x hx
  have hi := (seq.1.1.1 _).mpr ⟨_,g⟩
  obtain ⟨j,hj,y,W,h,gW,s⟩ := small i hi
  obtain rfl := (seq.1.1.2 _ hi).unique g h
  exact (levels _ _ gu _).mpr ⟨trivial,j,W,hj,gW,s⟩

theorem smallSubset (Z : modelsZF E) (reg : Regular E (fun _ => True) o β)
    (level : Level E (fun _ => True) β B) {X : M} (small : injectsInto E X o)
    (sub : setIncl E X B) : E X B := by
  by_cases ne : ∃ x, E x X
  · obtain ⟨f,g,s⟩ := enumerate Z small ne
    exact rangeMem Z reg level (F := f) ⟨g.1,fun i y v => sub _ (g.2 _ _ v)⟩ s
  obtain ⟨_,_,_,_,_,_,_,nd,gL,vB,levels⟩ := level
  obtain ⟨U,gu,_⟩ := gL.1.2 _ ((nd o).mpr (.inl reg.2.2.1))
  exact (levels _ _ vB X).mpr ⟨trivial,o,U,reg.2.2.1,gu,fun x hx => (ne ⟨x,hx⟩).elim⟩

theorem containsSmallTransitive (Z : modelsZF E) (reg : Regular E (fun _ => True) o β)
    (level : Level E (fun _ => True) β B) {A : M} (small : injectsInto E A o)
    (tr : Core.transSet E A) : setIncl E A B := by
  obtain ⟨d,hd,_⟩ := exactSubset E Z (Core.mem none (some (0 : Fin 1))).not ![B] A
  have test (x) : E x d ↔ E x A ∧ ¬ E x B := (hd x).trans (and_congr Iff.rfl (sat_not ..))
  intro x hx
  by_contra bad
  obtain ⟨y,hy,min⟩ := (foundationSemantics E).mp (Z _ (by simp [Core.ZF])) d
    ⟨x,(test x).mpr ⟨hx,bad⟩⟩
  obtain ⟨ya,n⟩ := (test y).mp hy
  apply n
  apply smallSubset Z reg level (injectionTrans Z (inclusionInjection Z (tr y ya)) small)
  intro z hz
  by_contra b
  exact min z hz ((test z).mpr ⟨tr _ ya _ hz,b⟩)

theorem pairMem (Z : modelsZF E) (ho : leastInductive E o)
    (reg : Regular E (fun _ => True) o β) (level : Level E (fun _ => True) β B)
    {x y z : M} (hx : E x B) (hy : E y B) (k : kuratowski E x y z) : E z B := by
  have twoMem (a b c : M) (ha : E a B) (hb : E b B) (k : twoSet E a b c) : E c B := by
    obtain ⟨_,_,ord,d,L,_,_,nd,gL,vB,levels⟩ := level
    obtain ⟨_,i,U,hi,gu,su⟩ := (levels _ _ vB _).mp ha
    obtain ⟨_,j,W,hj,gw,sw⟩ := (levels _ _ vB _).mp hb
    obtain ⟨l,hl,il,jl⟩ : ∃ l, E l β ∧ E i l ∧ E j l := by
      rcases ord.2.2.2.1 i hi j hj with eq|ij|ji
      · obtain ⟨l,hl,v⟩ := regularLimit Z ho reg j hj
        exact ⟨l,hl,eq.symm ▸ v,v⟩
      · obtain ⟨l,hl,v⟩ := regularLimit Z ho reg j hj
        exact ⟨l,hl,(ordMember ord hl).1 _ v _ ij,v⟩
      · obtain ⟨l,hl,v⟩ := regularLimit Z ho reg i hi
        exact ⟨l,hl,v,(ordMember ord hl).1 _ v _ ji⟩
    obtain ⟨V,gv,_⟩ := gL.1.2 _ ((nd l).mpr (.inl hl))
    refine (levels _ _ vB _).mpr ⟨trivial,l,V,hl,gv,?_⟩
    intro t ht
    rcases (k _).mp ht with rfl|rfl
    · exact (levels _ _ gv _).mpr ⟨trivial,i,U,il,gu,su⟩
    · exact (levels _ _ gv _).mpr ⟨trivial,j,W,jl,gw,sw⟩
  obtain ⟨s,hs,w,hw,hz⟩ := k
  exact twoMem _ _ _ (twoMem _ _ _ hx hx hs) (twoMem _ _ _ hx hy hw) hz

theorem countedGraph (Z : modelsZF E) (ho : leastInductive E o)
    (reg : Regular E (fun _ => True) o β) (level : Level E (fun _ => True) β B)
    {A f : M} (small : injectsInto E A o) (tr : Core.transSet E A)
    (ne : ∃ x, E x A) (g : Into E f A B) : Counted E o B f := by
  obtain ⟨e,he,onto⟩ := enumerate Z small ne
  let φ : BinaryForm (Fin 2) := Core.exist (Core.exist
    (Core.eval (up4 0) (up3 none) (some none) ⊓
      (Core.eval (up4 1) (some none) none ⊓ Core.pair (some none) none (up2 none))))
  have sp (i z) : instanceRel E φ ![e,f] i z ↔
      ∃ x y, graphValue E e i x ∧ graphValue E f x y ∧ kuratowski E x y z := by
    simp only [instanceRel,φ,sat_ex,sat_inf,Grid.sat_eval,Grid.sat_pair,Option.elim]
    rfl
  have fn (i) (hi : E i o) : ∃! z, instanceRel E φ ![e,f] i z := by
    obtain ⟨x,v,_⟩ := he.1.1.2 i hi
    have hx := he.2 _ _ v
    obtain ⟨y,w,_⟩ := g.1.1.2 _ hx
    obtain ⟨z,k,uniq⟩ := pairExists E Z x y
    refine ⟨z,(sp _ _).mpr ⟨x,y,v,w,k⟩,?_⟩
    intro t ht
    obtain ⟨a,b,p,q,u⟩ := (sp _ _).mp ht
    obtain rfl := (he.1.1.2 i hi).unique p v
    obtain rfl := (g.1.1.2 _ hx).unique q w
    exact uniq t u
  obtain ⟨l,⟨gl,val⟩,_⟩ := exactGraph E Z φ ![e,f] o fn
  have inB := containsSmallTransitive Z reg level small tr
  have lb : Into E l o B := by
    refine ⟨gl,?_⟩
    intro i z w
    obtain ⟨x,y,p,q,k⟩ := (sp _ _).mp ((val _ _).mp w).2
    exact pairMem Z ho reg level (inB _ (he.2 _ _ p)) (g.2 _ _ q) k
  have surj (z) (hz : E z f) : ∃ i, graphValue E l i z := by
    obtain ⟨x,hx,y,k⟩ := g.1.2 _ hz
    obtain ⟨i,p⟩ := onto x hx
    exact ⟨i,(val _ _).mpr ⟨(he.1.1.1 _).mpr ⟨_,p⟩,(sp _ _).mpr ⟨x,y,p,⟨z,hz,k⟩,k⟩⟩⟩
  refine ⟨rangeMem Z reg level lb surj,l,rootClosed Z ho reg level _ lb,⟨gl,?_⟩,surj⟩
  intro i z w
  obtain ⟨x,y,_,⟨u,hu,p⟩,k⟩ := (sp _ _).mp ((val _ _).mp w).2
  exact (pairEquality E Z _ _ _ _ _ _ p k).mpr ⟨rfl,rfl⟩ ▸ hu

end Closure

omit h C tree act in
theorem rowUnique (Z : modelsZF E) (graph : graphOn E D o)
    {i β A L U J γ B F W K : M} (r : Row E D i β A L U J) (r' : Row E D i γ B F W K) :
    β = γ ∧ A = B ∧ L = F ∧ U = W ∧ J = K := by
  obtain ⟨x,y,z,w,g,a,b,c,e⟩ := r
  obtain ⟨x',y',z',w',g',a',b',c',e'⟩ := r'
  have eq := (graph.1.2 _ ((graph.1.1 _).mpr ⟨_,g⟩)).unique g g'
  obtain ⟨e1,ey⟩ := (pairEquality E Z _ _ _ _ _ _ a a').mp eq
  obtain ⟨e2,ez⟩ := (pairEquality E Z _ _ _ _ _ _ b b').mp ey
  obtain ⟨e3,ew⟩ := (pairEquality E Z _ _ _ _ _ _ c c').mp ez
  exact ⟨e1,e2,e3,(pairEquality E Z _ _ _ _ _ _ e e').mp ew⟩

omit tree act in
theorem HullPart.originalRow (d : Diagram E o t D) {i β A L U J : M}
    (row : Row E G i β A L U J) :
    E i o ∧ ∃ γ B F W K, Row E D i γ B F W K ∧ graphValue E q γ β ∧
      graphValue E q B A ∧ graphValue E q F L ∧ graphValue E q W U ∧ graphValue E q K J := by
  have gg := (h.graph C h.images.2).mpr d.graph
  have hi : E i o := by
    obtain ⟨x,_,_,_,g,_⟩ := row
    exact (gg.1.1 _).mpr ⟨x,g⟩
  obtain ⟨γ,B,F,W,K,r⟩ := d.rows i hi
  obtain ⟨_,_,_,_,_,r',images⟩ := h.readRow C d hi r
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := rowUnique C.H gg row r'
  exact ⟨hi,γ,B,F,W,K,r,images⟩

omit tree act in
theorem HullPart.nonemptyImage {A B : M} (ba : graphValue E q B A) (ne : ∃ x, E x B) :
    ∃ y, E y A := by
  obtain ⟨ha,hb⟩ := h.bounds ba
  let : Nonempty (El T) := ⟨⟨A,ha⟩⟩
  let : Nonempty (El v) := ⟨⟨B,hb⟩⟩
  have tr := h.transfer C (Core.exist (Core.mem none (some (0 : Fin 1))))
    (fun _ => ⟨A,ha⟩) (fun _ => ⟨B,hb⟩) (fun _ => ba)
  change Core.satisfies _ _ _ ↔ Core.satisfies _ _ _ at tr
  simp only [sat_ex,memClause,Option.elim] at tr
  obtain ⟨x,hx⟩ := ne
  obtain ⟨y,hy⟩ := tr.mpr ⟨⟨x,h.rank.2 _ hb _ hx⟩,hx⟩
  exact ⟨_,hy⟩

theorem HullPart.liftsStandard (Z : SetTheory.models E Core.ZFC)
    (d : Diagram E o t D) {i β A L U J : M} (row : Row E G i β A L U J) :
    ∃ γ B F W K f, Row E D i γ B F W K ∧ graphValue E q γ β ∧
      graphValue E q B A ∧ graphValue E q F L ∧ graphValue E q W U ∧ graphValue E q K J ∧
      Into E f A B ∧ Instances E A B f ∧
      (∀ x y, graphValue E f x y ↔ E x A ∧ graphValue E q y x) ∧
      (Zero E i → Level E (fun _ => True) γ B ∧ Regular E (fun _ => True) o γ ∧
        Core.transSet E B ∧ Closed E o B ∧ Counted E o B f) := by
  obtain ⟨hi,γ,B,F,W,K,r,gβ,ba,gL,gU,gJ⟩ := h.originalRow C d row
  obtain ⟨small,f,g,inv,_⟩ := inverseRestriction C.H h ba
  refine ⟨γ,B,F,W,K,f,r,gβ,ba,gL,gU,gJ,g,h.restrictInstances C ba inv,inv,?_⟩
  intro zi
  obtain ⟨b,K',R,F',_,_,_,le,ai,_⟩ := h.activeAt C tree act hi
  have bo := le.elim ((omegaOrder E C.H o C.ho).1 i hi b) (fun e => e.symm ▸ hi)
  obtain ⟨j,hj,nj⟩ := C.ho.1.2 i hi
  obtain ⟨_,_,_,_,_,rb⟩ := d.rows _ bo
  obtain ⟨_,_,_,_,_,rj⟩ := d.rows _ hj
  have step := d.steps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi nj ai r rb rj
  have rl := d.levels _ _ _ _ _ _ r
  rw [rootDomain Z C.ho hi zi t] at rl
  exact ⟨rl.2,rl.1,step.supplier.1,rootClosed C.H C.ho rl.1 rl.2,
    countedGraph C.H C.ho rl.1 rl.2 small (h.transitiveImage ba step.supplier.1)
      (h.nonemptyImage C ba ⟨R,step.room.2.1⟩) g⟩

theorem HullPart.increasing {i j b k r g a l s f : M} (hj : E j o) (ij : E i j)
    (ai : Active E u i b k r g) (aj : Active E u j a l s f) : E r s := by
  have hi := (omegaOrder E C.H o C.ho).1 j hj _ ij
  have ug := (h.graph C h.images.1).mpr tree.2.1
  obtain ⟨_,_,_,_,_,_,_,_,Ai,_,ai',_,qr,_⟩ := h.activeAt C tree act hi
  obtain ⟨_,_,_,_,_,_,_,_,Aj,_,aj',_,qs,_⟩ := h.activeAt C tree act hj
  obtain ⟨_,_,rfl,_⟩ := activeUnique C.H ug hi ai' ai
  obtain ⟨_,_,rfl,_⟩ := activeUnique C.H ug hj aj' aj
  obtain ⟨_,_,_,_,e,_,_,_,inc⟩ := (tree.2.2 j hj).resolve_left (noPad tree.2.1 hj Aj)
  obtain ⟨_,_,eq,_⟩ := activeUnique C.H tree.2.1 hj e Aj
  exact (h.mem qr qs).mpr (eq ▸ inc i _ _ _ _ ij Ai)


section Representatives
omit h C tree act
local notation "up" x:max => some x
private def nameForm {α : Type} (l f a x : α) : Form α :=
  Core.exist (Core.pair (up f) (up a) none ⊓ Core.eval (up l) none (up x))

private theorem nameReal {α : Type} (l f a x : α) (s : α → M) :
    Core.satisfies E (nameForm l f a x) s ↔ Name E (s l) (s f) (s a) (s x) := by
  simp only [nameForm,Name,sat_ex,sat_inf,Grid.sat_pair,Grid.sat_eval,Option.elim]

section Absoluteness
variable {S : Set M}
omit [Nonempty M]
private theorem nameAbs (d : Down E S) (l f a x : S) :
    Name (sub E S) l f a x ↔ Name E l.val f.val a.val x.val := by
  constructor
  · rintro ⟨z,k,g⟩
    exact ⟨_,pairUp d k,(valueIff d _ _ _).mp g⟩
  · rintro ⟨z,k,g⟩
    let w : S := ⟨z,(valueMem d (f := l) g).1⟩
    exact ⟨w,pairDown d k,(valueIff d _ _ _).mpr g⟩

private theorem hasNameAbs (d : Down E S) (l x : S) :
    (∃ f a, Name (sub E S) l f a x) ↔ ∃ f a, Name E l.val f a x.val := by
  constructor
  · rintro ⟨f,a,n⟩
    exact ⟨_,_,(nameAbs d _ _ _ _).mp n⟩
  · rintro ⟨f,a,z,k,g⟩
    obtain ⟨hf,ha⟩ := components d (valueMem d (f := l) g).1 k
    exact ⟨⟨f,hf⟩,⟨a,ha⟩,(nameAbs d _ _ _ _).mpr ⟨z,k,g⟩⟩

private theorem valueAbs (d : Down E S) (l f a : S) :
    (∃ x, Name (sub E S) l f a x) ↔ ∃ x, Name E l.val f.val a.val x := by
  constructor
  · rintro ⟨x,n⟩
    exact ⟨_,(nameAbs d _ _ _ _).mp n⟩
  · rintro ⟨x,z,k,g⟩
    exact ⟨⟨x,(valueMem d (f := l) g).2⟩,(nameAbs d _ _ _ _).mpr ⟨z,k,g⟩⟩

end Absoluteness
namespace HullPart
include h C
theorem name {l L f F a b x y : M} (gl : graphValue E q L l)
    (gf : graphValue E q F f) (ga : graphValue E q b a) (gx : graphValue E q y x) :
    Name E l f a x ↔ Name E L F b y := by
  obtain ⟨hl,hL⟩ := h.bounds gl
  obtain ⟨hf,hF⟩ := h.bounds gf
  obtain ⟨ha,hb⟩ := h.bounds ga
  obtain ⟨hx,hy⟩ := h.bounds gx
  let : Nonempty (El v) := ⟨⟨L,hL⟩⟩
  let : Nonempty (El T) := ⟨⟨l,hl⟩⟩
  have tr := h.transfer C (nameForm (0 : Fin 4) 1 2 3)
    ![⟨l,hl⟩,⟨f,hf⟩,⟨a,ha⟩,⟨x,hx⟩] ![⟨L,hL⟩,⟨F,hF⟩,⟨b,hb⟩,⟨y,hy⟩]
    (by intro i; fin_cases i; exact gl; exact gf; exact ga; exact gx)
  change Core.satisfies _ _ _ ↔ Core.satisfies _ _ _ at tr
  simp only [nameReal] at tr
  exact (nameAbs h.down ⟨l,hl⟩ ⟨f,hf⟩ ⟨a,ha⟩ ⟨x,hx⟩).symm.trans
    (tr.trans (nameAbs h.rankDown ⟨L,hL⟩ ⟨F,hF⟩ ⟨b,hb⟩ ⟨y,hy⟩))

theorem range {l L U W : M} (gl : graphValue E q L l) (gu : graphValue E q W U)
    (ran : ∀ y, E y W ↔ ∃ f a, Name E L f a y) :
    ∀ x, E x U ↔ ∃ f a, Name E l f a x := by
  obtain ⟨hl,hL⟩ := h.bounds gl
  let : Nonempty (El v) := ⟨⟨L,hL⟩⟩
  let : Nonempty (El T) := ⟨⟨l,hl⟩⟩
  intro x
  by_cases hx : E x T
  · obtain ⟨y,gx⟩ := h.liftMem hx
    have hy := (h.bounds gx).2
    let φ : TupleForm 2 := Core.exist (Core.exist
      (nameForm (some (some 0)) (some none) none (some (some 1))))
    have tr := h.transfer C φ ![⟨l,hl⟩,⟨x,hx⟩] ![⟨L,hL⟩,⟨y,hy⟩]
      (by intro i; fin_cases i; exact gl; exact gx)
    change Core.satisfies _ _ _ ↔ Core.satisfies _ _ _ at tr
    simp only [φ,sat_ex,nameReal,Option.elim] at tr
    exact (h.mem gx gu).trans ((ran y).trans
      ((hasNameAbs h.rankDown ⟨L,hL⟩ ⟨y,hy⟩).symm.trans
        (tr.symm.trans (hasNameAbs h.down ⟨l,hl⟩ ⟨x,hx⟩))))
  · apply iff_of_false (fun e => hx (h.down x U e (h.bounds gu).1))
    rintro ⟨_,_,_,_,e⟩
    exact hx (valueMem h.down (f := ⟨l,hl⟩) e).2

theorem hasValue {l L f F a b : M} (gl : graphValue E q L l)
    (gf : graphValue E q F f) (ga : graphValue E q b a) :
    (∃ x, Name E l f a x) ↔ ∃ y, Name E L F b y := by
  obtain ⟨hl,hL⟩ := h.bounds gl
  obtain ⟨hf,hF⟩ := h.bounds gf
  obtain ⟨ha,hb⟩ := h.bounds ga
  let : Nonempty (El v) := ⟨⟨L,hL⟩⟩
  let : Nonempty (El T) := ⟨⟨l,hl⟩⟩
  let φ : TupleForm 3 := Core.exist (nameForm (some 0) (some 1) (some 2) none)
  have tr := h.transfer C φ ![⟨l,hl⟩,⟨f,hf⟩,⟨a,ha⟩] ![⟨L,hL⟩,⟨F,hF⟩,⟨b,hb⟩]
    (by intro i; fin_cases i; exact gl; exact gf; exact ga)
  change Core.satisfies _ _ _ ↔ Core.satisfies _ _ _ at tr
  simp only [φ,sat_ex,nameReal,Option.elim] at tr
  exact (valueAbs h.down ⟨l,hl⟩ ⟨f,hf⟩ ⟨a,ha⟩).symm.trans
    (tr.trans (valueAbs h.rankDown ⟨L,hL⟩ ⟨F,hF⟩ ⟨b,hb⟩))

theorem rep {P B k K r R f F a b : M} (gp : graphValue E q B P)
    (gk : graphValue E q K k) (gr : graphValue E q R r)
    (gf : graphValue E q F f) (ga : graphValue E q b a) :
    Rep E P k r f a ↔ Rep E B K R F b :=
  and_congr (h.mem gf gp) (and_congr (h.graphAt C gf gk) (h.mem ga gr))

theorem names {P B k K r R l L g : M} (gp : graphValue E q B P)
    (gk : graphValue E q K k) (gr : graphValue E q R r) (gl : graphValue E q L l)
    (col : InternalIteration.Collapse E B K R g L) (f a : M) :
    Rep E P k r f a ↔ ∃! x, Name E l f a x := by
  have funL (F b y z) (hy : Name E L F b y) (hz : Name E L F b z) : y = z := by
    obtain ⟨_,_,_,_,_,graph,_⟩ := col
    obtain ⟨i,ki,gi⟩ := hy
    obtain ⟨j,kj,gj⟩ := hz
    obtain rfl := (pairEquality E C.H _ _ _ _ _ _ ki kj).mpr ⟨rfl,rfl⟩
    exact (graph.1.2 _ ((graph.1.1 _).mpr ⟨_,gi⟩)).unique gi gj
  have bounds' (x) (n : Name E l f a x) : E f T ∧ E a T ∧ E x T := by
    obtain ⟨z,kz,vz⟩ := n
    obtain ⟨zt,xt⟩ := valueMem h.down (f := ⟨l,(h.bounds gl).1⟩) vz
    exact ⟨(components h.down zt kz).1,(components h.down zt kz).2,xt⟩
  constructor
  · intro valid
    obtain ⟨F,gf⟩ := h.liftMem (h.down _ _ valid.1 (h.bounds gp).1)
    obtain ⟨b,ga⟩ := h.liftMem (h.down _ _ valid.2.2 (h.bounds gr).1)
    have big := (nameTest C.H col F b).mp ((h.rep C gp gk gr gf ga).mp valid)
    obtain ⟨x,n⟩ := (h.hasValue C gl gf ga).mpr big.exists
    refine ⟨x,n,?_⟩
    intro y m
    obtain ⟨X,gx⟩ := h.liftMem (bounds' _ n).2.2
    obtain ⟨Y,gy⟩ := h.liftMem (bounds' _ m).2.2
    obtain rfl := funL _ _ _ _ ((h.name C gl gf ga gx).mp n) ((h.name C gl gf ga gy).mp m)
    have iso := h.collapse.choose_spec.2.1
    exact (iso.1.1.2 _ (iso.2.2.1 _ _ gy)).unique gy gx
  · rintro ⟨x,n,_⟩
    obtain ⟨ft,at',xt⟩ := bounds' _ n
    obtain ⟨F,gf⟩ := h.liftMem ft
    obtain ⟨b,ga⟩ := h.liftMem at'
    obtain ⟨X,gx⟩ := h.liftMem xt
    have N := (h.name C gl gf ga gx).mp n
    exact (h.rep C gp gk gr gf ga).mpr ((nameTest C.H col F b).mpr
      ⟨X,N,fun y m => funL _ _ _ _ m N⟩)

end HullPart
end Representatives

omit tree act in
theorem HullPart.nameGraph {P B k K r R l L g : M} (gp : graphValue E q B P)
    (gk : graphValue E q K k) (gr : graphValue E q R r) (gl : graphValue E q L l)
    (col : InternalIteration.Collapse E B K R g L) :
    ∃ d, (∀ z, E z d ↔ ∃ f a, Rep E P k r f a ∧ kuratowski E f a z) ∧ graphOn E l d := by
  have names := h.names C gp gk gr gl col
  obtain ⟨_,_,_,_,dom,big,_⟩ := col
  obtain ⟨d,hd,_⟩ := existsDomain E C.H l
  have pairs (w) (wl : E w l) :
      ∃ z x, kuratowski E z x w ∧ ∃ f a, Rep E P k r f a ∧ kuratowski E f a z := by
    obtain ⟨W,qw⟩ := h.liftMem (h.down _ _ wl (h.bounds gl).1)
    obtain ⟨Z,hZ,X,kzx⟩ := big.2 _ ((h.mem qw gl).mp wl)
    obtain ⟨F,b,rep,kfb⟩ := (dom Z).mp hZ
    obtain ⟨z,x,pair,qz,_⟩ := h.splitPair C qw kzx
    obtain ⟨f,a,kfa,qf,qa⟩ := h.splitPair C qz kfb
    exact ⟨z,x,pair,f,a,(h.rep C gp gk gr qf qa).mpr rep,kfa⟩
  have domain (z) : E z d ↔ ∃ f a, Rep E P k r f a ∧ kuratowski E f a z := by
    constructor
    · intro zd
      obtain ⟨x,w,wl,kzx⟩ := (hd z).mp zd
      obtain ⟨z',x',k',rest⟩ := pairs w wl
      obtain ⟨rfl,_⟩ := (pairEquality E C.H _ _ _ _ _ _ kzx k').mp rfl
      exact rest
    · rintro ⟨f,a,rep,kfa⟩
      obtain ⟨x,⟨w,k',v⟩,_⟩ := (names _ _).mp rep
      obtain rfl := (pairEquality E C.H _ _ _ _ _ _ kfa k').mpr ⟨rfl,rfl⟩
      exact (hd _).mpr ⟨x,v⟩
  refine ⟨d,domain,⟨hd,?_⟩,?_⟩
  · intro z zd
    obtain ⟨f,a,rep,kfa⟩ := (domain z).mp zd
    obtain ⟨x,v⟩ := (hd z).mp zd
    exact ⟨x,v,fun y vy => ((names f a).mp rep).unique ⟨z,kfa,vy⟩ ⟨z,kfa,v⟩⟩
  · intro w wl
    obtain ⟨z,x,kzx,rep⟩ := pairs w wl
    exact ⟨z,(domain z).mpr rep,x,kzx⟩

/-- Parts of a collapsed step determined directly by the name graph, without
a satisfaction computation in the ultrapower. -/
structure NameData (E : M → M → Prop) (k r g A P d L U J : M) : Prop where
  supplier : E k A ∧ E r A ∧ E g A
  parent : E k P
  map : graphOn E J P
  nameGraph : ∃ d, (∀ z, E z d ↔ ∃ f a, Rep E P k r f a ∧ kuratowski E f a z) ∧ graphOn E L d
  names : ∀ f a, Rep E P k r f a ↔ ∃! x, Name E L f a x
  range : Core.transSet E U ∧ ∀ x, E x U ↔ ∃ f a, Name E L f a x
  strict : E d U ∧ E r d
  below : ∀ f a x, Name E L f a x → ∀ y, E y x → ∃ h b, Name E L h b y

theorem HullPart.nameData (d : Diagram E o t D)
    {i j b k r g β A L U J γ P F W K δ Q R X N : M}
    (hi : E i o) (nj : Next E i j) (ai : Active E u i b k r g)
    (ri : Row E G i β A L U J) (rb : Row E G b γ P F W K) (rj : Row E G j δ Q R X N) :
    NameData E k r g A P δ L U J := by
  have ug := (h.graph C h.images.1).mpr tree.2.1
  obtain ⟨b',k',r',g',_,_,_,_,a,_,ai',qk,qr,qg⟩ := h.activeAt C tree act hi
  obtain ⟨rfl,rfl,rfl,rfl⟩ := activeUnique C.H ug hi ai' ai
  obtain ⟨_,_,_,_,_,_,irow,_,qa,ql,qu,qj⟩ := h.originalRow C d ri
  obtain ⟨_,_,_,_,_,_,brow,_,qp,_⟩ := h.originalRow C d rb
  obtain ⟨_,_,_,_,_,_,jrow,qd,_⟩ := h.originalRow C d rj
  have s := d.steps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi nj a irow brow jrow
  have range := h.range C ql qu s.range
  have tr : Core.transSet E U := by
    apply h.transitiveImage qu
    intro x hx y hy
    obtain ⟨f,z,n⟩ := (s.range _).mp hx
    obtain ⟨_,_,_,_,_,_,tests⟩ := s.quotient
    exact (s.range _).mpr ((tests _ _ _ n).2 _ hy)
  obtain ⟨hk,_⟩ := s.supplier.2.2.2
  obtain ⟨hp,_⟩ := s.parent.2.2.2
  exact ⟨⟨(h.mem qk qa).mpr hk,(h.mem qr qa).mpr s.room.2.1,(h.mem qg qa).mpr s.room.1⟩,
    (h.mem qk qp).mpr hp,(h.graphAt C qj qp).mpr s.map.1,
    h.nameGraph C qp qk qr ql s.quotient,h.names C qp qk qr ql s.quotient,⟨tr,range⟩,
    ⟨(h.mem qd qu).mpr s.strict.1,(h.mem qr qd).mpr s.strict.2.1⟩,
    fun f a x n y hy => (range _).mp (tr x ((range _).mpr ⟨f,a,n⟩) y hy)⟩

section Satisfaction
omit h C tree act
open Codes.Grid
open private truthInCut from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Hulls

private def memCodeF {α : Type} (m e : α) : Form α :=
  structureForm false m e m ⊓ Core.univ (Core.univ
    ((Core.eval (some (some e)) (some none) none).iff
      (Core.mem (some none) (some (some m)) ⊓
        (Core.mem none (some (some m)) ⊓ Core.mem (some none) none))))

private theorem memCodeReal {α : Type} (s : α → M) (m e : α) :
    Core.satisfies E (memCodeF m e) s ↔ Membership E (s m) (s e) := by
  simp only [memCodeF,sat_inf,structSpec,sat_all,sat_iff,sat_eval,memClause,Option.elim,Membership]

private def edgeSupply : L.Sentence :=
  Core.univ ((Core.empty none).not.imp (Core.exist (memCodeF (some none) none)))

private theorem edgeReal : Core.satisfies E edgeSupply default ↔
    ∀ A, ¬ voidSet E A → ∃ e, Membership E A e := by
  simp only [edgeSupply,sat_all,sat_imp,sat_not,sat_empty,sat_ex,memCodeReal,Option.elim]

private def extendSupply : L.Sentence :=
  Core.univ ((omegaForm none).imp (Core.univ ((Core.empty none).not.imp
    (Core.ball (some none) (Core.univ ((seqForm (some (some none)) (some none) none).imp
      (Core.exist (seqForm (some (some (some none))) (some (some (some (some none)))) none ⊓
        Core.restriction none (some (some none)) (some none)))))))))

private theorem extendReal : Core.satisfies E extendSupply default ↔
    ∀ w, leastInductive E w → ∀ m, ¬ voidSet E m → ∀ k, E k w →
      ∀ l, finiteSeq E m k l → ∃ s, finiteSeq E m w s ∧ isRestriction E s k l := by
  simp only [extendSupply,sat_all,omegaReal,sat_imp,sat_not,sat_empty,Core.ball,memClause,
    seqSpec,sat_ex,sat_inf,restrReal,Option.elim]

/-- The fragment needed for the anti-collapse. Only the tuple up to the
internal width of a formula has to belong to the smaller universe. -/
structure TruthRank (E : M → M → Prop) (p : Programs) (o v : M) : Prop where
  down : Down E {x | E x v}
  omega : E o v
  edges : ∀ A, E A v → ¬ voidSet E A → ∃ e, E e v ∧ Membership E A e
  pad : ∀ A, E A v → ¬ voidSet E A → ∀ n, E n o → ∀ l, finiteSeq E A n l →
    ∃ s, E s v ∧ finiteSeq E A o s ∧ isRestriction E s n l
  truth : ∀ [Nonempty {z // E z v}] (A e c s : {z // E z v}), Membership E A.val e.val →
    E c.val o → finiteSeq E A.val o s.val →
    (TrueAt (fun x y : {z // E z v} => E x.val y.val) p false A e A c s ↔ TrueAt E p false A.val e.val A.val c.val s.val)

omit [Nonempty M] in
private theorem edgeAbs {S : Set M} (d : Down E S) (m e : S) :
    Membership (sub E S) m e ↔ Membership E m.val e.val := by
  constructor
  · rintro ⟨⟨ne,dom,_⟩,val⟩
    refine ⟨⟨fun n => ne (fun z hz => n _ hz),?_,by simp⟩,?_⟩
    · intro z hz
      obtain ⟨x,hx,y,hy,k⟩ := dom ⟨z,d _ _ hz e.property⟩ hz
      exact ⟨_,hx,_,hy,pairUp d k⟩
    · intro x y
      constructor
      · intro g
        obtain ⟨hx,hy⟩ := valueMem d (f := e) g
        exact (val ⟨x,hx⟩ ⟨y,hy⟩).mp ((valueIff d _ _ _).mpr g)
      · rintro ⟨hx,hy,r⟩
        let a : S := ⟨x,d _ _ hx m.property⟩
        let b : S := ⟨y,d _ _ hy m.property⟩
        exact (valueIff d e a b).mp ((val a b).mpr ⟨hx,hy,r⟩)
  · exact fun h => ⟨structureDown d h.1,fun x y => (valueIff d _ _ _).trans (h.2 _ _)⟩

private theorem omegaUnique (Z : modelsZF E) {w : M} (a : leastInductive E w)
    (b : leastInductive E o) : w = o :=
  (extensionalitySemantics E).mp (Z _ (by simp [Core.ZF])) w o fun x =>
    ⟨a.2 o b.1 x,b.2 w a.1 x⟩

theorem truthRankOfAgreement (Z : modelsZF E) (ho : leastInductive E o)
    [Nonempty (El v)] [Nonempty ↥{x | E x v}] (d : Down E {x | E x v})
    (a : Agreement E {x | E x v} p)
    (pair : Core.satisfies (Rel v) Core.pairingAx default)
    (edge : Core.satisfies (Rel v) edgeSupply default)
    (pad : Core.satisfies (Rel v) extendSupply default) : TruthRank E p o v := by
  obtain ⟨w,hw,hw',pow,⟨D',l,r,_,J,syn,ev⟩,_⟩ := a
  obtain rfl := omegaUnique Z hw' ho
  refine ⟨d,w.property,?_,?_,?_⟩
  · intro A ha ne
    obtain ⟨e,me⟩ := edgeReal.mp edge ⟨A,ha⟩ (fun n => ne (voidUp d n))
    exact ⟨e.val,e.property,(edgeAbs d _ _).mp me⟩
  · intro A ha ne n hn b hb
    let m : El v := ⟨A,ha⟩
    let k : El v := ⟨n,d _ _ hn w.property⟩
    obtain ⟨X,_,tx⟩ := pow m k hn
    let b' : El v := ⟨b,d _ _ ((tx b).mpr hb) X.property⟩
    obtain ⟨s,hs,rr⟩ := extendReal.mp pad w hw m (fun z => ne (voidUp d z))
      k hn b' ((finiteIff d _ _ _).mpr hb)
    exact ⟨_,s.property,(finiteIff d _ _ _).mp hs,restrictionUp d rr⟩
  · intro _ A e c s me hc hs
    exact truthInCut d (show Context D' p from ⟨Z,hw',l,r⟩) syn ev pair pow A e me.1
      ⟨c,hc⟩ s hs


/-- Choose the syntax programs and a hull with truth absolute on both sides. -/
theorem truthHull (Z : SetTheory.models E Core.ZFC) (ho : leastInductive E o) (t D : M) :
    ∃ (I : Machine E o) (p : Programs), Context I p ∧
      ∃ v H T q u G, HullPart E I p t D v H T q u G ∧ TruthRank E p o T ∧ TruthRank E p o v := by
  classical
  have zf : modelsZF E := fun σ w => Z σ (Set.mem_insert_of_mem _ w)
  obtain ⟨p,F,hF,abs⟩ := hierarchyAbsoluteness.{u}
  obtain ⟨machine,ranks⟩ := abs E zf
  obtain ⟨I,laws,rep,_⟩ := machine o ho
  have ctx : Context I p := ⟨zf,ho,laws,rep⟩
  let S := insert edgeSupply (insert extendSupply (insert Core.pairingAx F))
  have ok : ∀ σ ∈ S, Core.truth E σ default := by
    intro σ j
    rcases Finset.mem_insert.mp j with rfl|j
    · exact edgeReal.mpr fun _ ne => membershipCode ctx ne
    rcases Finset.mem_insert.mp j with rfl|j
    · apply extendReal.mpr
      intro w hw m ne k hk a ha
      obtain rfl := omegaUnique zf hw ho
      exact padTuple ctx ne ⟨k,hk⟩ a ha
    rcases Finset.mem_insert.mp j with rfl|j
    · exact zf _ (by simp [Core.ZF])
    · exact zf _ (hF j)
  obtain ⟨v,H,T,q,u,G,h,model⟩ := reflectedHull Z ctx t D S ok
  have good (X : M) (d : Down E {z | E z X}) (ox : E o X)
      (m : ∀ σ ∈ S, Core.truth (Rel X) σ default) : TruthRank E p o X := by
    let : Nonempty (El X) := ⟨⟨o,ox⟩⟩
    let : Nonempty ↥{z | E z X} := ⟨⟨o,ox⟩⟩
    apply truthRankOfAgreement zf ho d
    · apply ranks _ d
      intro σ hs
      exact m _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hs)))
    · exact m _ (by simp [S])
    · exact m _ (by simp [S])
    · exact m _ (by simp [S])
  have b := h.bounds h.fixed.1
  refine ⟨I,p,ctx,v,H,T,q,u,G,h,good _ h.down b.1 ?_,good _ h.rankDown b.2 model⟩
  intro σ j
  exact (h.transfer ctx σ default default (by intro i; cases i)).mpr (model σ j)

include h C in
theorem HullPart.matchEdges (a : TruthRank E p o T) {A B : M} (ba : graphValue E q B A)
    (ne : ¬ voidSet E A) :
    ∃ e b, Membership E A e ∧ Membership E B b ∧ graphValue E q b e := by
  obtain ⟨ha,hb⟩ := h.bounds ba
  obtain ⟨e,he,me⟩ := a.edges A ha ne
  obtain ⟨b,g⟩ := h.liftMem he
  have bv := (h.bounds g).2
  let : Nonempty (El v) := ⟨⟨B,hb⟩⟩
  let : Nonempty (El T) := ⟨⟨A,ha⟩⟩
  have tr := h.transfer C (memCodeF (0 : Fin 2) 1) ![⟨A,ha⟩,⟨e,he⟩] ![⟨B,hb⟩,⟨b,bv⟩]
    (by intro i; fin_cases i; exact ba; exact g)
  change Core.satisfies _ _ _ ↔ Core.satisfies _ _ _ at tr
  simp only [memCodeReal] at tr
  exact ⟨e,b,me,(edgeAbs h.rankDown ⟨B,hb⟩ ⟨b,bv⟩).mp
    (tr.mp ((edgeAbs h.down ⟨A,ha⟩ ⟨e,he⟩).mpr me)),g⟩

include h C in
theorem HullPart.matchedTruth (small : TruthRank E p o T) (large : TruthRank E p o v)
    {A B a b s w : M} (ba : graphValue E q B A) (be : graphValue E q b a)
    (ma : Membership E A a) (mb : Membership E B b) (ws : graphValue E q w s)
    (hs : finiteSeq E A o s) (hw : finiteSeq E B o w) (c : Codes.Num E o) :
    TrueAt E p false A a A c.val s ↔ TrueAt E p false B b B c.val w := by
  obtain ⟨ha,hb⟩ := h.bounds ba
  obtain ⟨ea,eb⟩ := h.bounds be
  obtain ⟨st,wv⟩ := h.bounds ws
  have cc := h.fixed.2 c.val c.property
  obtain ⟨ct,cv⟩ := h.bounds cc
  let : Nonempty (El v) := ⟨⟨B,hb⟩⟩
  let : Nonempty (El T) := ⟨⟨A,ha⟩⟩
  have tr := h.transfer C (satisfaction p false 0 1 2 3 (4 : Fin 5))
    ![⟨A,ha⟩,⟨a,ea⟩,⟨A,ha⟩,⟨c.val,ct⟩,⟨s,st⟩]
    ![⟨B,hb⟩,⟨b,eb⟩,⟨B,hb⟩,⟨c.val,cv⟩,⟨w,wv⟩]
    (by intro i; fin_cases i; exact ba; exact be; exact ba; exact cc; exact ws)
  exact (small.truth ⟨A,ha⟩ ⟨a,ea⟩ ⟨_,ct⟩ ⟨s,st⟩ ma c.property hs).symm.trans
    (tr.trans (large.truth ⟨B,hb⟩ ⟨b,eb⟩ ⟨_,cv⟩ ⟨w,wv⟩ mb c.property hw))


theorem mapAssignment (Z : modelsZF E) {s f A B : M} (hs : Into E s o A)
    (hf : Into E f A B) :
    ∃ w, Into E w o B ∧ ∀ i x y, graphValue E s i x → graphValue E f x y →
      graphValue E w i y := by
  let φ : BinaryForm (Fin 2) := Core.exist
    (Core.eval (some (some (some 0))) (some (some none)) none ⊓
      Core.eval (some (some (some 1))) none (some none))
  have sp (i y) : instanceRel E φ ![s,f] i y ↔ ∃ x, graphValue E s i x ∧ graphValue E f x y := by
    simp only [instanceRel,φ,sat_ex,sat_inf,sat_eval,Option.elim]
    rfl
  have fn (i) (hi : E i o) : ∃! y, instanceRel E φ ![s,f] i y := by
    obtain ⟨x,v,_⟩ := hs.1.1.2 _ hi
    have xa := hs.2 _ _ v
    obtain ⟨y,g,u⟩ := hf.1.1.2 _ xa
    refine ⟨y,(sp _ _).mpr ⟨x,v,g⟩,?_⟩
    intro z hz
    obtain ⟨b,vb,gb⟩ := (sp _ _).mp hz
    obtain rfl := (hs.1.1.2 _ hi).unique vb v
    exact u _ gb
  obtain ⟨w,⟨gw,val⟩,_⟩ := exactGraph E Z φ ![s,f] o fn
  refine ⟨w,⟨gw,?_⟩,fun i x y v g =>
    (val _ _).mpr ⟨(hs.1.1.1 i).mpr ⟨_,v⟩,(sp _ _).mpr ⟨x,v,g⟩⟩⟩
  intro i y vy
  obtain ⟨_,_,g⟩ := (sp i y).mp ((val i y).mp vy).2
  exact hf.2 _ _ g

include h C in
theorem HullPart.inverseEmbedding (small : TruthRank E p o T) (large : TruthRank E p o v)
    {A B f : M} (ba : graphValue E q B A) (ne : ¬ voidSet E A) (hf : Into E f A B)
    (inv : ∀ x y, graphValue E f x y ↔ E x A ∧ graphValue E q y x) :
    Embedding E I A B f := by
  obtain ⟨a,b,ma,mb,be⟩ := h.matchEdges C small ba ne
  obtain ⟨R,gr,_⟩ := graphExists C false A a A
  obtain ⟨S,gs,_⟩ := graphExists C false B b B
  refine ⟨hf,a,b,R,S,ma,mb,gr,gs,?_⟩
  intro s hs
  obtain ⟨w,hw,map⟩ := mapAssignment C.H hs hf
  refine ⟨w,hw,map,?_⟩
  intro c _
  rw [← trueSpec C ma.1 gr,← trueSpec C mb.1 gs]
  obtain ⟨l,hl,sl⟩ := restrictTuple C (m := A) (s := s) hs (width I c)
  obtain ⟨s',st,hs',sl'⟩ := small.pad A (h.bounds ba).1 ne _ (width I c).property l hl
  obtain ⟨w',ws⟩ := h.liftMem st
  have gw' := (h.graph C ws).mp hs'.1
  have read (i) (hi : E i o) (x y) (v : graphValue E s' i x) (g : graphValue E f x y) :
      graphValue E w' i y := (h.value C ws (h.fixed.2 _ hi) ((inv _ _).mp g).2).mp v
  have hw' : finiteSeq E B o w' := by
    refine ⟨gw',?_⟩
    intro i y vy
    have hi := (gw'.1.1 i).mpr ⟨_,vy⟩
    obtain ⟨x,vx,_⟩ := hs'.1.1.2 _ hi
    obtain ⟨z,gz,_⟩ := hf.1.1.2 _ (hs'.2 _ _ vx)
    obtain rfl := (gw'.1.2 _ hi).unique vy (read _ hi _ _ vx gz)
    exact hf.2 _ _ gz
  have agr : Agree I c s s' := fun i lt _ x =>
    (restrictRead sl lt x).trans (restrictRead sl' lt x).symm
  have agr' : Agree I c w w' := by
    intro i lt occ y
    obtain ⟨x,vx,_⟩ := hs.1.1.2 _ i.property
    obtain ⟨z,gz,_⟩ := hf.1.1.2 _ (hs.2 _ _ vx)
    have m := map _ _ _ vx gz
    have n := read _ i.property _ _ ((agr i lt occ x).mp vx) gz
    exact ⟨fun v => (hw.1.1.2 _ i.property).unique m v ▸ n,
      fun v => (gw'.1.2 _ i.property).unique n v ▸ m⟩
  exact (truthCongr C ma.1 hs hs' agr).trans
    ((h.matchedTruth C small large ba be ma mb ws hs' hw' c).trans
      (truthCongr C mb.1 hw hw' agr').symm)

include h C tree act in
theorem HullPart.lifts (small : TruthRank E p o T) (large : TruthRank E p o v)
    (Z : SetTheory.models E Core.ZFC) (d : Diagram E o t D)
    (i β A L U J : M) (row : Row E G i β A L U J) :
    ∃ γ B F W K f, Row E D i γ B F W K ∧ graphValue E q γ β ∧
      graphValue E q B A ∧ graphValue E q F L ∧ graphValue E q W U ∧ graphValue E q K J ∧
      Embedding E I A B f ∧ (∀ x y, graphValue E f x y ↔ E x A ∧ graphValue E q y x) ∧
      (Zero E i → Level E (fun _ => True) γ B ∧ Regular E (fun _ => True) o γ ∧ Target E I A B f) := by
  obtain ⟨γ,B,F,W,K,f,r,gβ,ba,gL,gU,gJ,g,_,inv,root⟩ := h.liftsStandard C tree act Z d row
  have hi := (h.originalRow C d row).1
  obtain ⟨b,_,_,_,k,s,a,le,_,_,ai,_⟩ := h.activeAt C tree act hi
  have bo := le.elim ((omegaOrder E C.H o C.ho).1 i hi b) (fun e => e.symm ▸ hi)
  obtain ⟨j,hj,nj⟩ := C.ho.1.2 i hi
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,rb,_⟩ := h.rows C tree act d b bo
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,rj,_⟩ := h.rows C tree act d j hj
  have step := h.nameData C tree act d hi nj ai row rb rj
  have emb := h.inverseEmbedding C small large ba (fun z => z k step.supplier.1) g inv
  refine ⟨γ,B,F,W,K,f,r,gβ,ba,gL,gU,gJ,emb,inv,?_⟩
  intro zi
  obtain ⟨lv,reg,tr,cl,ct⟩ := root zi
  exact ⟨lv,reg,tr,cl,emb,ct⟩

end Satisfaction

section Levels
omit h C tree act
open Codes.Grid
local notation "u1" x:max => some x
local notation "u2" x:max => some (some x)
local notation "u3" x:max => some (some (some x))
local notation "u4" x:max => some (some (some (some x)))
local notation "u5" x:max => some (some (some (some (some x))))
local notation "u6" x:max => some (some (some (some (some (some x)))))

private def levelRule {α : Type} (B L i U : α) : Form α :=
  Core.univ ((Core.mem none (u1 U)).iff (Core.mem none (u1 B) ⊓
    Core.exist (Core.exist (Core.mem (u1 none) (u3 i) ⊓
      (Core.eval (u3 L) (u1 none) none ⊓ Core.subset (u2 none) none)))))

private def levelF {α : Type} (B r A : α) : Form α :=
  Core.mem r B ⊓ (Core.mem A B ⊓ (Core.ordinal r ⊓
    Core.exist (Core.exist (Core.mem (u1 none) (u2 B) ⊓ (Core.mem none (u2 B) ⊓
      (Core.successor (u2 r) (u1 none) ⊓ (Core.functionGraph none (u1 none) ⊓
        (Core.eval none (u2 r) (u2 A) ⊓ Core.univ (Core.univ
          ((Core.eval (u2 none) (u1 none) none).imp
            (levelRule (u4 B) (u2 none) (u1 none) none)))))))))))

private theorem satOrd {α : Type} (s : α → M) (a : α) :
    Core.satisfies E (Core.ordinal a) s ↔ isOrdSet E (s a) := (ordinalRealize E s a).2.1

private theorem satGraph {α : Type} (s : α → M) (f d : α) :
    Core.satisfies E (Core.functionGraph f d) s ↔ graphOn E (s f) (s d) :=
  (graphFormulas E s f d d).2.2.1

private theorem levelReal {α : Type} (s : α → M) (B r A : α) :
    Core.satisfies E (levelF B r A) s ↔ Level E (fun x => E x (s B)) (s r) (s A) := by
  simp only [levelF,levelRule,Core.subset,Core.ball,sat_inf,memClause,satOrd,sat_ex,
    Compiler.sat_succ,satGraph,sat_eval,sat_all,sat_imp,sat_iff,Option.elim,Level]
  rfl

omit [Nonempty M] in
private theorem ruleAbs {S : Set M} (d : Down E S) (B L i U : S) :
    (∀ x : S, E x.val U.val ↔ E x.val B.val ∧
      ∃ j W : S, E j.val i.val ∧ graphValue (sub E S) L j W ∧ setIncl (sub E S) x W) ↔
    (∀ x, E x U.val ↔ E x B.val ∧
      ∃ j W, E j i.val ∧ graphValue E L.val j W ∧ setIncl E x W) := by
  have e (x : S) :
      (∃ j W : S, E j.val i.val ∧ graphValue (sub E S) L j W ∧ setIncl (sub E S) x W) ↔
      (∃ j W, E j i.val ∧ graphValue E L.val j W ∧ setIncl E x.val W) := by
    constructor
    · rintro ⟨j,W,ji,g,l⟩
      exact ⟨_,_,ji,(valueIff d L j W).mp g,(inclIff d x W).mp l⟩
    · rintro ⟨j,W,ji,g,l⟩
      obtain ⟨hj,hw⟩ := valueMem d (f := L) g
      exact ⟨⟨j,hj⟩,⟨W,hw⟩,ji,(valueIff d _ _ _).mpr g,(inclIff d _ _).mpr l⟩
  simp only [e]
  constructor
  · intro f x
    exact ⟨fun hx => (f ⟨x,d _ _ hx U.property⟩).mp hx,
      fun hx => (f ⟨x,d _ _ hx.1 B.property⟩).mpr hx⟩
  · exact fun f x => f x.val

private theorem levelAbs (Z : modelsZF E) {S : Set M} (d : Down E S) (B r A : S) :
    Level (sub E S) (fun x => E x.val B.val) r A ↔
      Level E (fun x => E x B.val) r.val A.val := by
  let : Nonempty S := ⟨B⟩
  constructor
  · rintro ⟨hr,hA,ord,m,L,hm,hL,n,g,v,rule⟩
    refine ⟨hr,hA,(Absolute.ordIff Z d r).mp ord,_,_,hm,hL,nextUp d n,
      (graphIff d L m).mp g,(valueIff d L r A).mp v,?_⟩
    intro i U w
    obtain ⟨hi,hu⟩ := valueMem d (f := L) w
    exact (ruleAbs d B L ⟨i,hi⟩ ⟨U,hu⟩).mp (rule _ _ ((valueIff d _ _ _).mpr w))
  · rintro ⟨hr,hA,ord,m,L,hm,hL,n,g,v,rule⟩
    let m' : S := ⟨m,d _ _ hm B.property⟩
    let L' : S := ⟨L,d _ _ hL B.property⟩
    refine ⟨hr,hA,(Absolute.ordIff Z d r).mpr ord,m',L',hm,hL,?_,
      (graphIff d L' m').mpr g,(valueIff d L' r A).mpr v,?_⟩
    · exact fun x => (n _).trans (or_congr Iff.rfl Subtype.val_inj)
    · exact fun i U w => (ruleAbs d B L' i U).mpr
        (rule _ _ ((valueIff d L' i U).mp w))

include h C in
theorem HullPart.level {A B r R X Y : M} (ab : graphValue E q B A)
    (rr : graphValue E q R r) (xy : graphValue E q Y X) :
    Level E (fun x => E x A) r X ↔ Level E (fun x => E x B) R Y := by
  obtain ⟨a,b⟩ := h.bounds ab
  obtain ⟨s,t'⟩ := h.bounds rr
  obtain ⟨x,y⟩ := h.bounds xy
  let : Nonempty (El T) := ⟨⟨A,a⟩⟩
  let : Nonempty (El v) := ⟨⟨B,b⟩⟩
  have tr := h.transfer C (levelF (0 : Fin 3) 1 2)
    ![⟨A,a⟩,⟨r,s⟩,⟨X,x⟩] ![⟨B,b⟩,⟨R,t'⟩,⟨Y,y⟩]
    (by intro i; fin_cases i; exact ab; exact rr; exact xy)
  change Core.satisfies _ _ _ ↔ Core.satisfies _ _ _ at tr
  simp only [levelReal] at tr
  exact (levelAbs C.H h.down ⟨A,a⟩ ⟨r,s⟩ ⟨X,x⟩).symm.trans
    (tr.trans (levelAbs C.H h.rankDown ⟨B,b⟩ ⟨R,t'⟩ ⟨Y,y⟩))

def CommonLevel (E : M → M → Prop) (A P r : M) :=
  ∃ X, Level E (fun x => E x A) r X ∧ Level E (fun x => E x P) r X

private def commonF {α : Type} (A P r : α) : Form α :=
  Core.exist (levelF (u1 A) (u1 r) none ⊓ levelF (u1 P) (u1 r) none)

private theorem commonReal {α : Type} (s : α → M) (A P r : α) :
    Core.satisfies E (commonF A P r) s ↔ CommonLevel E (s A) (s P) (s r) := by
  simp only [commonF,CommonLevel,sat_ex,sat_inf,levelReal,Option.elim]

private theorem commonAbs (Z : modelsZF E) {S : Set M} (d : Down E S) (A P r : S) :
    CommonLevel (sub E S) A P r ↔ CommonLevel E A.val P.val r.val := by
  constructor
  · rintro ⟨X,g,j⟩
    exact ⟨X.val,(levelAbs Z d _ _ _).mp g,(levelAbs Z d _ _ _).mp j⟩
  · rintro ⟨X,g,j⟩
    exact ⟨⟨X,d _ _ g.2.1 A.property⟩,(levelAbs Z d _ _ _).mpr g,(levelAbs Z d _ _ _).mpr j⟩

include h C in
theorem HullPart.common {A B P Q r R : M} (ab : graphValue E q B A)
    (pq : graphValue E q Q P) (rr : graphValue E q R r) :
    CommonLevel E A P r ↔ CommonLevel E B Q R := by
  obtain ⟨a,b⟩ := h.bounds ab
  obtain ⟨x,y⟩ := h.bounds pq
  obtain ⟨s,t'⟩ := h.bounds rr
  let : Nonempty (El T) := ⟨⟨A,a⟩⟩
  let : Nonempty (El v) := ⟨⟨B,b⟩⟩
  have tr := h.transfer C (commonF (0 : Fin 3) 1 2)
    ![⟨A,a⟩,⟨P,x⟩,⟨r,s⟩] ![⟨B,b⟩,⟨Q,y⟩,⟨R,t'⟩]
    (by intro i; fin_cases i; exact ab; exact pq; exact rr)
  change Core.satisfies _ _ _ ↔ Core.satisfies _ _ _ at tr
  simp only [commonReal] at tr
  exact (commonAbs C.H h.down ⟨A,a⟩ ⟨P,x⟩ ⟨r,s⟩).symm.trans
    (tr.trans (commonAbs C.H h.rankDown ⟨B,b⟩ ⟨Q,y⟩ ⟨R,t'⟩))

def SmallAgreement (E : M → M → Prop) (A P k : M) :=
  ∃ l X, isOrdSet E l ∧ E k l ∧ (∀ x, E x l → ∃ y, E y l ∧ E x y) ∧
    Level E (fun x => E x A) l X ∧ Level E (fun x => E x P) l X

private def smallF {α : Type} (A P k : α) : Form α :=
  Core.exist (Core.mem (some k) none ⊓
    (Core.ball none (Core.bex (some none) (Core.mem (some none) none)) ⊓
      commonF (some A) (some P) none))

private theorem smallReal (Z : modelsZF E) {S : Set M} [Nonempty S] (d : Down E S)
    {α : Type} (s : α → S) (A P k : α) :
    Core.satisfies (sub E S) (smallF A P k) s ↔
      SmallAgreement E (s A).val (s P).val (s k).val := by
  simp only [smallF,sat_ex,sat_inf,Core.ball,sat_all,sat_imp,sat_bex,memClause,
    commonReal,Option.elim]
  constructor
  · rintro ⟨l,kl,next,com⟩
    obtain ⟨X,g,j⟩ := (commonAbs Z d (s A) (s P) l).mp com
    refine ⟨_,_,g.2.2.1,kl,?_,g,j⟩
    intro x hx
    obtain ⟨y,hy,xy⟩ := next ⟨x,d _ _ hx l.property⟩ hx
    exact ⟨y.val,hy,xy⟩
  · rintro ⟨l,X,_,kl,next,g,j⟩
    have hl := d _ _ g.1 (s A).property
    refine ⟨⟨l,hl⟩,kl,?_,(commonAbs Z d _ _ _).mpr ⟨X,g,j⟩⟩
    intro x hx
    obtain ⟨y,hy,xy⟩ := next x.val hx
    exact ⟨⟨y,d _ _ hy hl⟩,hy,xy⟩

include h C in
theorem HullPart.small {A B P Q k K : M} (ab : graphValue E q B A)
    (pq : graphValue E q Q P) (kk : graphValue E q K k) :
    SmallAgreement E A P k ↔ SmallAgreement E B Q K := by
  obtain ⟨a,b⟩ := h.bounds ab
  obtain ⟨x,y⟩ := h.bounds pq
  obtain ⟨s,t'⟩ := h.bounds kk
  let : Nonempty ↥{z | E z T} := ⟨⟨A,a⟩⟩
  let : Nonempty ↥{z | E z v} := ⟨⟨B,b⟩⟩
  have tr := h.transfer C (smallF (0 : Fin 3) 1 2)
    ![⟨A,a⟩,⟨P,x⟩,⟨k,s⟩] ![⟨B,b⟩,⟨Q,y⟩,⟨K,t'⟩]
    (by intro i; fin_cases i; exact ab; exact pq; exact kk)
  exact (smallReal C.H h.down ![⟨A,a⟩,⟨P,x⟩,⟨k,s⟩] 0 1 2).symm.trans
    (tr.trans (smallReal C.H h.rankDown ![⟨B,b⟩,⟨Q,y⟩,⟨K,t'⟩] 0 1 2))

end Levels

section ReflectionAt
omit h C tree act
open Codes.Grid

/- The anti-collapse transfers formulas inside each corresponding pair of sets. -/
include h C in
theorem HullPart.insideTransfer {A B : M} (ab : graphValue E q B A)
    {α : Type} [Finite α] (φ : Form α) (s : α → El A) (w : α → El B)
    (maps : ∀ i, graphValue E q (w i).val (s i).val) :
    Core.truth (Rel A) φ s ↔ Core.truth (Rel B) φ w := by
  classical
  obtain ⟨_,f,_,inv,_⟩ := inverseRestriction C.H h ab
  let := Fintype.ofFinite α
  let l := Fintype.equivFin α
  have ag := h.restrictInstances C ab inv _ (Formula.relabel l φ) (s ∘ l.symm) (w ∘ l.symm)
    (fun i => (inv _ _).mpr ⟨(s _).property,maps _⟩)
  let _ := Core.interpret (Rel A)
  let _ := Core.interpret (Rel B)
  unfold Core.truth at ag ⊢
  rw [Formula.realize_relabel,Formula.realize_relabel] at ag
  simpa only [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] using ag

private def regF {α : Type} (a : α) : Form α :=
  Core.initialOrdinal a ⊓ Core.ball a (Core.univ
    ((seqForm (some (some a)) (some none) none).imp
      (Core.bex (some (some a)) (seqForm none (some (some none)) (some none)))))

private theorem initialReal {α : Type} (s : α → M) (a : α) :
    Core.satisfies E (Core.initialOrdinal a) s ↔ isInitial E (s a) :=
  (sizeRealize E s a a).2.2.1

private theorem regReal {α : Type} (s : α → M) (a : α) :
    Core.satisfies E (regF a) s ↔ isInitial E (s a) ∧
      ∀ d, E d (s a) → ∀ f, Into E f d (s a) → ∃ b, E b (s a) ∧ Into E f d b := by
  simp only [regF,sat_inf,initialReal,Core.ball,sat_all,sat_imp,memClause,sat_bex,
    seqSpec,Option.elim]
  rfl

private theorem regInside (Z : modelsZF E) {U a : M} (tr : Core.transSet E U)
    (ha : E a U) (oa : E o a) :
    Core.truth (Rel U) (regF (0 : Fin 1)) (fun _ => ⟨a,ha⟩) ↔
    Regular E (fun x => E x U) o a := by
  let : Nonempty (El U) := ⟨⟨a,ha⟩⟩
  let : Nonempty ↥{x | E x U} := ⟨⟨a,ha⟩⟩
  have d : Down E {x | E x U} := fun x y xy hy => tr _ hy _ xy
  let u : El U := ⟨a,ha⟩
  change Core.satisfies (Rel U) (regF (0 : Fin 1)) (fun _ => u) ↔ _
  rw [regReal]
  constructor
  · rintro ⟨init,lim⟩
    refine ⟨ha,(Absolute.ordIff Z d u).mp init.1,oa,⟨ha,init⟩,?_⟩
    intro i f ia hf g
    let j : El U := ⟨i,tr _ ha _ ia⟩
    let F : El U := ⟨f,hf⟩
    obtain ⟨b,hb,w⟩ := lim j ia F ((finiteIff d u j F).mpr g)
    exact ⟨b.val,hb,(finiteIff d _ _ _).mp w⟩
  · rintro ⟨_,_,_,⟨_,init⟩,lim⟩
    refine ⟨init,?_⟩
    intro j ja F g
    obtain ⟨b,hb,w⟩ := lim _ _ ja F.property ((finiteIff d u j F).mp g)
    exact ⟨⟨b,tr _ ha _ hb⟩,hb,(finiteIff d _ _ _).mpr w⟩

include h C in
theorem HullPart.regular {U W δ d : M} (uw : graphValue E q W U)
    (cut : graphValue E q δ d) (tr : Core.transSet E W)
    (reg : Regular E (fun x => E x W) o δ) : Regular E (fun x => E x U) o d := by
  have du := (h.mem cut uw).mpr reg.1
  have od := (h.mem h.fixed.1 cut).mpr reg.2.2.1
  exact (regInside C.H (h.transitiveImage uw tr) du od).mp
    ((h.insideTransfer C uw (regF (0 : Fin 1)) (fun _ => ⟨d,du⟩)
      (fun _ => ⟨δ,reg.1⟩) (fun _ => cut)).mpr
        ((regInside C.H tr reg.1 reg.2.2.1).mpr reg))

end ReflectionAt

section Fragments
omit tree act

theorem HullPart.fragment {A B k K : M} {S : M → Prop} (ab : graphValue E q B A)
    (kk : graphValue E q K k) (fr : Fragment E S B K) :
    Fragment E (fun x => E x A) A k := by
  obtain ⟨tr,_,_,hk,inst,sep⟩ := fr
  have ka := (h.mem kk ab).mpr hk
  refine ⟨h.transitiveImage ab tr,fun _ _ _ x _ => x,fun _ _ _ _ _ e _ => e,ka,?_⟩
  let : Nonempty (El A) := ⟨⟨k,ka⟩⟩
  let : Nonempty (El B) := ⟨⟨K,hk⟩⟩
  obtain ⟨_,f,g,inv,_⟩ := inverseRestriction C.H h ab
  choose j vj uj using fun x : El A =>
    show ∃ y, graphValue E f x.val y ∧ ∀ z, graphValue E f x.val z → z = y from
      g.1.1.2 _ x.property
  let i : El A → El B := fun x => ⟨j x,g.2 _ _ (vj x)⟩
  have el : SetTheory.elementary (Rel A) (Rel B) i :=
    fun φ s => h.insideTransfer C ab φ s (i ∘ s) (fun a => ((inv _ _).mp (vj (s a))).2)
  have eq : i ⟨k,ka⟩ = ⟨K,hk⟩ := Subtype.ext (uj _ _ ((inv _ _).mpr ⟨ka,kk⟩)).symm
  refine ⟨CopyCut.reflectInstances el ⟨k,ka⟩ (by rw [eq]; exact inst),?_⟩
  intro n φ
  exact (h.insideTransfer C ab (Core.separation φ) default default (by intro i; cases i)).mpr
    (sep n φ)

omit h C
open Codes.Grid
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "u1" x:max => some x
local notation "u2" x:max => some (some x)
local notation "u3" x:max => some (some (some x))
local notation "u4" x:max => some (some (some (some x)))

private def minimalF {α : Type} (a e : α) : Form α :=
  Core.univ ((Core.subset v0 (u1 a)).imp
    ((Core.exist (Core.mem v0 v1)).imp
      (Core.bex v0 (Core.ball v1 (Core.eval (u3 e) v0 v1).not))))

private def extF {α : Type} (a e : α) : Form α :=
  Core.ball a (Core.ball (u1 a) ((Core.ball (u2 a)
    ((Core.eval (u3 e) v0 v2).iff (Core.eval (u3 e) v0 v1))).imp (Core.eq v1 v0)))

private def equationF {α : Type} (a e f : α) : Form α :=
  Core.univ (Core.univ ((Core.eval (u2 f) v1 v0).imp (Core.univ
    ((Core.mem v0 v1).iff (Core.bex (u3 a)
      (Core.eval (u4 e) v0 v3 ⊓ Core.eval (u4 f) v0 v1))))))

private def isoF {α : Type} (a e B f : α) : Form α :=
  Core.functionGraph f a ⊓
    (Core.membershipTransitive B ⊓
      (Core.univ ((Core.mem v0 (u1 B)).iff (Core.exist (Core.eval (u2 f) v0 v1))) ⊓
        (Core.univ (Core.univ (Core.univ ((Core.eval (u3 f) v2 v0).imp
          ((Core.eval (u3 f) v1 v0).imp (Core.eq v2 v1))))) ⊓
         Core.univ (Core.univ (Core.univ (Core.univ ((Core.eval (u4 f) v3 v1).imp
          ((Core.eval (u4 f) v2 v0).imp ((Core.eval (u4 e) v3 v2).iff (Core.mem v1 v0))))))))))

private def roomF {α : Type} (a : α) : Form α :=
  Core.univ ((minimalF (u1 a) v0).imp ((extF (u1 a) v0).imp
    (Core.exist (Core.exist (isoF (u3 a) v2 v1 v0 ⊓ equationF (u3 a) v2 v0)))))

private theorem isoReal {α : Type} (s : α → M) (a e B f : α) :
    Core.satisfies E (isoF a e B f) s ↔ Core.Collapse.setIso E (s a) (s e) (s B) (s f) := by
  simp only [isoF,sat_inf,satGraph,Core.membershipTransitive,Core.subset,Core.ball,sat_all,
    sat_imp,sat_iff,sat_ex,memClause,sat_eval,sat_eq,Option.elim]
  constructor
  · rintro ⟨g,tr,r,i,m⟩
    exact ⟨g,tr,fun x y v => (g.1.1 x).mpr ⟨y,v⟩,g.1.2,r,i,m⟩
  · rintro ⟨g,tr,_,_,r,i,m⟩
    exact ⟨g,tr,r,i,m⟩

private theorem roomReal {α : Type} (s : α → M) (a : α) :
    Core.satisfies E (roomF a) s ↔
    ∀ e, Core.Recursion.minimalProperty E (s a) e →
      Core.Collapse.extensional (fun x => E x (s a)) (graphValue E e) →
      ∃ T f, Core.Collapse.setIso E (s a) e T f ∧
        Core.Collapse.equation E (fun x => E x (s a)) (graphValue E e) (graphValue E f) := by
  simp only [roomF,minimalF,extF,equationF,sat_inf,isoReal,Core.subset,Core.ball,sat_all,
    sat_imp,sat_iff,sat_ex,sat_bex,sat_not,memClause,sat_eval,sat_eq,Option.elim]
  rfl

include h C in
theorem HullPart.room {A B r R : M} (ab : graphValue E q B A)
    (rr : graphValue E q R r) (room : CollapseRoom E B R) : CollapseRoom E A r := by
  obtain ⟨rb,m⟩ := room
  have ra := (h.mem rr ab).mpr rb
  let : Nonempty (El A) := ⟨⟨r,ra⟩⟩
  let : Nonempty (El B) := ⟨⟨R,rb⟩⟩
  let s : Fin 1 → El A := fun _ => ⟨r,ra⟩
  let w : Fin 1 → El B := fun _ => ⟨R,rb⟩
  exact ⟨ra,(roomReal (E := Rel A) s 0).mp
    ((h.insideTransfer C ab (roomF 0) s w (fun _ => rr)).mpr
      ((roomReal (E := Rel B) w 0).mpr m))⟩

end Fragments
section InitialSegments
omit h C tree act
open Codes.Grid
open private restrOn from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

structure HierarchyGraph (E : M → M → Prop) (A r X d F : M) : Prop where
  ord : isOrdSet E r
  next : Next E r d
  graph : graphOn E F d
  top : graphValue E F r X
  rule : ∀ i U, graphValue E F i U → ∀ x, E x U ↔
    E x A ∧ ∃ j W, E j i ∧ graphValue E F j W ∧ setIncl E x W

variable {A B r s X Y d e F L : M}

omit [Nonempty M] in
theorem HierarchyGraph.below (a : HierarchyGraph E A r X d F)
    {i U : M} (v : graphValue E F i U) : setIncl E U X := by
  rcases (a.next i).mp ((a.graph.1.1 i).mpr ⟨_,v⟩) with ir|eq
  · intro x hx
    obtain ⟨xa,j,W,ji,w,l⟩ := (a.rule i U v x).mp hx
    exact (a.rule _ _ a.top _).mpr ⟨xa,j,W,a.ord.1 i ir j ji,w,l⟩
  · subst i
    obtain rfl := (a.graph.1.2 _ ((a.next _).mpr (.inr rfl))).unique v a.top
    exact fun _ => id

private def mismatchF : Form (Option (Fin 2)) :=
  Core.exist (Core.exist (Core.eval (some (some (some 0))) (some (some none)) (some none) ⊓
    (Core.eval (some (some (some 1))) (some (some none)) none ⊓
      (Core.eq (some none) none).not)))

theorem HierarchyGraph.compare (Z : modelsZF E)
    (a : HierarchyGraph E A r X d F) (b : HierarchyGraph E B s Y e L)
    (xb : setIncl E X B) (ya : setIncl E Y A)
    {i U V : M} (v : graphValue E F i U) (w : graphValue E L i V) : U = V := by
  obtain ⟨bad,spec,_⟩ := exactSubset E Z mismatchF ![F,L] d
  have test (i) : E i bad ↔ E i d ∧
      ∃ x y, graphValue E F i x ∧ graphValue E L i y ∧ x ≠ y := by
    simp only [spec,mismatchF,sat_ex,sat_inf,sat_eval,sat_not,sat_eq,Option.elim]
    rfl
  by_contra diff
  obtain ⟨j,hj,min⟩ := (foundationSemantics E).mp (Z _ (by simp [Core.ZF])) bad
    ⟨i,(test i).mpr ⟨(a.graph.1.1 i).mpr ⟨_,v⟩,U,V,v,w,diff⟩⟩
  obtain ⟨jd,P,Q,pv,qv,ne⟩ := (test j).mp hj
  have je := (b.graph.1.1 j).mpr ⟨_,qv⟩
  have sub {D R : M} (n : Next E R D) (ord : isOrdSet E R) (h : E j D) :
      setIncl E j D := by
    intro m mj
    apply (n m).mpr
    exact .inl (((n j).mp h).elim (fun jr => ord.1 j jr m mj) (fun eq => eq ▸ mj))
  have agree (m) (mj : E m j) (W) : graphValue E F m W ↔ graphValue E L m W := by
    have md := sub a.next a.ord jd m mj
    have me := sub b.next b.ord je m mj
    obtain ⟨x,hx,ux⟩ := a.graph.1.2 _ md
    obtain ⟨y,hy,uy⟩ := b.graph.1.2 _ me
    have eq : x = y := by
      by_contra bad'
      exact min m mj ((test m).mpr ⟨md,x,y,hx,hy,bad'⟩)
    subst y
    exact ⟨fun g => (ux W g).symm ▸ hy, fun g => (uy W g).symm ▸ hx⟩
  apply ne
  apply (extensionalitySemantics E).mp (Z _ (by simp [Core.ZF]))
  intro z
  constructor
  · intro hz
    obtain ⟨_,m,W,mj,g,l⟩ := (a.rule _ _ pv z).mp hz
    exact (b.rule _ _ qv z).mpr ⟨xb _ (a.below pv _ hz),m,W,mj,(agree _ mj _).mp g,l⟩
  · intro hz
    obtain ⟨_,m,W,mj,g,l⟩ := (b.rule _ _ qv z).mp hz
    exact (a.rule _ _ pv z).mpr ⟨ya _ (b.below qv _ hz),m,W,mj,(agree _ mj _).mpr g,l⟩

omit [Nonempty M] in
private theorem restrictIn {k : M} (fr : Fragment E (fun x => E x A) A k)
    (ord : isOrdSet E s) (sa : E s A) (rs : E r s) (fa : E F A) :
    ∃ d L, E d A ∧ E L A ∧ Next E r d ∧ isRestriction E F d L := by
  obtain ⟨tr,_,_,hk,_,sep⟩ := fr
  let : Nonempty (El A) := ⟨⟨k,hk⟩⟩
  have down : Down E {x | E x A} := fun x y xy hy => tr _ hy _ xy
  let R : El A := ⟨r,tr _ sa _ rs⟩
  let S : El A := ⟨s,sa⟩
  let G : El A := ⟨F,fa⟩
  let φ : Form (Option (Fin 1)) := Core.mem none (some 0) ⊔ Core.eq none (some 0)
  obtain ⟨b,hb⟩ := (separationSemantics _ φ).mp (sep _ φ) S ![R]
  have bs (x : El A) : E x.val b.val ↔ E x.val s ∧ (E x.val r ∨ x.val = r) := by
    simpa only [φ,sat_or,memClause,sat_eq,Option.elim,Subtype.ext_iff] using! hb x
  let ψ : Form (Option (Fin 1)) := Core.bex (some 0)
    (Core.exist (Core.pair (some none) none (some (some none))))
  obtain ⟨l,hl⟩ := (separationSemantics _ ψ).mp (sep _ ψ) G ![b]
  have res : isRestriction (Rel A) G b l := by
    intro z
    simpa only [ψ,sat_bex,sat_ex,sat_pair,Option.elim] using! hl z
  refine ⟨b.val,l.val,b.property,l.property,?_,restrictionUp down res⟩
  intro x
  constructor
  · exact fun hx => ((bs ⟨x,tr _ b.property x hx⟩).mp hx).2
  · intro hx
    have xs := hx.elim (ord.1 _ rs x) (fun eq => eq.symm ▸ rs)
    exact (bs ⟨x,tr _ sa x xs⟩).mpr ⟨xs,hx⟩


theorem lowerLevel (Z : modelsZF E) {k : M} (fr : Fragment E (fun x => E x A) A k)
    (rs : E r s) (level : Level E (fun x => E x A) s Y) :
    ∃ X, Level E (fun x => E x A) r X := by
  obtain ⟨sa,_,ord,d,F,_,fa,n,g,_,rule⟩ := level
  obtain ⟨e,L,ea,la,ne,res⟩ := restrictIn fr ord sa rs fa
  have sub (i) (hi : E i e) : E i d := (n _).mpr (.inl
    (((ne _).mp hi).elim (ord.1 _ rs i) (fun eq => eq.symm ▸ rs)))
  have gl := restrOn Z g sub res
  have val (i U) (ie : E i e) : graphValue E L i U ↔ graphValue E F i U := by
    constructor
    · rintro ⟨z,hz,kz⟩
      exact ⟨z,((res z).mp hz).1,kz⟩
    · rintro ⟨z,hz,kz⟩
      exact ⟨z,(res z).mpr ⟨hz,i,ie,U,kz⟩,kz⟩
  obtain ⟨X,v,_⟩ := gl.1.2 r ((ne _).mpr (.inr rfl))
  have down : Down E {x | E x A} := fun _ _ l m => fr.1 _ m _ l
  have ordr := ordMember ord rs
  refine ⟨X,fr.1 _ sa _ rs,(valueMem down (f := ⟨L,la⟩) v).2,ordr,e,L,ea,la,ne,gl,v,?_⟩
  intro i U w x
  have ie := (gl.1.1 _).mpr ⟨_,w⟩
  rw [rule _ _ ((val _ _ ie).mp w)]
  apply and_congr_right'
  apply exists_congr
  intro j
  apply exists_congr
  intro W
  apply and_congr_right
  intro ji
  have jr : E j r := ((ne i).mp ie).elim (fun ir => ordr.1 _ ir _ ji) (fun e => e ▸ ji)
  exact and_congr (val _ _ ((ne j).mpr (.inl jr))).symm Iff.rfl

theorem commonLower (Z : modelsZF E) {k : M}
    (fr : Fragment E (fun x => E x B) B k)
    (rs : E r s) (common : CommonLevel E A B s)
    (level : Level E (fun x => E x A) r X) :
    Level E (fun x => E x B) r X := by
  obtain ⟨Y,left,right⟩ := common
  obtain ⟨W,hw⟩ := lowerLevel Z fr rs right
  suffices X = W by rwa [this]
  obtain ⟨_,_,or',d,F,_,_,nd,gf,vx,rf⟩ := level
  obtain ⟨_,_,_,e,L,_,_,ne,gl,vw,rl⟩ := hw
  obtain ⟨_,_,os,m,P,_,_,nm,gp,vy,rp⟩ := left
  obtain ⟨_,_,_,n,Q,_,_,nn,gq,vz,rq⟩ := right
  have a : HierarchyGraph E A r X d F := ⟨or',nd,gf,vx,rf⟩
  have b : HierarchyGraph E B r W e L := ⟨or',ne,gl,vw,rl⟩
  have c : HierarchyGraph E A s Y m P := ⟨os,nm,gp,vy,rp⟩
  have z : HierarchyGraph E B s Y n Q := ⟨os,nn,gq,vz,rq⟩
  have ya : setIncl E Y A := fun x hx => ((rp _ _ vy x).mp hx).1
  have yb : setIncl E Y B := fun x hx => ((rq _ _ vz x).mp hx).1
  obtain ⟨U,vu,_⟩ := gp.1.2 r ((nm r).mpr (.inl rs))
  obtain ⟨V,vv,_⟩ := gq.1.2 r ((nn r).mpr (.inl rs))
  exact (a.compare Z c (fun x hx => ((rf _ _ vx x).mp hx).1) ya vx vu).trans
    ((c.compare Z z yb ya vu vv).trans
      (z.compare Z b yb (fun x hx => ((rl _ _ vw x).mp hx).1) vv vw))

end InitialSegments

structure CutData (E : M → M → Prop) (o k r g A P δ Q L U J : M) : Prop
    extends NameData E k r g A P δ L U J where
  supply : Fragment E (fun x => E x A) A k
  parentFragment : Fragment E (fun x => E x P) P k
  room : CollapseRoom E A r
  small : SmallAgreement E A P k
  cut : E δ U ∧ E r δ ∧ Regular E (fun x => E x U) o δ ∧ Level E (fun x => E x U) δ Q
  common : CommonLevel E A Q r

theorem HullPart.cutData (d : Diagram E o t D)
    {i j b k r g β A L U J γ P F W K δ Q R X N : M}
    (hi : E i o) (nj : Next E i j) (ai : Active E u i b k r g)
    (ri : Row E G i β A L U J) (rb : Row E G b γ P F W K) (rj : Row E G j δ Q R X N) :
    CutData E o k r g A P δ Q L U J := by
  have nm := h.nameData C tree act d hi nj ai ri rb rj
  have ug := (h.graph C h.images.1).mpr tree.2.1
  obtain ⟨b',k',r',g',_,_,_,_,a,_,ai',qk,qr,qg⟩ := h.activeAt C tree act hi
  obtain ⟨rfl,rfl,rfl,rfl⟩ := activeUnique C.H ug hi ai' ai
  obtain ⟨_,_,_,_,_,_,irow,_,qa,ql,qu,qj⟩ := h.originalRow C d ri
  obtain ⟨_,_,_,_,_,_,brow,_,qp,_⟩ := h.originalRow C d rb
  obtain ⟨_,_,_,_,_,_,jrow,qd,qq,_⟩ := h.originalRow C d rj
  have step := d.steps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi nj a irow brow jrow
  refine ⟨nm,h.fragment C qa qk step.supplier,h.fragment C qp qk step.parent,
    h.room C qa qr step.collapses,(h.small C qa qp qk).mpr step.shared,
    ⟨nm.strict.1,nm.strict.2,h.regular C qu qd ?_ step.strict.2.2.1,
      (h.level C qu qd qq).mpr step.strict.2.2.2⟩,(h.common C qa qq qr).mpr step.common⟩
  intro x hx y hy
  obtain ⟨f,z,n⟩ := (step.range _).mp hx
  obtain ⟨_,_,_,_,_,_,tests⟩ := step.quotient
  exact (step.range _).mpr ((tests _ _ _ n).2 _ hy)

section Agreement
open private indBy from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
omit h C tree act
open Codes.Grid

private def ModelAt (E : M → M → Prop) (G i A : M) :=
  ∃ x y z β, graphValue E G i x ∧ kuratowski E β y x ∧ kuratowski E A z y

local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "u4" x:max => some (some (some (some x)))

private def modelAtF {α : Type} (G i A : α) : Form α :=
  Core.exist (Core.exist (Core.exist (Core.exist
    (Core.eval (u4 G) (u4 i) v3 ⊓ (Core.pair v0 v2 v3 ⊓ Core.pair (u4 A) v1 v2)))))

private theorem modelAtReal {α : Type} (s : α → M) (G i A : α) :
    Core.satisfies E (modelAtF G i A) s ↔ ModelAt E (s G) (s i) (s A) := by
  simp only [modelAtF,ModelAt,sat_ex,sat_inf,sat_eval,sat_pair,Option.elim]

omit [Nonempty M] in
private theorem atRow {i β A L U J : M} (r : Row E G i β A L U J) : ModelAt E G i A := by
  obtain ⟨x,y,z,_,g,a,b,_⟩ := r
  exact ⟨x,y,z,β,g,a,b⟩

private theorem modelUnique (Z : modelsZF E) (graph : graphOn E G o)
    {i A B : M} (a : ModelAt E G i A) (b : ModelAt E G i B) : A = B := by
  obtain ⟨x,y,z,β,g,k,l⟩ := a
  obtain ⟨X,Y,W,γ,f,m,n⟩ := b
  have eq := (graph.1.2 i ((graph.1.1 i).mpr ⟨_,g⟩)).unique g f
  have ey := ((pairEquality E Z _ _ _ _ _ _ k m).mp eq).2
  exact ((pairEquality E Z _ _ _ _ _ _ l n).mp ey).1

include h C tree act

private theorem stageFacts (d : Diagram E o t D) {i A : M} (hi : E i o) (r : ModelAt E G i A) :
    ∃ k, Fragment E (fun x => E x A) A k := by
  obtain ⟨b,_,_,_,k,s,g,le,_,_,ai,_⟩ := h.activeAt C tree act hi
  have bo := le.elim ((omegaOrder E C.H o C.ho).1 i hi b) (fun e => e.symm ▸ hi)
  obtain ⟨j,hj,nj⟩ := C.ho.1.2 i hi
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,ri,_⟩ := h.rows C tree act d i hi
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,rb,_⟩ := h.rows C tree act d b bo
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,rj,_⟩ := h.rows C tree act d j hj
  obtain rfl := modelUnique C.H ((h.graph C h.images.2).mpr d.graph) r (atRow ri)
  exact ⟨k,(h.cutData C tree act d hi nj ai ri rb rj).supply⟩

private theorem commonAtNext (d : Diagram E o t D) {i j b k r g A B : M} (hi : E i o)
    (hj : E j o) (nj : Next E i j) (ai : Active E u i b k r g)
    (a : ModelAt E G i A) (z : ModelAt E G j B) : CommonLevel E A B r := by
  obtain ⟨b',_,_,_,_,_,_,le,_,_,ai',_⟩ := h.activeAt C tree act hi
  obtain ⟨rfl,_⟩ := activeUnique C.H ((h.graph C h.images.1).mpr tree.2.1) hi ai' ai
  have bo := le.elim ((omegaOrder E C.H o C.ho).1 i hi b') (fun e => e.symm ▸ hi)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,ri,_⟩ := h.rows C tree act d i hi
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,rb,_⟩ := h.rows C tree act d b' bo
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,rj,_⟩ := h.rows C tree act d j hj
  have gg := (h.graph C h.images.2).mpr d.graph
  obtain rfl := modelUnique C.H gg a (atRow ri)
  obtain rfl := modelUnique C.H gg z (atRow rj)
  exact (h.cutData C tree act d hi nj ai ri rb rj).common

theorem HullPart.earlier (d : Diagram E o t D)
    {i j b k r g a l s f β A L U J γ B F W K : M}
    (hj : E j o) (ij : E i j) (ai : Active E u i b k r g) (aj : Active E u j a l s f)
    (ri : Row E G i β A L U J) (rj : Row E G j γ B F W K) :
    E r s ∧ E r B ∧ CommonLevel E A B r := by
  have gg := (h.graph C h.images.2).mpr d.graph
  let prop (m) := E i m → ∃ X, ModelAt E G m X ∧ CommonLevel E A X r
  let φ : Form (Option (Fin 4)) := (Core.mem (some 0) none).imp
    (Core.exist (modelAtF (some (some 1)) (some none) none ⊓
      commonF (some (some 2)) none (some (some 3))))
  have sp (m) : Core.satisfies E φ (fun j => j.elim m ![i,G,A,r]) ↔ prop m := by
    simp only [φ,prop,sat_imp,sat_ex,sat_inf,memClause,modelAtReal,commonReal,Option.elim]
    rfl
  have all : ∀ m, E m o → prop m := by
    apply indBy C.H C.ho prop φ _ sp
    · exact fun z hz iz => (hz _ iz).elim
    intro m n hm next ih hin
    obtain ⟨v',hv,nv⟩ := C.ho.1.2 _ hm
    have hn : E n o := by
      have eq := (extensionalitySemantics E).mp (C.H _ (by simp [Core.ZF])) v' n
        (fun x => (nv x).trans (next x).symm)
      exact eq ▸ hv
    obtain ⟨_,_,_,_,_,Y,_,_,_,_,_,rn,_⟩ := h.rows C tree act d n hn
    refine ⟨Y,atRow rn,?_⟩
    rcases (next i).mp hin with im|eq
    · obtain ⟨X,atX,Z,levelA,levelX⟩ := ih im
      obtain ⟨_,_,_,_,_,_,_,_,_,_,am,_⟩ := h.activeAt C tree act hm
      obtain ⟨_,fr⟩ := stageFacts h C tree act d hn (atRow rn)
      have common := commonAtNext h C tree act d hm hn next am atX (atRow rn)
      exact ⟨Z,levelA,commonLower C.H fr (h.increasing C tree act hm im ai am) common levelX⟩
    · subst m
      exact commonAtNext h C tree act d hm hn next ai (atRow ri) (atRow rn)
  obtain ⟨X,x,common⟩ := all _ hj ij
  obtain rfl := modelUnique C.H gg x (atRow rj)
  exact ⟨h.increasing C tree act hj ij ai aj,common.choose_spec.2.1,common⟩

end Agreement

section Margins
omit h C tree act
open Codes.Grid

omit [Nonempty M] in
theorem boundTrans {v : M} (bv : Bound E v) : Core.transSet E v := by
  obtain ⟨a,_,_,ord,_,_,_,_,top,rule⟩ := bv
  intro x hx y hy
  obtain ⟨j,U,ja,g,l⟩ := (rule _ _ top x).mp hx
  obtain ⟨i,W,ij,w,s⟩ := (rule _ _ g y).mp (l y hy)
  exact (rule _ _ top y).mpr ⟨i,W,ord.1 _ ja _ ij,w,s⟩

include tree act in
theorem activeDomainDown (Z : modelsZF E) {i : M} (hi : E i o) :
    Down E {x | Domain E o t i x} := by
  intro x y xy hy
  obtain ⟨node,v,D,U,T,computation,g,yt⟩ := hy
  refine ⟨node,v,D,U,T,computation,g,?_⟩
  obtain ⟨bv,⟨d,nd,gd⟩,_,root,steps⟩ := computation
  have tv := boundTrans bv
  have single := gd.1.2 i ((nd _).mpr (.inr rfl))
  rcases ((omegaOrder E Z o tree.1).2 i hi).2.2.1 with zero|⟨j,hj,nj⟩
  · obtain rfl := single.unique g (root _ zero)
    exact tv _ yt _ xy
  obtain ⟨n,Q,L,nn,vq,_,step⟩ := steps j ((nj _).mpr (.inr rfl))
  have eq := (extensionalitySemantics E).mp (Z _ (by simp [Core.ZF])) n i
    (fun z => (nn z).trans (nj z).symm)
  subst n
  obtain rfl := single.unique vq g
  obtain ⟨_,_,_,_,a⟩ := act j hj
  rcases step with ⟨pad,_⟩|⟨_,_,_,_,_,_,_,_,_,_,_,col,ran⟩
  · exact (noPad tree.2.1 hj a pad).elim
  obtain ⟨yv,f,b,name⟩ := (ran y).mp yt
  obtain ⟨_,_,_,_,_,_,test⟩ := col
  exact (ran x).mpr ⟨tv _ yv _ xy,(test _ _ _ name).2 _ xy⟩

theorem ordinalsInLevel (Z : modelsZF E) {S : Set M} (down : Down E S)
    {β B : M} (lv : Level E S β B) : setIncl E β B := by
  obtain ⟨bs,_,ord,d,F,_,_,n,g,top,rule⟩ := lv
  let φ : Form (Option (Fin 1)) :=
    (Core.exist (Core.eval (some (some 0)) (some none) none ⊓
      Core.subset (some none) none)).not
  obtain ⟨bad,sp,_⟩ := exactSubset E Z φ ![F] β
  have test (i) : E i bad ↔ E i β ∧ ¬ ∃ X, graphValue E F i X ∧ setIncl E i X := by
    simp only [sp,φ,sat_ex,sat_not,sat_inf,sat_eval,Core.subset,Core.ball,sat_all,sat_imp,
      memClause,setIncl,Option.elim]
    rfl
  intro i hi
  apply (rule _ _ top _).mpr
  refine ⟨down _ _ hi bs,?_⟩
  suffices ∃ X, graphValue E F i X ∧ setIncl E i X by
    obtain ⟨X,w,s⟩ := this
    exact ⟨i,X,hi,w,s⟩
  by_contra fail
  obtain ⟨j,hj,min⟩ := (foundationSemantics E).mp (Z _ (by simp [Core.ZF])) bad
    ⟨i,(test _).mpr ⟨hi,fail⟩⟩
  obtain ⟨jb,no⟩ := (test _).mp hj
  obtain ⟨Y,vy,_⟩ := g.1.2 j ((n _).mpr (.inl jb))
  apply no
  refine ⟨Y,vy,?_⟩
  intro k kj
  have kb := ord.1 _ jb _ kj
  obtain ⟨U,vu,l⟩ := Classical.byContradiction fun neg =>
    min k kj ((test _).mpr ⟨kb,neg⟩)
  exact (rule _ _ vy k).mpr ⟨down _ _ kb bs,k,U,kj,vu,l⟩

omit [Nonempty M] in
private theorem sizeAbs {S : Set M} (down : Down E S) (a b : S) :
    sameSize (sub E S) a b ↔ ∃ f, f ∈ S ∧ graphOn E f a.val ∧ isRange E f b.val ∧
      ∀ x y z, graphValue E f x z → graphValue E f y z → x = y := by
  constructor
  · rintro ⟨f,g,r,inj⟩
    refine ⟨f.val,f.property,(graphIff down _ _).mp g,?_,?_⟩
    · intro y
      constructor
      · intro yb
        let Y : S := ⟨y,down _ _ yb b.property⟩
        obtain ⟨x,v⟩ := (r Y).mp yb
        exact ⟨_,(valueIff down f x Y).mp v⟩
      · rintro ⟨x,v⟩
        obtain ⟨xs,ys⟩ := valueMem down (f := f) v
        exact (r ⟨y,ys⟩).mpr ⟨⟨x,xs⟩,(valueIff down _ _ _).mpr v⟩
    · intro x y z v w
      obtain ⟨xs,zs⟩ := valueMem down (f := f) v
      have ys := (valueMem down (f := f) w).1
      exact congrArg Subtype.val (inj ⟨x,xs⟩ ⟨y,ys⟩ ⟨z,zs⟩
        ((valueIff down _ _ _).mpr v) ((valueIff down _ _ _).mpr w))
  · rintro ⟨f,hf,g,r,inj⟩
    let F : S := ⟨f,hf⟩
    refine ⟨F,(graphIff down _ _).mpr g,?_,fun x y z v w =>
      Subtype.ext (inj _ _ _ ((valueIff down _ _ _).mp v) ((valueIff down _ _ _).mp w))⟩
    intro y
    constructor
    · intro yb
      obtain ⟨x,v⟩ := (r y.val).mp yb
      exact ⟨⟨x,(valueMem down (f := F) v).1⟩,(valueIff down _ _ _).mpr v⟩
    · rintro ⟨x,v⟩
      exact (r _).mpr ⟨_,(valueIff down F x y).mp v⟩

private theorem initialAbs (Z : modelsZF E) {S : Set M} (down : Down E S)
    {B k : M} (bs : ∀ x, E x B → x ∈ S) (fr : Fragment E S B k) (x : El B) :
    isInitial (Rel B) x ↔ isInitial (sub E S) ⟨x.val,bs _ x.property⟩ := by
  let X : S := ⟨x.val,bs _ x.property⟩
  let : Nonempty S := ⟨X⟩
  let : Nonempty ↥{z | E z B} := ⟨x⟩
  have d : Down E {z | E z B} := fun _ _ h l => fr.1 _ l _ h
  constructor
  · rintro ⟨o',init⟩
    refine ⟨(Absolute.ordIff Z down X).mpr ((Absolute.ordIff Z d x).mp o'),?_⟩
    intro y yx size
    have yb := fr.1 _ x.property _ yx
    apply init ⟨_,yb⟩ yx
    obtain ⟨f,hf,g,r,inj⟩ := (sizeAbs down X y).mp size
    apply (sizeAbs d x ⟨_,yb⟩).mpr
    refine ⟨f,fr.2.2.1 _ _ _ x.property yb hf ?_,g,r,inj⟩
    intro z hz
    obtain ⟨i,hi,j,w⟩ := g.2 _ hz
    exact ⟨i,hi,j,(r j).mpr ⟨i,z,hz,w⟩,w⟩
  · rintro ⟨o',init⟩
    refine ⟨(Absolute.ordIff Z d x).mpr ((Absolute.ordIff Z down X).mp o'),?_⟩
    intro y yx size
    apply init ⟨_,bs _ y.property⟩ yx
    obtain ⟨f,hf,g,r,inj⟩ := (sizeAbs d x y).mp size
    exact (sizeAbs down _ _).mpr ⟨f,bs _ hf,g,r,inj⟩


theorem successorInCut (Z : modelsZF E) {S : Set M} (down : Down E S)
    {B k β r s : M} (lv : Level E S β B) (fr : Fragment E S B k)
    (succ : Successor E S r s) (lt : E s β) : Successor E (fun x => E x B) r s := by
  have bs : ∀ x, E x B → x ∈ S := by
    obtain ⟨_,_,_,_,_,_,_,_,_,top,rule⟩ := lv
    exact fun x hx => ((rule _ _ top x).mp hx).1
  obtain ⟨_,_,ir,is',rs,min⟩ := succ
  have sb := ordinalsInLevel Z down lv s lt
  have rb := fr.1 _ sb _ rs
  refine ⟨rb,sb,(initialAbs Z down bs fr ⟨_,rb⟩).mpr ir,
    (initialAbs Z down bs fr ⟨_,sb⟩).mpr is',rs,?_⟩
  exact fun x xs ⟨ix,rx⟩ => min ⟨_,bs _ x.property⟩ xs
    ⟨(initialAbs Z down bs fr x).mp ix,rx⟩

private theorem successorAt {α : Type} (s : α → M) (r a : α) :
    Core.satisfies E (Core.successorCardinal r a) s ↔
    isSuccessorCardinal E (s r) (s a) := (successorRealize E s r a).1

include h C in
theorem HullPart.successor {A B r R β γ S : M} (ab : graphValue E q B A)
    (rr : graphValue E q R r) (bg : graphValue E q γ β) (tr : Core.transSet E B)
    (s : Successor E (fun x => E x B) R S) (sg : E S γ) :
    ∃ l, Successor E (fun x => E x A) r l ∧ E l β := by
  obtain ⟨rb,sb,succ⟩ := s
  have ra := (h.mem rr ab).mpr rb
  let : Nonempty (El A) := ⟨⟨r,ra⟩⟩
  let : Nonempty (El B) := ⟨⟨R,rb⟩⟩
  let φ : TupleForm 1 := Core.exist (Core.successorCardinal (some 0) none)
  have reflect := h.insideTransfer C ab φ (fun _ => ⟨r,ra⟩) (fun _ => ⟨R,rb⟩) (fun _ => rr)
  change Core.satisfies _ _ _ ↔ Core.satisfies _ _ _ at reflect
  simp only [φ,sat_ex,successorAt,Option.elim] at reflect
  obtain ⟨l,ls⟩ := reflect.mpr ⟨⟨S,sb⟩,succ⟩
  obtain ⟨L,qL⟩ := h.liftMem (h.down _ _ l.property (h.bounds ab).1)
  have lb := (h.mem qL ab).mp l.property
  have lift := h.insideTransfer C ab (Core.successorCardinal (0 : Fin 2) 1)
    ![⟨r,ra⟩,l] ![⟨R,rb⟩,⟨L,lb⟩] (by intro i; fin_cases i; exact rr; exact qL)
  change Core.satisfies _ _ _ ↔ Core.satisfies _ _ _ at lift
  simp only [successorAt] at lift
  have ls' : isSuccessorCardinal (Rel B) ⟨R,rb⟩ ⟨L,lb⟩ := lift.mp ls
  have down : Down E {x | E x B} := fun _ _ xy hy => tr _ hy _ xy
  let : Nonempty ↥{x | E x B} := ⟨⟨R,rb⟩⟩
  have ordS := (Absolute.ordIff C.H down ⟨S,sb⟩).mp succ.2.1.1
  have ordL := (Absolute.ordIff C.H down ⟨L,lb⟩).mp ls'.2.1.1
  refine ⟨l.val,⟨ra,l.property,ls⟩,(h.mem qL bg).mpr ?_⟩
  rcases (ordinalComparison E C.H L S ordL ordS).1 with e|e|e
  · exact (succ.2.2.2 ⟨L,lb⟩ e ⟨ls'.2.1,ls'.2.2.1⟩).elim
  · exact e.symm ▸ sg
  · exact (ls'.2.2.2 ⟨S,sb⟩ e ⟨succ.2.1,succ.2.2.1⟩).elim

include h C tree act in
theorem HullPart.margin (d : Diagram E o t D)
    {i b k r g β A L U J : M} (hi : E i o) (ai : Active E u i b k r g)
    (ri : Row E G i β A L U J) :
    E g A ∧ E r A ∧ ∃ s, Successor E (fun x => E x A) r s ∧ E s β := by
  obtain ⟨b',k',r',g',_,_,_,le,a,_,ai',qk,qr,qg⟩ := h.activeAt C tree act hi
  obtain ⟨rfl,rfl,rfl,rfl⟩ := activeUnique C.H ((h.graph C h.images.1).mpr tree.2.1) hi ai' ai
  obtain ⟨_,_,_,_,_,_,irow,bg,qa,_⟩ := h.originalRow C d ri
  have bo := le.elim ((omegaOrder E C.H o C.ho).1 i hi b') (fun e => e.symm ▸ hi)
  obtain ⟨j,hj,nj⟩ := C.ho.1.2 i hi
  obtain ⟨_,_,_,_,_,brow⟩ := d.rows b' bo
  obtain ⟨_,_,_,_,_,jrow⟩ := d.rows j hj
  have step := d.steps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi nj a irow brow jrow
  obtain ⟨gb,rb,s,sc,lt⟩ := step.room
  have lv := (d.levels _ _ _ _ _ _ irow).2
  exact ⟨(h.mem qg qa).mpr gb,(h.mem qr qa).mpr rb,h.successor C qa qr bg step.supplier.1
    (successorInCut C.H (activeDomainDown tree act C.H hi) lv step.supplier sc lt) lt⟩

end Margins

section Constants
omit h C tree act
open Codes.Grid
open private graphExt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

def ConstantOn (E : M → M → Prop) (f k x : M) :=
  ∀ z, E z k → graphValue E f z x

private theorem constantsEqual (Z : modelsZF E) {f g k x : M}
    (gf : graphOn E f k) (gg : graphOn E g k) (cf : ConstantOn E f k x)
    (cg : ConstantOn E g k x) : f = g := by
  apply graphExt Z gf gg
  intro i y
  constructor
  · intro w
    have ik := (gf.1.1 _).mpr ⟨_,w⟩
    exact (gf.1.2 i ik).unique (cf _ ik) w ▸ cg _ ik
  · intro w
    have ik := (gg.1.1 _).mpr ⟨_,w⟩
    exact (gg.1.2 i ik).unique (cg _ ik) w ▸ cf _ ik

omit [Nonempty M] in
theorem constantInParent {A k x : M} {S : M → Prop} (fr : Fragment E S A k) (xa : E x A) :
    ∃ f, E f A ∧ graphOn E f k ∧ ConstantOn E f k x := by
  obtain ⟨tr,_,_,ka,inst,_⟩ := fr
  let : Nonempty (El A) := ⟨⟨k,ka⟩⟩
  let φ : BinaryForm (Fin 1) := Core.eq none (some (some 0))
  let X : El A := ⟨x,xa⟩
  let K : El A := ⟨k,ka⟩
  have w := (inst 1 φ ![X]).2
  obtain ⟨f,gf,c⟩ := w (fun _ _ => ⟨X,(sat_eq ..).mpr rfl⟩)
  have d : Down E {z | E z A} := fun _ _ l m => tr _ m _ l
  refine ⟨f.val,f.property,(graphIff d f K).mp gf,?_⟩
  intro z zk
  let Z : El A := ⟨z,tr _ ka _ zk⟩
  obtain ⟨y,v,e⟩ := c Z zk
  have eq : y = X := (sat_eq ..).mp e
  exact (valueIff d f Z X).mp (eq ▸ v)

include tree in
theorem originalConstant (Z : modelsZF E) {i j b k r g β A γ P δ Q L U J f x y : M}
    (step : LocalStep E o t i j b k r g β A γ P δ Q L U J)
    (hi : E i o) (nj : Next E i j) (ai : Active E t i b k r g)
    (fp : E f P) (gf : graphOn E f k) (cf : ConstantOn E f k x)
    (val : graphValue E J x y) : Name E L f k y := by
  obtain ⟨_,_,_,_,_,vx,vy,_,edges⟩ := ((step.map.2 _ _).mp val).2
  obtain ⟨m,mj,edge⟩ := edges b j x y ⟨i,nj,.inr ⟨k,r,g,ai⟩⟩ vx vy
  have eq : m = i := by
    rcases (nj m).mp ((mj m).mpr (.inr rfl)) with mi|eq
    · rcases (mj i).mp ((nj i).mpr (.inr rfl)) with im|eq
      · have ord := (omegaOrder E Z o tree.1).2 i hi
        exact (ord.2.1 (ord.1 _ mi _ im)).elim
      · exact eq.symm
    · exact eq
  subst m
  rcases edge with ⟨pad,_⟩|⟨k',r',g',f',a',gf',cf',n⟩
  · exact (noPad tree.2.1 hi ai pad).elim
  obtain ⟨_,rfl,rfl,rfl⟩ := activeUnique Z tree.2.1 hi ai a'
  obtain rfl := constantsEqual Z gf gf' cf cf'
  have kr : E k r := by
    obtain ⟨_,_,_,_,a,_,legal,_⟩ := (tree.2.2 _ hi).resolve_left (noPad tree.2.1 hi ai)
    obtain ⟨_,rfl,rfl,_⟩ := activeUnique Z tree.2.1 hi ai a
    exact legal.2.2.2.2.1
  exact (step.agrees _ _ _).mpr ⟨⟨fp,gf,kr⟩,n⟩

private def constF {α : Type} (f k x : α) : Form α :=
  Core.ball k (Core.eval (some f) none (some x))

omit [Nonempty M] in
private theorem constReal {S : Set M} [Nonempty S] (d : Down E S)
    {α : Type} (s : α → S) (f k x : α) :
    Core.satisfies (sub E S) (constF f k x) s ↔
      ConstantOn E (s f).val (s k).val (s x).val := by
  simp only [constF,Core.ball,sat_all,sat_imp,memClause,sat_eval,Option.elim,valueIff d]
  exact ⟨fun h z hz => h ⟨z,d _ _ hz (s k).property⟩ hz,fun h z hz => h _ hz⟩

include h C in
theorem HullPart.constantOn {f F k K x X : M} (gf : graphValue E q F f) (gk : graphValue E q K k)
    (gx : graphValue E q X x) : ConstantOn E f k x ↔ ConstantOn E F K X := by
  obtain ⟨a,b⟩ := h.bounds gf
  obtain ⟨c,d⟩ := h.bounds gk
  obtain ⟨e,l⟩ := h.bounds gx
  let : Nonempty ↥{z | E z T} := ⟨⟨f,a⟩⟩
  let : Nonempty ↥{z | E z v} := ⟨⟨F,b⟩⟩
  have tr := h.transfer C (constF (0 : Fin 3) 1 2)
    ![⟨f,a⟩,⟨k,c⟩,⟨x,e⟩] ![⟨F,b⟩,⟨K,d⟩,⟨X,l⟩]
    (by intro i; fin_cases i; exact gf; exact gk; exact gx)
  exact (constReal h.down ![⟨f,a⟩,⟨k,c⟩,⟨x,e⟩] 0 1 2).symm.trans
    (tr.trans (constReal h.rankDown ![⟨F,b⟩,⟨K,d⟩,⟨X,l⟩] 0 1 2))

include h C tree act in
theorem HullPart.constants (d : Diagram E o t D)
    {i j b k r g β A L U J γ P F W K δ Q R X N : M}
    (hi : E i o) (nj : Next E i j) (ai : Active E u i b k r g)
    (ri : Row E G i β A L U J) (rb : Row E G b γ P F W K) (rj : Row E G j δ Q R X N) :
    ∀ x y, graphValue E J x y ↔ E x P ∧
      ∃ f, Name E L f k y ∧ ∀ z, E z k → graphValue E f z x := by
  have data := h.cutData C tree act d hi nj ai ri rb rj
  obtain ⟨b',k',r',g',_,_,_,_,a,_,ai',qk,qr,_⟩ := h.activeAt C tree act hi
  obtain ⟨_,_,_,_,_,_,irow,_,_,ql,_,qj⟩ := h.originalRow C d ri
  obtain ⟨_,_,_,_,_,_,brow,_,qp,_⟩ := h.originalRow C d rb
  obtain ⟨_,_,_,_,_,_,jrow,_⟩ := h.originalRow C d rj
  obtain ⟨eb,ek,_,_⟩ := activeUnique C.H ((h.graph C h.images.1).mpr tree.2.1) hi ai' ai
  subst b'
  have step := d.steps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi nj a irow brow jrow
  rw [ek] at qk
  have forward (x y) (val : graphValue E J x y) : E x P ∧
      ∃ f, Name E L f k y ∧ ConstantOn E f k x := by
    have xp := (data.map.1.1 x).mpr ⟨y,val⟩
    obtain ⟨f,fp,gf,cf⟩ := constantInParent data.parentFragment xp
    obtain ⟨f',qf⟩ := h.liftMem (h.down _ _ fp (h.bounds qp).1)
    obtain ⟨x',qx⟩ := h.liftMem (h.down _ _ xp (h.bounds qp).1)
    obtain ⟨y',qy⟩ := h.liftMem (valueMem h.down (f := ⟨J,(h.bounds qj).1⟩) val).2
    exact ⟨xp,f,(h.name C ql qf qk qy).mpr
      (originalConstant tree C.H step hi nj a ((h.mem qf qp).mp fp)
        ((h.graphAt C qf qk).mp gf) ((h.constantOn C qf qk qx).mp cf)
        ((h.value C qj qx qy).mp val)),cf⟩
  intro x y
  refine ⟨forward x y,?_⟩
  rintro ⟨xp,f,n,cf⟩
  obtain ⟨z,v,_⟩ := data.map.1.2 x xp
  obtain ⟨_,l,m,cl⟩ := forward _ _ v
  have legal (a w) (nw : Name E L a k w) : ∃! z, Name E L a k z := by
    obtain ⟨p,hp⟩ := nw
    obtain ⟨kp,g⟩ := hp
    have lt := (h.bounds ql).1
    obtain ⟨pt,wt⟩ := valueMem h.down (f := ⟨L,lt⟩) g
    obtain ⟨a',qa⟩ := h.liftMem (components h.down pt kp).1
    obtain ⟨w',qw⟩ := h.liftMem wt
    have n' := (h.name C ql qa qk qw).mp ⟨p,kp,g⟩
    have rep := ((step.agrees _ _ _).mp n').1
    exact (h.names C qp qk qr ql step.quotient a k).mp
      ((h.rep C qp qk qr qa qk).mpr rep)
  have rf := (data.names _ _).mpr (legal _ _ n)
  have rl := (data.names _ _).mpr (legal _ _ m)
  obtain rfl := constantsEqual C.H rf.2.1 rl.2.1 cf cl
  exact (legal _ _ n).unique m n ▸ v

end Constants

omit h C tree act [Nonempty M] in
theorem identityInParent {A k : M} {S : M → Prop} (fr : Fragment E S A k) :
    ∃ f, E f A ∧ graphOn E f k ∧ ∀ i, E i k → graphValue E f i i := by
  obtain ⟨tr,_,_,ka,inst,_⟩ := fr
  let : Nonempty (El A) := ⟨⟨k,ka⟩⟩
  let φ : BinaryForm (Fin 0) := Core.eq none (some none)
  let K : El A := ⟨k,ka⟩
  obtain ⟨f,gf,c⟩ := (inst 0 φ Fin.elim0).2 (fun i _ => ⟨i,(sat_eq ..).mpr rfl⟩)
  have d : Down E {z | E z A} := fun _ _ l m => tr _ m _ l
  refine ⟨f.val,f.property,(graphIff d f K).mp gf,?_⟩
  intro z zk
  let Z : El A := ⟨z,tr _ ka _ zk⟩
  obtain ⟨y,v,e⟩ := c Z zk
  have eq : y = Z := (sat_eq ..).mp e
  exact (valueIff d f Z Z).mp (eq ▸ v)

section Seeds
omit h C tree act
open Codes.Grid

private def identityF {α : Type} (f k : α) : Form α :=
  Core.ball k (Core.eval (some f) none none)

omit [Nonempty M] in
private theorem identityReal {S : Set M} [Nonempty S] (d : Down E S)
    {α : Type} (s : α → S) (f k : α) :
    Core.satisfies (sub E S) (identityF f k) s ↔
      ∀ z, E z (s k).val → graphValue E (s f).val z z := by
  simp only [identityF,Core.ball,sat_all,sat_imp,memClause,sat_eval,Option.elim,valueIff d]
  exact ⟨fun h z hz => h ⟨z,d _ _ hz (s k).property⟩ hz,fun h z hz => h _ hz⟩

include h C in
theorem HullPart.identityAt {f F k K : M} (gf : graphValue E q F f) (gk : graphValue E q K k) :
    (∀ z, E z k → graphValue E f z z) ↔ ∀ z, E z K → graphValue E F z z := by
  obtain ⟨a,b⟩ := h.bounds gf
  obtain ⟨c,d⟩ := h.bounds gk
  let : Nonempty ↥{z | E z T} := ⟨⟨f,a⟩⟩
  let : Nonempty ↥{z | E z v} := ⟨⟨F,b⟩⟩
  have tr := h.transfer C (identityF (0 : Fin 2) 1)
    ![⟨f,a⟩,⟨k,c⟩] ![⟨F,b⟩,⟨K,d⟩] (by intro i; fin_cases i; exact gf; exact gk)
  exact (identityReal h.down ![⟨f,a⟩,⟨k,c⟩] 0 1).symm.trans
    (tr.trans (identityReal h.rankDown ![⟨F,b⟩,⟨K,d⟩] 0 1))

include h C tree act in
theorem HullPart.seeds (Z : SetTheory.models E Core.ZFC) (d : Diagram E o t D)
    {i j b k r g β A L U J γ P F W K δ Q R X N : M}
    (hi : E i o) (nj : Next E i j) (ai : Active E u i b k r g)
    (ri : Row E G i β A L U J) (rb : Row E G b γ P F W K) (rj : Row E G j δ Q R X N) :
    ∀ f, E f P → graphOn E f k → (∀ z, E z k → graphValue E f z z) →
      ∀ a, E a r → Name E L f a a := by
  have stages := InternalStages.stages E Z o C.ho t o (.inr rfl) tree
  obtain ⟨_,_,_,_,_,_,_,_,a,_,ai',qk,qr,_⟩ := h.activeAt C tree act hi
  obtain ⟨rfl,rfl,rfl,rfl⟩ := activeUnique C.H ((h.graph C h.images.1).mpr tree.2.1) hi ai' ai
  obtain ⟨_,_,_,_,_,_,irow,_,_,ql,_⟩ := h.originalRow C d ri
  obtain ⟨_,_,_,_,_,_,brow,_,qp,_⟩ := h.originalRow C d rb
  obtain ⟨_,_,_,_,_,_,jrow,_⟩ := h.originalRow C d rj
  have step := d.steps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi nj a irow brow jrow
  have dp := (d.levels _ _ _ _ _ _ brow).2.2.1
  intro f fp gf ident x xr
  obtain ⟨f',qf⟩ := h.liftMem (h.down _ _ fp (h.bounds qp).1)
  obtain ⟨x',qx⟩ := h.liftMem (h.down _ _ xr (h.bounds qr).1)
  have rep := (h.rep C qp qk qr qf qx).mp ⟨fp,gf,xr⟩
  have df := (stages.models _ dp.1).2.1 _ _ rep.1 dp
  exact (h.name C ql qf qx qx).mpr ((step.agrees _ _ _).mpr
    ⟨rep,(stages.active _ _ _ _ _ _ hi nj a).seeds _ df rep.2.1
      ((h.identityAt C qf qk).mp ident) _ rep.2.2⟩)
end Seeds

def AtomicTests (E : M → M → Prop) (k r g L : M) :=
  ∃ c, Coding E c k ∧ Coding E c r ∧
    ∀ f a x, Name E L f a x → ∀ l b y, Name E L l b y →
      (x = y ↔ Atom E c k g Eq f a l b) ∧ (E x y ↔ Atom E c k g E f a l b)

section AtomicTransfer
omit h C tree act
open InternalEvaluation.Syntax

private theorem testsForm {α : Type} (k r g l : α) :
    Express.{u} (fun W s => AtomicTests W.rel (s k) (s r) (s g) (s l)) := by
  unfold AtomicTests
  repeat' first
    | apply NameForm | apply AtomMemForm | apply AtomEqForm | apply CodingForm
    | apply member | apply equal | apply both | apply implies
    | apply InternalEvaluation.Syntax.equiv | apply allQ | apply someQ

variable {S : Set M}

omit [Nonempty M] in
private theorem pairOutput (d : Down E S) (c : S) {x y z : M}
    (w : Pair E c.val x y z) : z ∈ S := by
  obtain ⟨_,_,v⟩ := w
  exact (valueMem d (f := c) v).2

theorem codingAbsolute (Z : modelsZF E) (d : Down E S) (c a : S) :
    Coding (sub E S) c a ↔ Coding E c.val a.val := by
  let : Nonempty S := ⟨a⟩
  let l (x : M) (hx : E x a.val) : S := ⟨x,d _ _ hx a.property⟩
  have pair (x y z : S) : Pair (sub E S) c x y z ↔ Pair E c.val x.val y.val z.val :=
    nameAbs d c x y z
  have before := @InternalEvaluation.SupplierModel.before M E S
  constructor
  · rintro ⟨ord,tot,onto,bd,cmp⟩
    refine ⟨(Absolute.ordIff Z d a).mp ord,?_,?_,?_,?_⟩
    · intro x y hx hy
      obtain ⟨z,hz,un⟩ := tot (l x hx) (l y hy) hx hy
      refine ⟨z.val,(pair _ _ _).mp hz,fun w hw => ?_⟩
      exact congrArg Subtype.val (un ⟨w,pairOutput d c hw⟩ ((pair _ _ _).mpr hw))
    · intro z hz
      obtain ⟨x,y,hx,hy,hp⟩ := onto (l z hz) hz
      exact ⟨_,_,hx,hy,(pair _ _ _).mp hp⟩
    · intro x y z hx hy hp
      exact bd (l x hx) (l y hy) ⟨z,pairOutput d c hp⟩ hx hy ((pair _ _ _).mpr hp)
    intro x y z b e w hx hy hb he hp hq
    obtain ⟨eq,lt⟩ := cmp (l x hx) (l y hy) ⟨z,pairOutput d c hp⟩
      (l b hb) (l e he) ⟨w,pairOutput d c hq⟩ hx hy hb he
      ((pair _ _ _).mpr hp) ((pair _ _ _).mpr hq)
    exact ⟨Subtype.ext_iff.symm.trans (eq.trans (and_congr Subtype.ext_iff Subtype.ext_iff)),
      lt.trans (before _ _ _ _)⟩
  rintro ⟨ord,tot,onto,bd,cmp⟩
  refine ⟨(Absolute.ordIff Z d a).mpr ord,?_,?_,?_,?_⟩
  · intro x y hx hy
    obtain ⟨z,hz,un⟩ := tot _ _ hx hy
    exact ⟨⟨z,pairOutput d c hz⟩,(pair x y _).mpr hz,
      fun w hw => Subtype.ext (un _ ((pair _ _ _).mp hw))⟩
  · intro z hz
    obtain ⟨x,y,hx,hy,hp⟩ := onto _ hz
    exact ⟨l x hx,l y hy,hx,hy,(pair _ _ _).mpr hp⟩
  · intro x y z hx hy hp
    exact bd _ _ _ hx hy ((pair _ _ _).mp hp)
  intro x y z b e w hx hy hb he hp hq
  obtain ⟨eq,lt⟩ := cmp _ _ _ _ _ _ hx hy hb he ((pair _ _ _).mp hp) ((pair _ _ _).mp hq)
  exact ⟨Subtype.ext_iff.trans (eq.trans (and_congr Subtype.ext_iff.symm Subtype.ext_iff.symm)),
    lt.trans (before _ _ _ _).symm⟩

omit [Nonempty M] in
theorem atomAbsolute (d : Down E S) (c k g f a j b : S)
    (R : M → M → Prop) (r : S → S → Prop) (rel : ∀ x y, r x y ↔ R x.val y.val) :
    Atom (sub E S) c k g r f a j b ↔ Atom E c.val k.val g.val R f.val a.val j.val b.val := by
  have read (i l : S) :
      (∃ x y, graphValue (sub E S) f i x ∧ graphValue (sub E S) j l y ∧ r x y) ↔
      ∃ x y, graphValue E f.val i.val x ∧ graphValue E j.val l.val y ∧ R x y := by
    constructor
    · rintro ⟨x,y,v,w,t⟩
      exact ⟨_,_,(valueIff d _ _ _).mp v,(valueIff d _ _ _).mp w,(rel _ _).mp t⟩
    rintro ⟨x,y,v,w,t⟩
    exact ⟨⟨x,(valueMem d (f := f) v).2⟩,⟨y,(valueMem d (f := j) w).2⟩,
      (valueIff d _ _ _).mpr v,(valueIff d _ _ _).mpr w,(rel _ _).mpr t⟩
  constructor
  · rintro ⟨X,Y,z,v,pz,m,bin⟩
    refine ⟨_,_,_,(valueIff d _ _ _).mp v,(nameAbs d _ _ _ _).mp pz,m,?_⟩
    intro i l w hi hl pw
    let I : S := ⟨i,d _ _ hi k.property⟩
    let L : S := ⟨l,d _ _ hl k.property⟩
    exact (bin I L ⟨w,pairOutput d c pw⟩ hi hl ((nameAbs d _ _ _ _).mpr pw)).trans (read I L)
  rintro ⟨X,Y,z,v,pz,m,bin⟩
  obtain ⟨sx,sy⟩ := valueMem d (f := g) v
  refine ⟨⟨X,sx⟩,⟨Y,sy⟩,⟨z,d _ _ m sy⟩,(valueIff d _ _ _).mpr v,
    (nameAbs d _ _ _ _).mpr pz,m,?_⟩
  intro i l w hi hl pw
  exact (bin _ _ _ hi hl ((nameAbs d _ _ _ _).mp pw)).trans (read i l).symm

omit [Nonempty M] in
private theorem nameBounds (d : Down E S) (l : S) {f a x : M}
    (n : Name E l.val f a x) : f ∈ S ∧ a ∈ S ∧ x ∈ S := by
  obtain ⟨_,pair,val⟩ := n
  obtain ⟨st,sx⟩ := valueMem d (f := l) val
  exact ⟨(components d st pair).1,(components d st pair).2,sx⟩

theorem testsUp (Z : modelsZF E) (d : Down E S) (k r g l : S)
    (test : AtomicTests (sub E S) k r g l) : AtomicTests E k.val r.val g.val l.val := by
  obtain ⟨c,ck,cr,t⟩ := test
  refine ⟨c.val,(codingAbsolute Z d _ _).mp ck,(codingAbsolute Z d _ _).mp cr,?_⟩
  intro f a x n j b y m
  obtain ⟨sf,sa,sx⟩ := nameBounds d l n
  obtain ⟨sj,sb,sy⟩ := nameBounds d l m
  obtain ⟨eq,mem⟩ := t ⟨f,sf⟩ ⟨a,sa⟩ ⟨x,sx⟩ ((nameAbs d _ _ _ _).mpr n)
    ⟨j,sj⟩ ⟨b,sb⟩ ⟨y,sy⟩ ((nameAbs d _ _ _ _).mpr m)
  exact ⟨Subtype.ext_iff.symm.trans (eq.trans
    (atomAbsolute d _ _ _ _ _ _ _ Eq Eq (fun _ _ => Subtype.ext_iff))),
    mem.trans (atomAbsolute d _ _ _ _ _ _ _ E (sub E S) (fun _ _ => Iff.rfl))⟩

theorem testsDown (Z : modelsZF E) (d : Down E S) (k r g l c : S) {P : M}
    (ck : Coding E c.val k.val) (cr : Coding E c.val r.val)
    (col : InternalIteration.Collapse E P k.val r.val g.val l.val) :
    AtomicTests (sub E S) k r g l := by
  refine ⟨c,(codingAbsolute Z d _ _).mpr ck,(codingAbsolute Z d _ _).mpr cr,?_⟩
  intro f a x n j b y m
  obtain ⟨eq,mem⟩ := InternalEvaluation.Cut.tests Z col ck cr
    ((nameAbs d _ _ _ _).mp n) ((nameAbs d _ _ _ _).mp m)
  exact ⟨Subtype.ext_iff.trans (eq.trans
    (atomAbsolute d c k g f a j b Eq Eq (fun _ _ => Subtype.ext_iff)).symm),
    mem.trans (atomAbsolute d c k g f a j b E (sub E S) (fun _ _ => Iff.rfl)).symm⟩

omit [Nonempty M] in
theorem squareBelow {r A : M} (bv : Bound E v) (rv : E r v) (prod : isProduct E r r A) :
    E A v := by
  obtain ⟨a,d,F,oa,_,lim,n,g,top,rule⟩ := bv
  obtain ⟨i,X,ia,ix,rx⟩ := (rule _ _ top _).mp rv
  obtain ⟨j,ja,ij⟩ := lim i ia
  obtain ⟨k,ka,jk⟩ := lim j ja
  obtain ⟨Y,jy⟩ := (g.1.1 j).mp ((n j).mpr (.inl ja))
  obtain ⟨W,kw⟩ := (g.1.1 k).mp ((n k).mpr (.inl ka))
  refine (rule _ _ top _).mpr ⟨k,W,ka,kw,?_⟩
  intro z hz
  obtain ⟨x,hx,y,hy,s,hs,t,ht,hz⟩ := (prod z).mp hz
  refine (rule _ _ kw _).mpr ⟨j,Y,jk,jy,?_⟩
  intro w hw
  refine (rule _ _ jy _).mpr ⟨i,X,ij,ix,?_⟩
  rcases (hz w).mp hw with rfl|rfl
  · intro l hl
    rcases (hs l).mp hl with rfl|rfl <;> exact rx _ hx
  intro l hl
  rcases (ht l).mp hl with rfl|rfl
  · exact rx _ hx
  exact rx _ hy

omit [Nonempty M] in
theorem codingCongr {p c a : M} (code : Coding E p a)
    (same : ∀ x y z, E x a → E y a → (Pair E c x y z ↔ Pair E p x y z)) :
    Coding E c a := by
  refine ⟨code.1,?_,?_,?_,?_⟩
  · intro x y hx hy
    obtain ⟨z,hz,u⟩ := code.2.1 x y hx hy
    exact ⟨z,(same _ _ _ hx hy).mpr hz,fun w hw => u w ((same _ _ _ hx hy).mp hw)⟩
  · intro z hz
    obtain ⟨x,y,hx,hy,hp⟩ := code.2.2.1 _ hz
    exact ⟨x,y,hx,hy,(same _ _ _ hx hy).mpr hp⟩
  · intro x y z hx hy hp
    exact code.2.2.2.1 _ _ _ hx hy ((same _ _ _ hx hy).mp hp)
  intro x y z b e w hx hy hb he hp hq
  exact code.2.2.2.2 _ _ _ _ _ _ hx hy hb he ((same _ _ _ hx hy).mp hp)
    ((same _ _ _ hb he).mp hq)

theorem boundedCoding (Z : modelsZF E) {k r c : M} (bv : Bound E v)
    (rv : E r v) (kr : E k r) (ck : Coding E c k) (cr : Coding E c r) :
    ∃ p, E p v ∧ Coding E p k ∧ Coding E p r := by
  obtain ⟨A,prod⟩ := (existsProduct E Z r r).exists
  have read (x y t z : M) (xy : kuratowski E x y t) :
      graphValue E c t z ↔ Pair E c x y z := by
    refine ⟨fun w => ⟨t,xy,w⟩,?_⟩
    rintro ⟨s,hs,w⟩
    rwa [(pairExists E Z _ _).unique xy hs]
  let φ : BinaryForm (Fin 1) := Core.eval (some (some 0)) (some none) none
  have sat (t z : M) : instanceRel E φ ![c] t z ↔ graphValue E c t z := Grid.sat_eval ..
  have total (t) (ht : E t A) : ∃! z, instanceRel E φ ![c] t z := by
    obtain ⟨x,hx,y,hy,xy⟩ := (prod t).mp ht
    obtain ⟨z,hz,un⟩ := cr.2.1 x y hx hy
    exact ⟨z,(sat _ _).mpr ((read _ _ _ _ xy).mpr hz),
      fun w hw => un w ((read _ _ _ _ xy).mp ((sat _ _).mp hw))⟩
  obtain ⟨p,⟨gp,vals⟩,_⟩ := exactGraph E Z φ ![c] A total
  have same (x y z) (hx : E x r) (hy : E y r) : Pair E p x y z ↔ Pair E c x y z := by
    constructor
    · rintro ⟨t,xy,w⟩
      exact ⟨t,xy,(sat _ _).mp ((vals _ _).mp w).2⟩
    rintro ⟨t,xy,w⟩
    exact ⟨t,xy,(vals _ _).mpr ⟨(prod _).mpr ⟨x,hx,y,hy,xy⟩,(sat _ _).mpr w⟩⟩
  refine ⟨p,InternalEvaluation.Limit.graphBelow bv (squareBelow bv rv prod) rv gp ?_,
    codingCongr ck (fun x y z hx hy => same x y z (cr.1.1 _ kr _ hx) (cr.1.1 _ kr _ hy)),
    codingCongr cr same⟩
  intro t z w
  obtain ⟨ht,u⟩ := (vals _ _).mp w
  obtain ⟨x,hx,y,hy,xy⟩ := (prod t).mp ht
  exact .inl (cr.2.2.2.1 x y z hx hy ⟨t,xy,(sat _ _).mp u⟩)

include h C in
/-- Restrict the pairing code to the support square before reflecting the
existence of a simultaneous witness for the two atomic tests. -/
theorem HullPart.atomicTests {k r g l K R F L P : M}
    (qk : graphValue E q K k) (qr : graphValue E q R r)
    (qg : graphValue E q F g) (ql : graphValue E q L l)
    (kr : E K R) (col : InternalIteration.Collapse E P K R F L) :
    AtomicTests E k r g l := by
  obtain ⟨_,ck,cr,_⟩ := col.choose_spec
  obtain ⟨a,av,ak,ar⟩ := boundedCoding C.H h.rank.1 (h.bounds qr).2 kr ck cr
  let s : Fin 4 → El T :=
    ![⟨k,(h.bounds qk).1⟩,⟨r,(h.bounds qr).1⟩,⟨g,(h.bounds qg).1⟩,⟨l,(h.bounds ql).1⟩]
  let w : Fin 4 → El v :=
    ![⟨K,(h.bounds qk).2⟩,⟨R,(h.bounds qr).2⟩,⟨F,(h.bounds qg).2⟩,⟨L,(h.bounds ql).2⟩]
  obtain ⟨φ,real⟩ := testsForm.{u} (0 : Fin 4) 1 2 3
  have tr := h.transfer C φ s w (by intro i; fin_cases i; exact qk; exact qr; exact qg; exact ql)
  have up := testsDown C.H h.rankDown (w 0) (w 1) (w 2) (w 3) ⟨a,av⟩ ak ar col
  apply testsUp C.H h.down (s 0) (s 1) (s 2) (s 3)
  exact (real ⟨El T,⟨s 0⟩,Rel T⟩ s).mp (tr.mpr ((real ⟨El v,⟨w 0⟩,Rel v⟩ w).mpr up))

end AtomicTransfer

section Edge
omit h C tree act
open private graphExt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

/-- The relation in a membership structure has no entries other than
ordered pairs from the domain, so the domain determines its code. -/
theorem Membership.unique (Z : modelsZF E) {A a b : M}
    (ma : Membership E A a) (mb : Membership E A b) : a = b := by
  have subgraph {e f : M} (me : Membership E A e) (mf : Membership E A f) :
      setIncl E e f := by
    intro z hz
    obtain ⟨x,_,y,_,xy⟩ := me.1.2.1 _ hz
    obtain ⟨w,hw,pw⟩ := (mf.2 x y).mpr ((me.2 x y).mp ⟨z,hz,xy⟩)
    rwa [(pairExists E Z _ _).unique xy pw]
  exact (extensionalitySemantics E).mp (Z _ (by simp [Core.ZF])) a b fun z =>
    ⟨subgraph ma mb z,subgraph mb ma z⟩

private theorem tableUnique (ctx : Context I p) {A a b R S : M}
    (ma : Membership E A a) (mb : Membership E A b)
    (gr : Graph I false A a A R) (gs : Graph I false A b A S) : R = S := by
  obtain rfl := Membership.unique ctx.H ma mb
  exact (graphExists ctx false A a A).unique gr gs

/-- Reflect elementarity around a commuting square, using the same assignment
at the common target for every internal formula code. -/
theorem embeddingOfSquare (ctx : Context I p) {P B U W J K f l : M}
    (hj : Into E J P U) (left : Embedding E I P B f)
    (right : Embedding E I U W l) (upper : Embedding E I B W K)
    (comm : ∀ x y X Y, graphValue E J x y → graphValue E f x X →
      graphValue E l y Y → graphValue E K X Y) :
    Embedding E I P U J := by
  obtain ⟨hf,a,b,R,S,ma,mb,gr,gs,ls⟩ := left
  obtain ⟨hl,c,d,V,W',mc,md,gv,gw,rs⟩ := right
  obtain ⟨_,e,m,S',Z,me,mm,gs',gz,us⟩ := upper
  obtain rfl := tableUnique ctx mb me gs gs'
  obtain rfl := tableUnique ctx md mm gw gz
  refine ⟨hj,a,c,R,V,ma,mc,gr,gv,?_⟩
  intro s hs
  obtain ⟨t,ht,st⟩ := mapAssignment ctx.H hs hj
  obtain ⟨s',hs',ss',sl⟩ := ls s hs
  obtain ⟨t',ht',tt',tr⟩ := rs t ht
  obtain ⟨z,hz,sz,su⟩ := us s' hs'
  have common (i) (hi : E i o) : ∃ w, graphValue E t' i w ∧ graphValue E z i w := by
    obtain ⟨x,sx,_⟩ := hs.1.1.2 _ hi
    obtain ⟨y,jy,_⟩ := hj.1.1.2 _ (hs.2 _ _ sx)
    obtain ⟨X,fx,_⟩ := hf.1.1.2 _ (hs.2 _ _ sx)
    obtain ⟨Y,ly,_⟩ := hl.1.1.2 _ (hj.2 _ _ jy)
    exact ⟨Y,tt' _ _ _ (st _ _ _ sx jy) ly,sz _ _ _ (ss' _ _ _ sx fx) (comm _ _ _ _ jy fx ly)⟩
  have eq : t' = z := by
    apply graphExt ctx.H ht'.1 hz.1
    intro i y
    constructor
    · intro val
      have hi := (ht'.1.1.1 i).mpr ⟨y,val⟩
      obtain ⟨_,m,n⟩ := common i hi
      exact (ht'.1.1.2 i hi).unique m val ▸ n
    · intro val
      have hi := (hz.1.1.1 i).mpr ⟨y,val⟩
      obtain ⟨_,m,n⟩ := common i hi
      exact (hz.1.1.2 i hi).unique n val ▸ m
  subst z
  exact ⟨t,ht,st,fun code ok => (sl code ok).trans ((su code ok).trans (tr code ok).symm)⟩

include h C in
theorem HullPart.edgeEmbedding (small : TruthRank E p o T) (large : TruthRank E p o v)
    {P B U W J K : M} (qp : graphValue E q B P) (qu : graphValue E q W U)
    (qj : graphValue E q K J) (np : ¬ voidSet E P) (nu : ¬ voidSet E U)
    (upper : Embedding E I B W K) : Embedding E I P U J := by
  obtain ⟨_,f,hf,invf,_⟩ := inverseRestriction C.H h qp
  obtain ⟨_,l,hl,invl,_⟩ := inverseRestriction C.H h qu
  have into : Into E J P U := by
    refine ⟨(h.graphAt C qj qp).mpr upper.1.1,?_⟩
    intro x y val
    obtain ⟨xt,yt⟩ := valueMem h.down (f := ⟨J,(h.bounds qj).1⟩) val
    obtain ⟨X,qx⟩ := h.liftMem xt
    obtain ⟨Y,qy⟩ := h.liftMem yt
    exact (h.mem qy qu).mpr (upper.1.2 _ _ ((h.value C qj qx qy).mp val))
  apply embeddingOfSquare C into (h.inverseEmbedding C small large qp np hf invf)
    (h.inverseEmbedding C small large qu nu hl invl) upper
  intro x y X Y val fx ly
  exact (h.value C qj ((invf _ _).mp fx).2 ((invl _ _).mp ly).2).mp val

end Edge

omit h C tree act [Nonempty M] in
theorem NameData.quotient {k r g A P δ L U J : M}
    (data : NameData E k r g A P δ L U J) (tests : AtomicTests E k r g L) :
    InternalIteration.Collapse E P k r g L := by
  obtain ⟨c,ck,cr,test⟩ := tests
  obtain ⟨d,dom,graph⟩ := data.nameGraph
  exact ⟨c,d,ck,cr,dom,graph,fun f a x n => ⟨test _ _ _ n,data.below f a x n⟩⟩

/-- The local conditions for recognizing the collapsed ultrapower. -/
structure UltrapowerFacts (E : M → M → Prop) {o : M} (I : Machine E o)
    (k r g A P L U J : M) : Prop where
  legal : Legal E (fun x => E x A) (fun x => E x P) o k r g
  tests : AtomicTests E k r g L
  elementary : Embedding E I P U J

def LocalUltrapowers (E : M → M → Prop) {o : M} (I : Machine E o) (u G : M) : Prop :=
  ∀ i j b k r g β A L U J γ P F W K δ Q R X N,
    E i o → Next E i j → Active E u i b k r g →
    Row E G i β A L U J → Row E G b γ P F W K → Row E G j δ Q R X N →
    UltrapowerFacts E I k r g A P L U J

omit C tree act in
theorem HullPart.uniqueLift (x : M) (hx : E x T) :
    ∃! y, E y v ∧ graphValue E q y x := by
  obtain ⟨y,qy⟩ := h.liftMem hx
  obtain ⟨_,_,iso,_⟩ := h.collapse
  exact ⟨y,⟨(h.bounds qy).2,qy⟩,fun z hz => iso.2.2.2.2.2.1 _ _ _ hz.2 qy⟩

/-- Read the supplier, parent and child in the original diagram. The
comparison fixes the indices, including the predecessor of a jump. -/
theorem HullPart.localUltrapowers (legal : DescentCutLegal.Expected.legal.{u})
    (edge : DescentEdgeTruth.Expected.elementary.{u})
    (Z : SetTheory.models E Core.ZFC) (d : Diagram E o t D)
    (small : TruthRank E p o T) (large : TruthRank E p o v) :
    LocalUltrapowers E I u G := by
  intro i j b k r g β A L U J γ P F W K δ Q R X N hi nj ai ri rb rj
  have data := h.nameData C tree act d hi nj ai ri rb rj
  obtain ⟨_,_,_,_,_,_,_,_,a,_,ai',qk,qr,qg⟩ := h.activeAt C tree act hi
  obtain ⟨rfl,rfl,rfl,rfl⟩ :=
    activeUnique C.H ((h.graph C h.images.1).mpr tree.2.1) hi ai' ai
  obtain ⟨_,_,_,_,_,_,irow,_,qa,ql,qu,qj⟩ := h.originalRow C d ri
  obtain ⟨_,_,_,_,_,_,brow,_,qp,_⟩ := h.originalRow C d rb
  obtain ⟨_,_,_,_,_,_,jrow,_⟩ := h.originalRow C d rj
  have step := d.steps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi nj a irow brow jrow
  have leg := legal Z C.ho tree act d hi nj a irow brow jrow
    h.rank.1 h.rank.2 h.collapse.choose_spec.2.1.2.1 large.omega small.omega
    (fun n hn => (h.bounds (h.fixed.2 n hn)).2) (fun n hn => (h.bounds (h.fixed.2 n hn)).1)
    h.uniqueLift (fun φ s w maps => h.transfer C φ s w maps) h.fixed.1 h.fixed.2
    (h.bounds qa).2 (h.bounds qp).2 (h.bounds qk).2 (h.bounds qr).2 (h.bounds qg).2
    (h.bounds qa).1 (h.bounds qp).1 (h.bounds qk).1 (h.bounds qr).1 (h.bounds qg).1
    qa qp qk qr qg
  have upper := edge E Z o C.ho t tree act D d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hi nj a irow brow jrow I p C.Lw C.R
  exact ⟨leg,h.atomicTests C qk qr qg ql ((h.mem qk qr).mp leg.2.2.2.2.1) step.quotient,
    h.edgeEmbedding C small large qp qu qj (fun z => z _ data.parent)
      (fun z => z _ data.strict.1) upper⟩

theorem HullPart.finish (small : TruthRank E p o T) (large : TruthRank E p o v)
    (Z : SetTheory.models E Core.ZFC) (d : Diagram E o t D)
    (facts : LocalUltrapowers E I u G) : Reduction E I p t D v H T q u G := by
  refine ⟨h.rank,h.hull,h.size,h.contains,h.collapse,h.fixed,h.images,
    ⟨(h.graph C h.images.1).mpr tree.2.1,(h.graph C h.images.2).mpr d.graph,
      h.rows C tree act d,?_,?_,?_⟩,h.lifts C tree act small large Z d⟩
  · intro i j b k r g β A L U J γ P F W K δ Q R X N hi nj ai ri rb rj
    have cut := h.cutData C tree act d hi nj ai ri rb rj
    have up := facts i j b k r g β A L U J γ P F W K δ Q R X N hi nj ai ri rb rj
    obtain ⟨f,fp,gf,ident⟩ := identityInParent cut.parentFragment
    exact ⟨cut.supply,cut.parentFragment,up.legal,h.margin C tree act d hi ai ri,
      cut.room,cut.small,cut.toNameData.quotient up.tests,cut.names,
      ⟨f,fp,gf,ident,h.seeds C tree act Z d hi nj ai ri rb rj f fp gf ident⟩,cut.range,
      h.constants C tree act d hi nj ai ri rb rj,up.elementary,cut.cut,cut.common⟩
  · intro i b k r g a l s f hi bi ai ab
    exact h.jump C tree act hi bi ai ab
  · intro i j b k r g a l s f β A L U J γ B F W K hj ij ai aj ri rj
    exact h.earlier C tree act d hj ij ai aj ri rj

omit h C tree act in
theorem reduceToUltrapowers (truncate : InternalCuts.Expected.truncate.{u})
    (localSteps : ∀ {V : Type u} [Nonempty V] {r : V → V → Prop} {o : V}
      {I : Machine r o} {p : Programs} {t D v H T q u G : V},
      SetTheory.models r Core.ZFC → Context I p → OmegaTree r o t →
      (∀ i, r i o → ∃ b k s g, Active r t i b k s g) →
      Diagram r o t D → HullPart r I p t D v H T q u G →
      TruthRank r p o T → TruthRank r p o v → LocalUltrapowers r I u G) :
    Expected.collapse.{u} := by
  intro V _ r Z o ho t tr acts desc
  obtain ⟨D,d⟩ := truncate r Z o ho t tr acts desc
  obtain ⟨I,p,ctx,v,H,T,q,u,G,hull,small,large⟩ := truthHull Z ho t D
  exact ⟨D,d,I,p,ctx.Lw,ctx.R,embeddingInstances ctx.H ho ctx.Lw ctx.R,
    v,H,T,q,u,G,hull.finish ctx tr acts small large Z d
      (localSteps Z ctx tr acts d hull small large)⟩

omit h C tree act in
theorem collapse_conditional :
    DescentCutLegal.Expected.legal.{u} → DescentEdgeTruth.Expected.elementary.{u} →
    Expected.collapse.{u} := by
  intro legal edge
  apply reduceToUltrapowers InternalCuts.truncate
  intro V _ r o I p t D v H T q u G Z ctx tr acts d hull small large
  exact hull.localUltrapowers ctx tr acts legal edge Z d small large

end PC2D1.FND06.InternalDescentDiagram

universe v8_closure_905bdf7822cf016c_u0
theorem _root_.«PC2D1».«FND06».«InternalDescentDiagram».«collapse» : _root_.«PC2D1».«FND06».«InternalDescentDiagram».«Expected».«collapse».{v8_closure_905bdf7822cf016c_u0} :=
  @_root_.«PC2D1».«FND06».«InternalDescentDiagram».«collapse_conditional».{v8_closure_905bdf7822cf016c_u0} (@_root_.«PC2D1».«FND06».«DescentCutLegal».«legal».{v8_closure_905bdf7822cf016c_u0}) (@_root_.«PC2D1».«FND06».«DescentEdgeTruth».«elementary».{v8_closure_905bdf7822cf016c_u0})
