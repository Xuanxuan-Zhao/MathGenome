import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.BranchHistoryRecovery
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.BranchHistoryFormula
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.BranchBoundedStep
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.BranchLimit
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TransitiveClosure

import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.BranchHistoryFormula
open FirstOrder FirstOrder.Language JointFoundations.FND02 JointFoundations.FND02.Core
namespace PC2D1.FND06.BranchTables.Internal
open Reflection BranchLimit
open private two unionSet power memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private indBy closeNext voidEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
universe u
variable {U : Type u} [Nonempty U] {E : U → U → Prop} {W : Clock E}
  {C : BranchLimit.Branch W} {i j : W.I} {o b k l e g a d y : U}

private theorem boundTwo (H : modelsZF E) (x y : U) :
    ∃ t, transSet E t ∧ E x t ∧ E y t := by
  obtain ⟨p,hp⟩ := two H x y
  obtain ⟨_,t,_,_,tr,h,_⟩ := singletonClosure E H p
  exact ⟨t,tr,tr _ h _ ((hp _).mpr (.inl rfl)),tr _ h _ ((hp _).mpr (.inr rfl))⟩

private theorem shieldExists (H : modelsZF E) (t : U) : ∃ s, Shield E t s := by
  obtain ⟨a,ha⟩ := power H t
  obtain ⟨b,hb⟩ := power H a
  obtain ⟨c,hc⟩ := power H b
  exact ⟨c,fun f h => (hc f).mpr fun p hp =>
    (hb p).mpr fun q hq => (ha q).mpr (h p hp q hq)⟩

private def shForm : TupleForm 2 :=
  Core.univ ((Core.ball none (Core.ball none (Core.ball none
    (Core.mem none (some (some (some (some 0)))))))).imp (Core.mem none (some 1)))

private theorem shReal (R : U → U → Prop) (v : Fin 2 → U) :
    Core.satisfies R shForm v ↔ Shield R (v 0) (v 1) := by
  let _ := Core.interpret R
  simp only [Core.satisfies,shForm,Core.ball,univClause,Formula.realize_imp,
    memReal,Option.elim,Shield]

private theorem trReal (R : U → U → Prop) (v : Fin 1 → U) :
    Core.satisfies R (Core.membershipTransitive 0) v ↔ transSet R (v 0) := by
  let _ := Core.interpret R
  simp only [Core.satisfies,Core.membershipTransitive,Core.subset,Core.ball,univClause,
    Formula.realize_imp,memReal,Option.elim,transSet,setIncl]

private theorem moveTr (h : i ≤ j) (t : C.M i) (tr : transSet (C.E i) t) :
    transSet (C.E j) (C.j h t) :=
  (trReal _ (C.j h ∘ ![t])).mp ((C.elem h _ ![t]).mp ((trReal _ ![t]).mpr tr))

private theorem moveSh (h : i ≤ j) (t s : C.M i) (sh : Shield (C.E i) t s) :
    Shield (C.E j) (C.j h t) (C.j h s) :=
  (shReal _ (C.j h ∘ ![t,s])).mp ((C.elem h _ ![t,s]).mp ((shReal _ ![t,s]).mpr sh))

private def Valid (E : U → U → Prop) (o k l e b g a d y : U) :=
  E a o ∧ ((Omega.voidSet E a ∧ d = y) ∨
    ∃ i, E i o ∧ Omega.nextSet E i a ∧ Advance E k l e b g i a d y)

private def Extends (E : U → U → Prop) (g h : U) :=
  ∀ a d y, Entry E g a d y → Entry E h a d y

omit [Nonempty U] in
private theorem liftValid {h : U} (inc : Extends E g h)
    (v : Valid E o k l e b g a d y) : Valid E o k l e b h a d y := by
  refine ⟨v.1,v.2.imp_right ?_⟩
  rintro ⟨i,hi,hn,n,x,hb,hx,hp|⟨K,L,F,T,S,t,s,hk,hl,he,ht,hs,r⟩⟩
  · exact ⟨i,hi,hn,n,x,hb,inc _ _ _ hx,.inl hp⟩
  · exact ⟨i,hi,hn,n,x,hb,inc _ _ _ hx,.inr
      ⟨K,L,F,T,S,t,s,hk,hl,he,inc _ _ _ ht,inc _ _ _ hs,r⟩⟩

private theorem joinEntries (H : modelsZF E) (g h : U) :
    ∃ r, Extends E g r ∧ Extends E h r ∧
      ∀ a d y, Entry E r a d y → Entry E g a d y ∨ Entry E h a d y := by
  obtain ⟨p,hp⟩ := two H g h
  obtain ⟨r,hr⟩ := unionSet H p
  have inc (u) (hu : E u p) : Extends E u r := by
    rintro a d y ⟨w,hw,z,hz,q⟩
    exact ⟨w,hw,z,(hr z).mpr ⟨u,hu,hz⟩,q⟩
  refine ⟨r,inc g ((hp _).mpr (.inl rfl)),inc h ((hp _).mpr (.inr rfl)),?_⟩
  rintro a d y ⟨w,hw,z,hz,q⟩
  obtain ⟨u,hu,t⟩ := (hr z).mp hz
  rcases (hp u).mp hu with rfl|rfl
  · exact .inl ⟨w,hw,z,t,q⟩
  · exact .inr ⟨w,hw,z,t,q⟩

private theorem joinHist (H : modelsZF E) {h : U}
    (hg : History E o k l e b g) (hh : History E o k l e b h) :
    ∃ r, History E o k l e b r ∧ Extends E g r ∧ Extends E h r := by
  obtain ⟨r,u,v,w⟩ := joinEntries H g h
  exact ⟨r,fun i x z t => (w i x z t).elim (fun p => liftValid u (hg i x z p))
    (fun p => liftValid v (hh i x z p)),u,v⟩

private theorem recordHit (H : modelsZF E) (hg : History E o k l e b g)
    (v : Valid E o k l e b g a d y) : Hit E o k l e b a d y := by
  obtain ⟨p,hp,_⟩ := pairExists E H a d
  obtain ⟨q,hq,_⟩ := pairExists E H p y
  obtain ⟨s,hs⟩ := two H q q
  obtain ⟨r,u,w,f⟩ := joinEntries H g s
  refine ⟨r,?_,w _ _ _ ⟨p,hp,q,(hs _).mpr (.inl rfl),hq⟩⟩
  intro i x z t
  apply liftValid u
  rcases f _ _ _ t with h|⟨p',hp',q',hq',h'⟩
  · exact hg _ _ _ h
  have eq := ((hs _).mp hq').elim id id
  obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ h' hq).mp eq
  obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ hp' hp).mp rfl
  exact v

private structure Root (C : BranchLimit.Branch W) where
  z : W.I
  empty : Omega.voidSet E (W.num z)
  first : ∀ i, z ≤ i
  full : ∀ x, x ∈ C.S z

namespace Root
variable (r : Root C)

private def img (i : W.I) (d : U) : C.M i := C.j (r.first i) ⟨d,r.full d⟩

private theorem compose (h : i ≤ j) (d : U) : C.j h (r.img i d) = r.img j d :=
  C.comp _ h _

private theorem mem (i : W.I) {x t : U} (h : E x t) :
    C.E i (r.img i x) (r.img i t) :=
  (C.mem_j (r.first i) _ _).mpr h

private theorem tr (i : W.I) {t : U} (h : transSet E t) :
    transSet (C.E i) (r.img i t) :=
  moveTr (r.first i) (⟨t,r.full t⟩ : C.M r.z) (fun _ hx _ hy => h _ hx _ hy)

private theorem sh (i : W.I) {t s : U} (h : Shield E t s) :
    Shield (C.E i) (r.img i t) (r.img i s) := by
  apply moveSh (C := C) (r.first i)
  intro f hf
  exact h f.val fun p hp q hq x hx =>
    hf ⟨p,r.full p⟩ hp ⟨q,r.full q⟩ hq ⟨x,r.full x⟩ hx

private def Good (b k l e : U) (i : W.I) :=
  (∀ d y, Hit E W.o k l e b (W.num i) d y ↔ y = (r.img i d).val) ∧
    ∀ x : C.M i, ∃ d, E x.val (r.img i d).val

private theorem base (H : modelsZF E) (b k l e : U) : r.Good b k l e r.z := by
  have eq (d) : (r.img r.z d).val = d := congrArg Subtype.val (C.refl _ ⟨d,r.full d⟩)
  constructor
  · intro d y
    rw [eq]
    constructor
    · rintro ⟨g,hg,hy⟩
      rcases (hg _ _ _ hy).2 with h|⟨i,_,hn,_⟩
      · exact h.2.symm
      · exact (r.empty i ((hn i).mpr (.inr rfl))).elim
    · rintro rfl
      have emp : History E W.o k l e b (W.num r.z) := by
        rintro _ _ _ ⟨_,_,q,hq,_⟩
        exact (r.empty q hq).elim
      exact recordHit H emp ⟨(W.val _).property,.inl ⟨r.empty,rfl⟩⟩
  · intro x
    obtain ⟨p,hp⟩ := two H x.val x.val
    exact ⟨p,by rw [eq]; exact (hp _).mpr (.inl rfl)⟩

omit [Nonempty U] in
private theorem predEq {x : U} (hx : E x W.o) (n : Omega.nextSet E x (W.num j))
    (hn : W.Next i j) : x = W.num i := by
  obtain ⟨m,hm⟩ := W.val.surjective ⟨x,hx⟩
  have eq : W.num m = x := congrArg Subtype.val hm
  subst x
  rcases (n _).mp ((hn _).mpr (.inr rfl)) with h|h
  · rcases (hn _).mp ((n _).mpr (.inr rfl)) with g|g
    · exact (lt_asymm ((W.lt _ _).mpr h) ((W.lt _ _).mpr g)).elim
    · exact g
  · exact h.symm

private theorem sound (Z : SetTheory.models E Core.ZFC) (law : EvaluationLaw E)
    (it : Iterates C b k l e) (hn : W.Next i j) (h : i ≤ j) (ih : r.Good b k l e i)
    (hit : Hit E W.o k l e b (W.num j) d y) : y = (r.img j d).val := by
  obtain ⟨g,hg,ent⟩ := hit
  rcases (hg _ _ _ ent).2 with hz|⟨a,ha,na,adv⟩
  · exact (hz.1 _ ((hn _).mpr (.inr rfl))).elim
  rw [predEq ha na hn] at adv
  obtain ⟨n,x,bn,hx,q⟩ := adv
  have readG {t s} (p : Entry E g (W.num i) t s) : s = (r.img i t).val :=
    (ih.1 t s).mp ⟨g,hg,p⟩
  rw [← r.compose h]
  have hx' := readG hx
  subst x
  rcases it.basic.2.2 i j hn h n bn with ⟨pad,_,idj⟩|⟨K,L,F,hk,hl,he,act⟩
  · rcases q with ⟨_,rfl⟩|⟨_,_,F,_,_,_,_,_,_,hf,_⟩
    · exact (idj _).symm
    · exact (pad ⟨F,hf⟩).elim
  · rcases q with ⟨pad,_⟩|⟨K',L',F',T,S,t,s,ck,cl,ce,ht,hs,tr,dt,sh,cut,ci⟩
    · exact (pad ⟨F,(he F).mpr rfl⟩).elim
    obtain rfl := (hk _).mp ck
    obtain rfl := (hl _).mp cl
    obtain rfl := (he _).mp ce
    obtain ⟨A⟩ := it.action i j hn n bn _ _ _ ck cl ce
    rw [readG ht] at cut ci
    rw [readG hs] at ci
    exact (( (boundedStep Z law C h _ _ _ act A).1 _ _ (r.tr i tr) cut
      (r.sh i sh) _ (r.mem i dt) _).mp ci).symm

private theorem step (Z : SetTheory.models E Core.ZFC) (law : EvaluationLaw E)
    {parent : U} (path : Path E W.o parent b) (it : Iterates C b k l e)
    (hn : W.Next i j) (ih : r.Good b k l e i) : r.Good b k l e j := by
  have H : modelsZF E := fun φ p => Z φ (.inr p)
  have h : i ≤ j := ((W.lt i j).mpr ((hn _).mpr (.inr rfl))).le
  obtain ⟨n,bn⟩ := (path.1.1.1 _).mp (W.val j).property
  have prev (x) := (ih.1 x _).mpr rfl
  have add {g d} (hg : History E W.o k l e b g)
      (adv : Advance E k l e b g (W.num i) (W.num j) d (r.img j d).val) :
      Hit E W.o k l e b (W.num j) d (r.img j d).val :=
    recordHit H hg ⟨(W.val j).property,.inr ⟨_,(W.val i).property,hn,adv⟩⟩
  suffices (∀ d, Hit E W.o k l e b (W.num j) d (r.img j d).val) ∧
      ∀ x : C.M j, ∃ d, E x.val (r.img j d).val from
    ⟨fun d _ => ⟨r.sound Z law it hn h ih,fun eq => eq.symm ▸ this.1 d⟩,this.2⟩
  rcases it.basic.2.2 i j hn h n bn with ⟨pad,eq,idj⟩|⟨K,L,F,hk,hl,he,act⟩
  · have same (x) : (r.img j x).val = (r.img i x).val := by
      rw [← r.compose h,idj]
    constructor
    · intro d
      obtain ⟨g,hg,ent⟩ := prev d
      exact add hg ⟨n,_,bn,ent,.inl ⟨pad,(same d).symm⟩⟩
    · intro x
      obtain ⟨d,hd⟩ := ih.2 ⟨x.val,by change x.val ∈ C.S i; rw [eq]; exact x.property⟩
      exact ⟨d,by rw [same]; exact hd⟩
  have ck := (hk K).mpr rfl
  have cl := (hl L).mpr rfl
  have ce := (he F).mpr rfl
  obtain ⟨A⟩ := it.action i j hn n bn _ _ _ ck cl ce
  obtain ⟨test,cover⟩ := boundedStep Z law C h _ _ _ act A
  constructor
  · intro d
    obtain ⟨c,hc⟩ := ih.2 A.B.cut
    rw [A.cut] at hc
    obtain ⟨T,tr,ct,dt⟩ := boundTwo H c d
    obtain ⟨S,sh⟩ := shieldExists H T
    have cut := r.tr i tr _ (r.mem i ct) (⟨K, A.cut ▸ A.B.cut.property⟩ : C.M i) hc
    obtain ⟨g,hg,ed⟩ := prev d
    obtain ⟨u,hu,et⟩ := prev T
    obtain ⟨v,hv,es⟩ := prev S
    obtain ⟨w,hw,ug,uu⟩ := joinHist H hg hu
    obtain ⟨m,hm,uw,uv⟩ := joinHist H hw hv
    refine add hm ⟨n,_,bn,uw _ _ _ (ug _ _ _ ed),.inr
      ⟨K,L,F,T,S,_,_,ck,cl,ce,uw _ _ _ (uu _ _ _ et),uv _ _ _ es,tr,dt,sh,cut,?_⟩⟩
    exact (test _ _ (r.tr i tr) cut (r.sh i sh) _ (r.mem i dt) _).mpr
      (congrArg Subtype.val (r.compose h d))
  · intro x
    obtain ⟨f,hf⟩ := cover x
    obtain ⟨c,hc⟩ := ih.2 f
    obtain ⟨T,tr,ct,_⟩ := boundTwo H c c
    refine ⟨T,?_⟩
    rw [← r.compose h]
    exact hf _ (r.tr i tr) (r.tr i tr _ (r.mem i ct) f hc)

private def MapAt (a d y : U) : Prop :=
  Core.satisfies E C.maps (fun t => t.elim y fun u => u.elim d fun v =>
    v.elim a fun w => w.elim (W.num r.z) C.params)

private def CheckAt (b k l e a : U) :=
  (∀ d y, Hit E W.o k l e b a d y ↔ r.MapAt a d y) ∧
  ∀ x, instanceRel E C.dom C.params a x → ∃ d y, r.MapAt a d y ∧ E x y

private theorem checkIff (b k l e : U) (i : W.I) :
    r.CheckAt b k l e (W.num i) ↔ r.Good b k l e i := by
  have map (d y) : r.MapAt (W.num i) d y ↔ y = (r.img i d).val :=
    C.mapDef (r.first i) ⟨d,r.full d⟩ y
  constructor
  · rintro ⟨p,q⟩
    refine ⟨fun d y => (p d y).trans (map d y),fun x => ?_⟩
    obtain ⟨d,y,m,h⟩ := q x.val ((C.domain i _).mpr x.property)
    exact ⟨d,by rw [← (map d y).mp m]; exact h⟩
  · rintro ⟨p,q⟩
    refine ⟨fun d y => (p d y).trans (map d y).symm,fun x hx => ?_⟩
    obtain ⟨d,h⟩ := q ⟨x,(C.domain i _).mp hx⟩
    exact ⟨d,_,(map d _).mpr rfl,h⟩

private theorem checkD (syntaxProof : historyFormulasExpected.{u}) (b k l e : U) :
    D E (fun s : Unit → U => r.CheckAt b k l e (s ())) := by
  obtain ⟨ψ,hψ⟩ := syntaxProof.1
  have hitD {α : Type} (a d y : α) :
      D E (fun s => Hit E W.o k l e b (s a) (s d) (s y)) := by
    refine ⟨Fin 8,inferInstance,ψ,
      ![.inr W.o,.inr k,.inr l,.inr e,.inr b,.inl a,.inl d,.inl y],fun s => ?_⟩
    refine Iff.trans ?_ (hψ E W.o k l e b (s a) (s d) (s y))
    apply iff_of_eq
    congr 1
    funext n
    fin_cases n <;> rfl
  have mapD {α : Type} (a d y : α) : D E (fun s => r.MapAt (s a) (s d) (s y)) := by
    refine ⟨_,inferInstance,C.maps,(fun t => t.elim (.inl y) fun u => u.elim (.inl d)
      fun v => v.elim (.inl a) fun w => w.elim (.inr (W.num r.z)) (Sum.inr ∘ C.params)),?_⟩
    intro s
    unfold MapAt
    apply iff_of_eq
    congr 1
    funext n
    rcases n with _|(_|(_|(_|n))) <;> rfl
  have domD {α : Type} (a x : α) :
      D E (fun s => instanceRel E C.dom C.params (s a) (s x)) := by
    refine ⟨_,inferInstance,C.dom,(fun t => t.elim (.inl x) fun u =>
      u.elim (.inl a) (Sum.inr ∘ C.params)),?_⟩
    intro s
    unfold instanceRel
    apply iff_of_eq
    congr 1
    funext n
    rcases n with _|(_|n) <;> rfl
  unfold CheckAt
  apply D.and
  · apply D.all
    apply D.all
    apply ExtenderTruth.Codes.iffD
    · apply hitD
    · apply mapD
  · apply D.all
    apply D.imp
    · apply domD
    · apply D.ex
      apply D.ex
      apply D.and
      · apply mapD
      · apply D.mem

end Root

/-- The induction predicate is definable for each fixed branch. It asserts
both the correctness of all hits and coverage by the images of root sets. -/
theorem historyRecovery_conditional :
    historyFormulasExpected.{u} → historyRecoveryExpected.{u} := by
  intro syntaxProof U _ E Z law W C parent b k l e path it
  have H : modelsZF E := fun φ p => Z φ (.inr p)
  have decode (x) (hx : E x W.o) : ∃ i, W.num i = x := by
    obtain ⟨i,hi⟩ := W.val.surjective ⟨x,hx⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  obtain ⟨a,ha,zero⟩ := W.omega.1.1
  obtain ⟨z,rfl⟩ := decode a ha
  have first (i) : z ≤ i := le_of_not_gt fun lt => zero _ ((W.lt _ _).mp lt)
  let r : Root C := ⟨z,zero,first,it.basic.2.1 z zero⟩
  obtain ⟨_,φ,v,hφ⟩ := Reflection.one (P := r.CheckAt b k l e) (r.checkD syntaxProof b k l e)
  have all : ∀ x, E x W.o → r.CheckAt b k l e x := by
    refine indBy H W.omega _ φ v hφ ?_ ?_
    · intro x hx
      rw [voidEq H hx r.empty]
      exact (r.checkIff _ _ _ _ _).mpr (r.base H b k l e)
    · intro x y hx next ih
      obtain ⟨i,rfl⟩ := decode x hx
      obtain ⟨j,rfl⟩ := decode y (closeNext H W.omega.1 hx next)
      exact (r.checkIff _ _ _ _ j).mpr (r.step Z law path it next
        ((r.checkIff _ _ _ _ i).mp ih))
  intro i
  obtain ⟨hit,cover⟩ := (r.checkIff _ _ _ _ i).mp (all _ (W.val i).property)
  ext x
  constructor
  · rintro ⟨d,y,p,h⟩
    rw [(hit d y).mp p] at h
    exact C.trans i _ (r.img i d).property _ h
  · intro hx
    obtain ⟨d,h⟩ := cover ⟨x,hx⟩
    exact ⟨d,_,(hit d _).mpr rfl,h⟩

end PC2D1.FND06.BranchTables.Internal

universe v8_closure_caaedc33c78619d9_u0
theorem _root_.«PC2D1».«FND06».«BranchTables».«Internal».«historyRecovery» : _root_.«PC2D1».«FND06».«BranchTables».«Internal».«historyRecoveryExpected».{v8_closure_caaedc33c78619d9_u0} :=
  @_root_.«PC2D1».«FND06».«BranchTables».«Internal».«historyRecovery_conditional».{v8_closure_caaedc33c78619d9_u0} (@_root_.«PC2D1».«FND06».«BranchTables».«Internal».«historyFormulas».{v8_closure_caaedc33c78619d9_u0})
