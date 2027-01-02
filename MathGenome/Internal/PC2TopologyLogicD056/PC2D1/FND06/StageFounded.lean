import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.StageFounded
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09b1
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09a2
import Batteries.Tactic.OpenPrivate

open JointFoundations.FND02 JointFoundations.FND02.Core
universe u
namespace PC2D1.FND06.StageFounded
open InternalIteration InternalEvaluation Reflection ExtenderTruth.Codes
open private minimal from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09b1
open private extendGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

variable {M : Type u} [Nonempty M] {E : M → M → Prop} {o t i j b p q a k r g : M}
/-- Two internal enumerations of pairs cannot move a code downward. -/
private theorem noDrop (H : modelsZF E) (hp : Coding E p a) (hq : Coding E q a)
    {x y z w : M} (hx : E x a) (hy : E y a) (hz : Pair E p x y z)
    (hw : Pair E q x y w) : ¬ E w z := by
  intro lt
  let Bad := fun z => ∃ x y w, E x a ∧ E y a ∧ Pair E p x y z ∧ Pair E q x y w ∧ E w z
  have d : D E (fun s : Unit → M => Bad (s ())) := by
    unfold Bad
    apply D.ex
    apply D.ex
    apply D.ex
    apply D.and
    · apply memC
    apply D.and
    · apply memC
    apply D.and
    · apply joinD
    apply D.and
    · apply joinD
    apply D.mem
  obtain ⟨u,_,⟨l,m,v,hl,hm,hu,hv,lt'⟩,mn⟩ := minimal H a Bad d
    ⟨z,hp.2.2.2.1 _ _ _ hx hy hz,x,y,w,hx,hy,hz,hw,lt⟩
  have va := hq.2.2.2.1 _ _ _ hl hm hv
  obtain ⟨c,e,hc,he,vc⟩ := hp.2.2.1 _ va
  obtain ⟨f,hf,_⟩ := hq.2.1 _ _ hc he
  have before := (hp.2.2.2.2 _ _ _ _ _ _ hc he hl hm vc hu).2.mp lt'
  exact mn v lt' va ⟨c,e,f,hc,he,vc,hf,(hq.2.2.2.2 _ _ _ _ _ _ hc he hl hm hf hv).2.mpr before⟩

theorem changePair (H : modelsZF E) (hp : Coding E p a) (hq : Coding E q a)
    {x y z : M} (hx : E x a) (hy : E y a) (hz : Pair E p x y z) : Pair E q x y z := by
  obtain ⟨w,hw,_⟩ := hq.2.1 _ _ hx hy
  rcases hp.1.2.2.2.1 _ (hp.2.2.2.1 _ _ _ hx hy hz) _ (hq.2.2.2.1 _ _ _ hx hy hw)
    with eq | l | l
  · exact eq.symm ▸ hw
  · exact (noDrop H hq hp hx hy hw hz l).elim
  · exact (noDrop H hp hq hx hy hz hw l).elim

variable {S P : Set M} {x y z f h l d c : M}
private abbrev Frag (E : M → M → Prop) (S : Set M) := SetTheory.transitiveModel E S {Core.emptySetAx, Core.pairingAx, Core.unionAx}

omit [Nonempty M] in
private theorem twoIn (F : Frag E S) (hx : x ∈ S) (hy : y ∈ S) :
    ∃ w, w ∈ S ∧ twoSet E x y w := by
  let : Nonempty S := F.1.to_subtype
  let R := fun x y : S => E x.val y.val
  obtain ⟨w,hw⟩ := (pairingSemantics R).mp (F.2.2 _ (by simp)) ⟨x,hx⟩ ⟨y,hy⟩
  refine ⟨w,w.property,fun v => ⟨fun hv => ?_,?_⟩⟩
  · exact ((hw ⟨v,F.2.1 _ _ hv w.property⟩).mp hv).imp (congrArg Subtype.val) (congrArg Subtype.val)
  · rintro (rfl|rfl)
    · exact (hw ⟨_,hx⟩).mpr (.inl rfl)
    · exact (hw ⟨_,hy⟩).mpr (.inr rfl)

private theorem appendIn (H : modelsZF E) (F : Frag E S) (hf : f ∈ S) (hi : i ∈ S)
    (hx : x ∈ S) (ap : Omega.appended E f i x g) : g ∈ S := by
  let : Nonempty S := F.1.to_subtype
  let R := fun x y : S => E x.val y.val
  obtain ⟨s,ss,hs⟩ := twoIn F hi hi
  obtain ⟨u,su,hu⟩ := twoIn F hi hx
  obtain ⟨v,sv,hv⟩ := twoIn F ss su
  have kv : kuratowski E i x v := ⟨s,hs,u,hu,hv⟩
  obtain ⟨w,sw,hw⟩ := twoIn F sv sv
  obtain ⟨b,sb,hb⟩ := twoIn F hf sw
  obtain ⟨m,hm⟩ := (unionSemantics R).mp (F.2.2 _ (by simp)) ⟨b,sb⟩
  suffices g = m.val by rw [this]; exact m.property
  apply extSet H
  intro t
  rw [ap]
  constructor
  · rintro (ht|ht)
    · exact (hm ⟨t,F.2.1 _ _ ht hf⟩).mpr ⟨⟨f,hf⟩,(hb _).mpr (.inl rfl),ht⟩
    · rw [(pairExists E H i x).unique ht kv]
      exact (hm ⟨v,sv⟩).mpr ⟨⟨w,sw⟩,(hb _).mpr (.inr rfl),(hw _).mpr (.inl rfl)⟩
  · intro ht
    obtain ⟨⟨a,_⟩,ha,ht'⟩ := (hm ⟨t,F.2.1 _ _ ht m.property⟩).mp ht
    change E t a at ht'
    rcases (hb a).mp ha with rfl|rfl
    · exact .inl ht'
    · exact .inr (((hw _).mp ht').elim (fun e => e.symm ▸ kv) (fun e => e.symm ▸ kv))


omit [Nonempty M] in
private theorem valEq (hf : graphOn E f d) (u : graphValue E f i x)
    (v : graphValue E f i y) : x = y :=
  (hf.1.2 i ((hf.1.1 i).mpr ⟨_,u⟩)).unique u v

private theorem add (H : modelsZF E) (F : Frag E S) (hf : f ∈ S) (hi : i ∈ S)
    (hx : x ∈ S) (gf : Into E f i a) (ha : E x a) (n : Next E i j) :
    ∃ g, g ∈ S ∧ Into E g j a ∧ graphValue E g i x ∧
      ∀ u v, graphValue E f u v → graphValue E g u v := by
  obtain ⟨g,ap,gg⟩ := extendGraph H gf.1 n x
  obtain ⟨w,hw⟩ := (pairExists E H i x).exists
  refine ⟨g,appendIn H F hf hi hx ap,⟨gg,?_⟩,⟨w,(ap w).mpr (.inr hw),hw⟩,?_⟩
  · rintro u v ⟨b,hb,kb⟩
    rcases (ap b).mp hb with h|h
    · exact gf.2 _ _ ⟨_,h,kb⟩
    · exact (ChangeBase.pairUnique h kb).2 ▸ ha
  · rintro u v ⟨b,hb,kb⟩
    exact ⟨b,(ap b).mpr (.inl hb),kb⟩

private structure Digits (E : M → M → Prop) (o z i j l : M) : Prop where
  ho : Omega.leastInductive E o
  hz : Zero E z
  ni : Next E z i
  nj : Next E i j
  nl : Next E j l
  zo : E z o
  io : E i o
  jo : E j o
  lo : E l o

private theorem twoGraph (H : modelsZF E) (F : Frag E S) (so : o ∈ S)
    (N : Digits E o z i j l) (sx : x ∈ S) (sy : y ∈ S) (ax : E x a) (ay : E y a) :
    ∃ t, t ∈ S ∧ Into E t j a ∧ graphValue E t z x ∧ graphValue E t i y := by
  have sz := F.2.1 _ _ N.zo so
  have empty : Into E z z a := by
    have no (u v) : ¬ graphValue E z u v := fun ⟨w,h,_⟩ => N.hz w h
    exact ⟨⟨⟨fun u => iff_of_false (N.hz u) (fun ⟨v,h⟩ => no u v h),
      fun u h => (N.hz u h).elim⟩,fun u h => (N.hz u h).elim⟩,fun u v h => (no u v h).elim⟩
  obtain ⟨b,sb,gb,hb,_⟩ := add H F sz sz sx empty ax N.ni
  obtain ⟨t,st,gt,ht,keep⟩ := add H F sb (F.2.1 _ _ N.io so) sy gb ay N.nj
  exact ⟨t,st,gt,keep _ _ hb,ht⟩

private theorem tupleTwo (H : modelsZF E) (F : Frag E S) (so : o ∈ S)
    (N : Digits E o z i j l) (sa : a ∈ S) (C : Coding E p a)
    (ax : E x a) (ay : E y a) (pair : Pair E p x y b) :
    ∃ t c, t ∈ S ∧ c ∈ S ∧ Into E t j a ∧ Fold E p a t j c ∧ graphValue E c i b ∧
      graphValue E t z x ∧ graphValue E t i y := by
  have ab := C.2.2.2.1 _ _ _ ax ay pair
  obtain ⟨t,st,gt,tx,ty⟩ := twoGraph H F so N (F.2.1 _ _ ax sa) (F.2.1 _ _ ay sa) ax ay
  obtain ⟨c,sc,gc,cx,cb⟩ := twoGraph H F so N (F.2.1 _ _ ax sa) (F.2.1 _ _ ab sa) ax ab
  refine ⟨t,c,st,sc,gt,⟨gc,?_⟩,cb,tx,ty⟩
  intro m hm
  rcases (N.nj m).mp hm with h|rfl
  · rcases (N.ni m).mp h with h|rfl
    · exact (N.hz _ h).elim
    exact ⟨x,x,tx,cx,fun _ => rfl,fun u nu => (N.hz _ ((nu u).mpr (.inr rfl))).elim⟩
  refine ⟨y,b,ty,cb,fun hi => (hi _ ((N.ni z).mpr (.inr rfl))).elim,?_⟩
  intro u nu
  obtain rfl := Factor.Tree.prevUnique H N.ho N.io nu N.ni
  exact ⟨_,cx,pair⟩

private theorem tupleThree (H : modelsZF E) (F : Frag E S) (so : o ∈ S)
    (N : Digits E o z i j l) (sa : a ∈ S) (C : Coding E p a)
    (ax : E x a) (ay : E y a) (ad : E d a) (pair : Pair E p x y b) (last : Pair E p b d h) :
    ∃ t, t ∈ S ∧ Tuple E p a l t h ∧ graphValue E t i y ∧ graphValue E t j d := by
  obtain ⟨t,c,st,sc,gt,fc,cb,_,ty⟩ := tupleTwo H F so N sa C ax ay pair
  have ah := C.2.2.2.1 _ _ _ (C.2.2.2.1 _ _ _ ax ay pair) ad last
  have sj := F.2.1 _ _ N.jo so
  obtain ⟨u,su,gu,ud,ku⟩ := add H F st sj (F.2.1 _ _ ad sa) gt ad N.nl
  obtain ⟨v,_,gv,vh,kv⟩ := add H F sc sj (F.2.1 _ _ ah sa) fc.1 ah N.nl
  refine ⟨u,su,⟨gu,v,j,N.nl,⟨gv,?_⟩,vh⟩,ku _ _ ty,ud⟩
  intro m hm
  rcases (N.nl m).mp hm with h'|rfl
  · obtain ⟨w,e,tw,ce,ze,s⟩ := fc.2 _ h'
    refine ⟨w,e,ku _ _ tw,kv _ _ ce,ze,fun n hn => ?_⟩
    obtain ⟨q,hq,eq⟩ := s n hn
    exact ⟨_,kv _ _ hq,eq⟩
  refine ⟨_,_,ud,vh,fun hj => (hj _ ((N.nj i).mpr (.inr rfl))).elim,?_⟩
  intro n hn
  obtain rfl := Factor.Tree.prevUnique H N.ho N.jo hn N.nj
  exact ⟨_,kv _ _ cb,last⟩

private def Check (E : M → M → Prop) (p k f h X : M) :=
  ∀ u v w m n, E u k → E v k → E w k → Pair E p u v m → Pair E p m w n → E n X →
    ∃ x y, graphValue E h w x ∧ graphValue E f v y ∧ E x y

private theorem test (H : modelsZF E) (F : Frag E S) (N : Digits E o z i j l)
    (L : Legal E S P o k r g) (pk : Coding E p k) (pr : Coding E p r)
    {m n : M} (ux : E x r) (va : E a r) (wb : E b r)
    (e : Pair E p x a m) (e' : Pair E p m b n) (atom : Atom E p k g E h b f a) :
    ∃ X Y, graphValue E g X Y ∧ E n Y ∧ Check E p k f h X := by
  obtain ⟨sk,sr,_,_,_,_,⟨_,orr,_⟩,q,_,qk,qr,pres,_⟩ := L
  have so := F.2.1 _ _ orr sr
  have ji := (N.nj i).mpr (.inr rfl)
  have lj := (N.nl j).mpr (.inr rfl)
  have li := (N.nl i).mpr (.inl ji)
  obtain ⟨s,ss,gs,sz,si⟩ := twoGraph H F so N (F.2.1 _ _ N.jo so) (F.2.1 _ _ N.io so) lj li
  obtain ⟨A,B,w,gv,bw,hit,bin⟩ := atom
  obtain ⟨X,Y,xy,sub,sub'⟩ :=
    ((pres.2.2.2.2.2.2 _ _ gv).2.2 j N.jo (fun h => h i ji)).1 l s N.lo ss gs
  refine ⟨X,Y,xy,?_,?_⟩
  · obtain ⟨t,st,tt,ta,tb⟩ := tupleThree H F so N sr qr ux va wb
      (changePair H pr qr ux va e) (changePair H pr qr (pr.2.2.2.1 _ _ _ ux va e) wb e')
    obtain ⟨u,c,su,_,gu,fc,cw,ub,ua⟩ := tupleTwo H F so N sr qr wb va (changePair H pr qr wb va bw)
    refine (sub' t n st tt).mpr ⟨u,w,su,⟨gu,c,i,N.nj,fc,cw⟩,hit,?_⟩
    intro v d y sv ty
    rcases (N.nj v).mp ((gs.1.1.1 v).mpr ⟨_,sv⟩) with hv|rfl
    · rcases (N.ni v).mp hv with hv|rfl
      · exact (N.hz _ hv).elim
      obtain rfl := valEq gs.1 sv sz
      exact valEq tt.1.1 tb ty ▸ ub
    obtain rfl := valEq gs.1 sv si
    exact valEq tt.1.1 ta ty ▸ ua
  intro u v d M' n' hu hv hd hp hp' hn
  obtain ⟨t,st,tt,tv,td⟩ := tupleThree H F so N sk qk hu hv hd
    (changePair H pk qk hu hv hp) (changePair H pk qk (pk.2.2.2.1 _ _ _ hu hv hp) hd hp')
  obtain ⟨s',w',_,⟨gs',c,j',nj',fc,cw⟩,hw,read⟩ := (sub t n' st tt).mp hn
  have ej := Factor.Tree.prevUnique H N.ho N.jo nj' N.nj
  subst j'
  have zi := (N.ni z).mpr (.inr rfl)
  obtain ⟨x₀,y₀,hx,hy,zy,_⟩ := fc.2 z ((N.nj z).mpr (.inl zi))
  obtain ⟨x₁,y₁,hx',hy',_,step⟩ := fc.2 i ji
  obtain ⟨v',cv',pv⟩ := step z N.ni
  have ed := valEq gs'.1 hx (read _ _ _ sz td)
  have ev := valEq gs'.1 hx' (read _ _ _ si tv)
  have ed' := (valEq fc.1.1 cv' hy).trans ((zy N.hz).trans ed)
  have ew := valEq fc.1.1 hy' cw
  rw [ed',ev,ew] at pv
  exact (bin _ _ _ hd hv (changePair H qk pk hd hv pv)).mp hw

open Factor.Tree
private def State (E : M → M → Prop) (t f a c : M) :=
  ∃ w, kuratowski E c w t ∧ kuratowski E f a w

private theorem stateD {α : Type} (t f a c : α) :
    D E (fun s => State E (s t) (s f) (s a) (s c)) := by
  unfold State
  repeat' first | apply pairD | apply D.and | apply D.ex

omit [Nonempty M] in
private theorem uniqueState {v w : M} (s : State E t f a c) (s' : State E t h v w) :
    f = h ∧ a = v ∧ c = w := by
  obtain ⟨u,hu,ku⟩ := s
  obtain ⟨u',hu',ku'⟩ := s'
  obtain ⟨ec,eu⟩ := ChangeBase.pairUnique hu hu'
  subst u'
  exact ⟨(ChangeBase.pairUnique ku ku').1,(ChangeBase.pairUnique ku ku').2,ec⟩

/-- Iterate on pairs of the running seed code and the current representative. -/
private def Move (E : M → M → Prop) (p k g t u : M) :=
  ∃ f a c h b d, State E t f a c ∧ State E u h b d ∧ Pair E p c b d ∧ Atom E p k g E h b f a

private theorem atomD {α : Type} (p k g : M) (h b f a : α) :
    D E (fun s => Atom E p k g E (s h) (s b) (s f) (s a)) := by
  unfold Atom Binary
  repeat' first | apply joinD | apply graphC | apply graphD | apply memC | apply D.mem |
    apply D.and | apply D.ex | apply D.all | apply D.imp | apply iffD

private abbrev Idx (E : M → M → Prop) (o : M) := {u // E u o}
private structure Chain (E : M → M → Prop) (o p k r g T : M)
    (F A C : Idx E o → M) : Prop where
  graph : graphOn E T o
  rows : ∀ i, ∃ t, graphValue E T i.val t ∧ State E t (F i) (A i) (C i)
  valid : ∀ i, graphOn E (F i) k ∧ E (A i) r ∧ E (C i) r
  start : ∀ i, Zero E i.val → C i = A i
  step : ∀ i j, Next E i.val j.val →
    Pair E p (C i) (A j) (C j) ∧ Atom E p k g E (F j) (A j) (F i) (A i)

private theorem chain (H : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    (ho : Omega.leastInductive E o) (pr : Coding E p r) (bad : ¬ Founded E P p k r g) :
    ∃ T F A C, Chain E o p k r g T F A C := by
  unfold Founded at bad
  push Not at bad
  obtain ⟨B,cov,⟨w,hw⟩,down⟩ := bad
  obtain ⟨D',prod⟩ := (existsProduct E H r B).exists
  let R := fun t u => E u D' ∧ Move E p k g t u
  have dr : Def₂ E R := by
    intro α t u
    unfold R Move
    repeat' first | apply atomD | apply stateD | apply joinD | apply memC | apply D.and | apply D.ex
  have tot (t) (ht : E t D') : ∃ u, R t u := by
    obtain ⟨c,hc,v,hv,kv⟩ := (prod _).mp ht
    obtain ⟨f,a,_,ka⟩ := cov _ hv
    obtain ⟨h,b,v',hv',kb,atom⟩ := down f a v hv ka
    obtain ⟨h',b',valid,kb'⟩ := cov _ hv'
    obtain ⟨eh,eb⟩ := ChangeBase.pairUnique kb' kb
    subst h' b'
    obtain ⟨d,ed,_⟩ := pr.2.1 _ _ hc valid.2.2
    obtain ⟨u,ku⟩ := (pairExists E H d v').exists
    exact ⟨u,(prod _).mpr ⟨_,pr.2.2.2.1 _ _ _ hc valid.2.2 ed,_,hv',ku⟩,
      f,a,c,h,b,d,⟨_,kv,ka⟩,⟨_,ku,kb⟩,ed,atom⟩
  obtain ⟨f,a,va,kw⟩ := cov _ hw
  obtain ⟨s,ks⟩ := (pairExists E H a w).exists
  obtain ⟨m,gm,em⟩ := select H ac D' R dr tot
  obtain ⟨T,gt,et⟩ := D01_09a1.iterate H ho gm (fun _ _ e => (em _ _ e).1)
    ((prod s).mpr ⟨a,va.2.2,w,hw,ks⟩)
  have row (i : Idx E o) : ∃ f a c, (graphOn E f k ∧ E a r ∧ E c r) ∧
      ∃ t, graphValue E T i.val t ∧ State E t f a c := by
    obtain ⟨t,ht⟩ := (gt.1.1 _).mp i.property
    obtain ⟨c,hc,v,hv,kv⟩ := (prod _).mp (et _ _ ht).1
    obtain ⟨h,b,valid,kb⟩ := cov _ hv
    exact ⟨h,b,c,⟨valid.2.1,valid.2.2,hc⟩,t,ht,v,kv,kb⟩
  choose F A C spec using row
  refine ⟨T,F,A,C,gt,fun i => (spec i).2,fun i => (spec i).1,?_,?_⟩
  · intro i zi
    obtain ⟨t,ht,st⟩ := (spec i).2
    have e := (et _ _ ht).2.1 zi
    subst t
    obtain ⟨_,ea,ec⟩ := uniqueState st ⟨w,ks,kw⟩
    exact ec.trans ea.symm
  intro i j n
  obtain ⟨t,ht,st⟩ := (spec i).2
  obtain ⟨u,hu,su⟩ := (spec j).2
  obtain ⟨f',a',c',h,b,d,s₁,s₂,e,atom⟩ := (em _ _ ((et _ _ hu).2.2 _ n _ ht)).2
  obtain ⟨ef,ea,ec⟩ := uniqueState s₁ st
  obtain ⟨eh,eb,ed⟩ := uniqueState s₂ su
  subst f' a' c' h b d
  exact ⟨e,atom⟩

variable {T : M} {F A C : Idx E o → M}
private def Lists (E : M → M → Prop) (o t : M) (F : Idx E o → M) :=
  graphOn E t o ∧ ∀ i, graphValue E t i.val (F i)

private theorem listOf (H : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    (R : M → M → Prop) (dr : Def₂ E R) (ex : ∀ i : Idx E o, ∃ y, R i.val y)
    (eq : ∀ i : Idx E o, ∀ y, R i.val y → y = F i) : ∃ t, Lists E o t F := by
  obtain ⟨t,gt,et⟩ := select H ac o R dr (fun i hi => ex ⟨i,hi⟩)
  refine ⟨t,gt,fun i => ?_⟩
  obtain ⟨y,hy⟩ := (gt.1.1 _).mp i.property
  exact (eq i y (et _ _ hy)) ▸ hy

private theorem lists (H : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    (ch : Chain E o p k r g T F A C) :
    (∃ f, Lists E o f F) ∧ (∃ a, Lists E o a A) ∧ (∃ c, Lists E o c C) := by
  have eq (i : Idx E o) (u f a c) (v : graphValue E T i.val u) (s : State E u f a c) :
      f = F i ∧ a = A i ∧ c = C i := by
    obtain ⟨t,ht,st⟩ := ch.rows i
    have e := valEq ch.graph v ht
    subst u
    exact uniqueState s st
  refine ⟨listOf H ac (fun i f => ∃ u a c, graphValue E T i u ∧ State E u f a c) ?_ ?_ ?_,
    listOf H ac (fun i a => ∃ u f c, graphValue E T i u ∧ State E u f a c) ?_ ?_ ?_,
    listOf H ac (fun i c => ∃ u f a, graphValue E T i u ∧ State E u f a c) ?_ ?_ ?_⟩
  · intro α i f
    repeat' first | apply graphC | apply stateD | apply D.ex | apply D.and
  · intro i
    obtain ⟨u,v,s⟩ := ch.rows i
    exact ⟨_,u,_,_,v,s⟩
  · rintro i f ⟨u,a,c,v,s⟩
    exact (eq i u f a c v s).1
  · intro α i a
    repeat' first | apply graphC | apply stateD | apply D.ex | apply D.and
  · intro i
    obtain ⟨u,v,s⟩ := ch.rows i
    exact ⟨_,u,_,_,v,s⟩
  · rintro i a ⟨u,f,c,v,s⟩
    exact (eq i u f a c v s).2.1
  · intro α i c
    repeat' first | apply graphC | apply stateD | apply D.ex | apply D.and
  · intro i
    obtain ⟨u,v,s⟩ := ch.rows i
    exact ⟨_,u,_,_,v,s⟩
  · rintro i c ⟨u,f,a,v,s⟩
    exact (eq i u f a c v s).2.2

private theorem predMem (H : modelsZF E) (ho : Omega.leastInductive E o)
    (hj : E j o) (n : Next E i j) : E i o :=
  (omegaOrder _ H _ ho).1 _ hj _ ((n i).mpr (.inr rfl))

omit [Nonempty M] in
private theorem listInto (v : Lists E o t F) (h : ∀ i, E (F i) r) : Into E t o r := by
  refine ⟨v.1,fun i y hy => ?_⟩
  let j : Idx E o := ⟨i,(v.1.1.1 i).mpr ⟨y,hy⟩⟩
  exact valEq v.1 (v.2 j) hy ▸ h j

/-- At indices with two predecessors test the last two values for descent.
The first two tests can be the entire critical ordinal. -/
private def TestAt (E : M → M → Prop) (p k g f c m X : M) :=
  (∀ w, E w X → E w k) ∧
  (∃ n Y, graphValue E c m n ∧ graphValue E g X Y ∧ E n Y) ∧
  ∀ j i, Omega.nextSet E j m → Omega.nextSet E i j → ∀ u v,
    graphValue E f j u → graphValue E f m v → Check E p k u v X

private theorem checkD {α : Type} (p k : M) (u v X : α) :
    D E (fun s => Check E p k (s u) (s v) (s X)) := by
  unfold Check
  repeat' first | apply memC | apply D.mem | apply joinD | apply graphD |
    apply D.and | apply D.imp | apply D.ex | apply D.all

private theorem tests (H : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    (frag : Frag E S) (N : Digits E o z i j l) (L : Legal E S P o k r g)
    (pk : Coding E p k) (pr : Coding E p r) (ch : Chain E o p k r g T F A C)
    (lf : Lists E o f F) (lc : Lists E o c C) :
    ∃ B, graphOn E B o ∧ ∀ m X, graphValue E B m X → TestAt E p k g f c m X := by
  apply select H ac
  · intro α m X
    unfold TestAt
    repeat' first | apply checkD | apply nextD | apply graphC | apply memC | apply D.mem |
      apply D.and | apply D.imp | apply D.ex | apply D.all
  intro m hm
  let M' : Idx E o := ⟨m,hm⟩
  have legal := L
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,pres,_⟩ := L
  by_cases tail : ∃ u v, Next E u m ∧ Next E v u
  · obtain ⟨u,v,nu,nv⟩ := tail
    let U : Idx E o := ⟨u,predMem H N.ho hm nu⟩
    let V : Idx E o := ⟨v,predMem H N.ho U.property nv⟩
    obtain ⟨e,atom⟩ := ch.step U M' nu
    obtain ⟨X,Y,xy,hit,ok⟩ := test H frag N legal pk pr (ch.valid V).2.2
      (ch.valid U).2.1 (ch.valid M').2.1 (ch.step V U nv).1 e atom
    obtain ⟨d,dom,gg⟩ := pres.1
    refine ⟨X,((dom X).mp ((gg.1.1 _).mpr ⟨_,xy⟩)).2,⟨_,_,lc.2 M',xy,hit⟩,?_⟩
    intro j' i' nj' _ a b ha hb
    have ej := prevUnique H N.ho hm nj' nu
    subst j'
    rw [valEq lf.1 ha (lf.2 U),valEq lf.1 hb (lf.2 M')]
    exact ok
  exact ⟨k,fun _ h => h,⟨_,_,lc.2 M',pres.2.2.1,(ch.valid M').2.2⟩,
    fun u v nu nv => (tail ⟨u,v,nu,nv⟩).elim⟩

private theorem meet (H : modelsZF E) (ho : Omega.leastInductive E o)
    (ch : Chain E o p k r g T F A C) (la : Lists E o a A) (lc : Lists E o c C)
    {B : M} (gb : graphOn E B o)
    (ok : ∀ m X, graphValue E B m X → TestAt E p k g f c m X) :
    Meets E (fun _ => True) o p r B (fun X y => ∃ Y, graphValue E g X Y ∧ E y Y) := by
  refine ⟨a,c,trivial,trivial,listInto la (fun i => (ch.valid i).2.1),
    ⟨listInto lc (fun i => (ch.valid i).2.2),?_⟩,?_⟩
  · intro i hi
    let I : Idx E o := ⟨i,hi⟩
    refine ⟨_,_,la.2 I,lc.2 I,ch.start I,fun j nj => ?_⟩
    let J : Idx E o := ⟨j,predMem H ho hi nj⟩
    exact ⟨_,lc.2 J,(ch.step J I nj).1⟩
  intro i hi
  obtain ⟨X,hX⟩ := (gb.1.1 _).mp hi
  obtain ⟨n,Y,cn,xy,hy⟩ := (ok _ _ hX).2.1
  exact ⟨_,_,hX,cn,Y,xy,hy⟩

private def ValueAt (E : M → M → Prop) (f a i y : M) :=
  ∃ u v, graphValue E f i u ∧ graphValue E a i v ∧ graphValue E u v y

private theorem descend (H : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    (ho : Omega.leastInductive E o) (ch : Chain E o p k r g T F A C) (lf : Lists E o f F)
    {B : M} (ok : ∀ m X, graphValue E B m X → TestAt E p k g f c m X)
    (sol : Meets E (fun _ => True) o p k B (fun X y => E y X)) : False := by
  obtain ⟨s,d,_,_,gs,fd,hits⟩ := sol
  have dr : Def₂ E (ValueAt E f s) := by
    intro α i y
    unfold ValueAt
    repeat' first | apply graphC | apply graphD | apply D.ex | apply D.and
  have tot (i) (hi : E i o) : ∃ y, ValueAt E f s i y := by
    let I : Idx E o := ⟨i,hi⟩
    obtain ⟨v,hv⟩ := (gs.1.1.1 i).mp hi
    obtain ⟨y,hy⟩ := ((ch.valid I).1.1.1 v).mp (gs.2 _ _ hv)
    exact ⟨y,_,_,lf.2 I,hv,hy⟩
  obtain ⟨b,gb,eb⟩ := select H ac o _ dr tot
  have eval (i : Idx E o) {v y} (sv : graphValue E s i.val v) (fy : graphValue E (F i) v y) :
      graphValue E b i.val y := by
    obtain ⟨w,bw⟩ := (gb.1.1 _).mp i.property
    obtain ⟨u,v',fu,sv',uw⟩ := eb _ _ bw
    rw [valEq lf.1 fu (lf.2 i),valEq gs.1 sv' sv] at uw
    exact valEq (ch.valid i).1 uw fy ▸ bw
  obtain ⟨R,hr⟩ := (existsRange E H b).exists
  let tail := fun y => ∃ j i, graphValue E b j y ∧ Omega.nextSet E i j
  have dt : D E (fun s : Unit → M => tail (s ())) := by
    unfold tail
    repeat' first | apply nextD | apply graphC | apply D.ex | apply D.and
  obtain ⟨z,hz,_⟩ := ho.1.1
  obtain ⟨u,hu,nu⟩ := ho.1.2 _ hz
  obtain ⟨w,bw⟩ := (gb.1.1 _).mp hu
  obtain ⟨y,_,⟨j,i,by',nj⟩,mn⟩ := minimal H R tail dt
    ⟨w,(hr w).mpr ⟨_,bw⟩,u,z,bw,nu⟩
  have hj := (gb.1.1 j).mpr ⟨y,by'⟩
  obtain ⟨m,hm,nm⟩ := ho.1.2 _ hj
  let J : Idx E o := ⟨j,hj⟩
  let K : Idx E o := ⟨m,hm⟩
  obtain ⟨X,n,bx,dn,hit⟩ := hits m hm
  have check := (ok _ _ bx).2.2 j i nm nj _ _ (lf.2 J) (lf.2 K)
  obtain ⟨v,l,sv,dl,_,step⟩ := fd.2 j hj
  obtain ⟨u',du,pair⟩ := step i nj
  obtain ⟨w',n',sw,dn',_,step'⟩ := fd.2 m hm
  obtain ⟨l',dl',pair'⟩ := step' j nm
  rw [valEq fd.1.1 dl' dl,valEq fd.1.1 dn' dn] at pair'
  obtain ⟨x,y',hx,hy,lt⟩ := check _ _ _ _ _ (fd.1.2 _ _ du)
    (gs.2 _ _ sv) (gs.2 _ _ sw) pair pair' hit
  rw [valEq gb (eval J sv hy) by'] at lt
  have bx' := eval K sw hx
  exact mn x lt ((hr x).mpr ⟨_,bx'⟩) ⟨m,j,bx',nm⟩

theorem result_conditional : Expected.result.{u} := by
  intro V _ E Z o ho S P p k r g L pk pr complete frag
  have H : modelsZF E := fun σ h => Z σ (.inr h)
  have ac := Z _ (.inl rfl)
  by_contra bad
  obtain ⟨T,F,A,C,ch⟩ := chain H ac ho pr bad
  obtain ⟨⟨f,lf⟩,⟨a,la⟩,⟨c,lc⟩⟩ := lists H ac ch
  obtain ⟨z,hz,ez⟩ := ho.1.1
  obtain ⟨i,hi,ni⟩ := ho.1.2 _ hz
  obtain ⟨j,hj,nj⟩ := ho.1.2 _ hi
  obtain ⟨l,hl,nl⟩ := ho.1.2 _ hj
  have N : Digits E o z i j l := ⟨ho,ez,ni,nj,nl,hz,hi,hj,hl⟩
  obtain ⟨B,gb,ok⟩ := tests H ac frag N L pk pr ch lf lc
  exact descend H ac ho ch lf ok (complete B trivial gb (fun _ _ h => (ok _ _ h).1)
    (meet H ho ch la lc gb ok))

end PC2D1.FND06.StageFounded

universe v8_closure_1ed7666d2e4d4045_u0
theorem _root_.«PC2D1».«FND06».«StageFounded».«result» : _root_.«PC2D1».«FND06».«StageFounded».«Expected».«result».{v8_closure_1ed7666d2e4d4045_u0} :=
  @_root_.«PC2D1».«FND06».«StageFounded».«result_conditional».{v8_closure_1ed7666d2e4d4045_u0}
