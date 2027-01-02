import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C06_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.OrdinalLabels
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ReplyTransfer
import Batteries.Tactic.OpenPrivate

universe u
namespace PC2D1.FND06.Erasure
open JointFoundations.FND02 JointFoundations.FND02.Core Core.Omega Core.Recursion
open InternalPlays.Meaning InternalTrees Recode
open private satAll satEx satImp satIff satAnd satNot satMem satEmpty satSucc satGraph satVal satPair satRestr from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalPlays
open private indBy cut restrOn valSub voidEq nextEq closeNext restrOfSub from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
variable {M : Type u} [Nonempty M] {E : M → M → Prop}
  {w a t b p q D V S B k A T n s x R f r y m z : M}
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

private def annotation (E : M → M → Prop) (w p x f i z : M) :=
  ∃ d y, graphValue E x i d ∧ kuratowski E d y z ∧
    (E i p → ∃ m, E m w ∧ nextSet E i m ∧ isRestriction E f m y) ∧
    (¬ E i p → voidSet E y)

private def possible (E : M → M → Prop) (w p D V S B n s z : M) :=
  ∃ x R f r u, E x D ∧ isRestriction E x n s ∧ graphValue E V x R ∧
    Embeds E n R B f ∧ Lift E w p n s f r ∧ E r S ∧ E u S ∧
    child E w n r u ∧ graphValue E u n z

private def allowed (E : M → M → Prop) (w p D V S B v : M) :=
  ∀ s n, E n w → child E w n s v → ∀ z, possible E w p D V S B n s z →
    ∃ d y, graphValue E v n d ∧ kuratowski E d y z ∧ voidSet E y

private def annotationF {α : Type} (w p x f i z : α) : Form α :=
  (Core.exist (Core.exist ((Core.eval (some (some x)) (some (some i)) (some none)) ⊓
    (Core.pair (some none) none (some (some z))) ⊓
    ((Core.mem (some (some i)) (some (some p))).imp (Core.exist ((Core.mem none (some (some (some w)))) ⊓
    (Core.successor (some (some (some i))) none) ⊓
    (Core.restriction (some (some (some f))) none (some none))))) ⊓
    (((Core.mem (some (some i)) (some (some p))).not).imp (Core.empty none)))))

private theorem annotationReal {α : Type} (E : M → M → Prop) (ρ : α → M) (w p x f i z : α) :
    Core.satisfies E (annotationF w p x f i z) ρ ↔ annotation E (ρ w) (ρ p) (ρ x) (ρ f) (ρ i) (ρ z) := by
  simp only [annotationF, annotation,  Option.elim, satAll, satEx, satImp, satIff, satAnd,
    satNot, satMem, satEmpty, satSucc, satGraph, satVal, satPair, satRestr, and_assoc]

private def EmbedsF {α : Type} (n R B f : α) : Form α :=
  ((InternalPlays.seqOn B n f) ⊓
    (Core.univ (Core.univ (Core.univ (Core.univ ((Core.eval (some (some (some (some f)))) (some (some (some none))) (some none)).imp ((Core.eval (some (some (some (some f)))) (some (some none)) none).imp ((Core.eval (some (some (some (some R)))) (some (some (some none))) (some (some none))).iff (Core.mem (some none) none)))))))))

private theorem EmbedsReal {α : Type} (E : M → M → Prop) (ρ : α → M) (n R B f : α) :
    Core.satisfies E (EmbedsF n R B f) ρ ↔ Embeds E (ρ n) (ρ R) (ρ B) (ρ f) := by
  simp only [EmbedsF, Embeds, InternalPlays.seqOnReal, seqOn, finiteSeq, Option.elim, satAll, satEx, satImp, satIff, satAnd,
    satNot, satMem, satEmpty, satSucc, satGraph, satVal, satPair, satRestr, and_assoc]

private def LiftF {α : Type} (w p n s f r : α) : Form α :=
  ((Core.functionGraph r n) ⊓
    (Core.univ (Core.univ ((Core.eval (some (some r)) (some none) none).imp (annotationF (some (some w)) (some (some p)) (some (some s)) (some (some f)) (some none) none)))))

private theorem LiftReal {α : Type} (E : M → M → Prop) (ρ : α → M) (w p n s f r : α) :
    Core.satisfies E (LiftF w p n s f r) ρ ↔ Lift E (ρ w) (ρ p) (ρ n) (ρ s) (ρ f) (ρ r) := by
  simp only [LiftF, Lift, annotationReal, annotation, Option.elim, satAll, satEx, satImp, satIff, satAnd,
    satNot, satMem, satEmpty, satSucc, satGraph, satVal, satPair, satRestr, and_assoc]

private def possibleF {α : Type} (w p D V S B n s z : α) : Form α :=
  (Core.exist (Core.exist (Core.exist (Core.exist (Core.exist ((Core.mem (some (some (some (some none)))) (some (some (some (some (some D)))))) ⊓
    (Core.restriction (some (some (some (some none)))) (some (some (some (some (some n))))) (some (some (some (some (some s)))))) ⊓
    (Core.eval (some (some (some (some (some V))))) (some (some (some (some none)))) (some (some (some none)))) ⊓
    (EmbedsF (some (some (some (some (some n))))) (some (some (some none))) (some (some (some (some (some B))))) (some (some none))) ⊓
    (LiftF (some (some (some (some (some w))))) (some (some (some (some (some p))))) (some (some (some (some (some n))))) (some (some (some (some (some s))))) (some (some none)) (some none)) ⊓
    (Core.mem (some none) (some (some (some (some (some S)))))) ⊓
    (Core.mem none (some (some (some (some (some S)))))) ⊓
    (InternalPlays.child (some (some (some (some (some w))))) (some (some (some (some (some n))))) (some none) none) ⊓
    (Core.eval none (some (some (some (some (some n))))) (some (some (some (some (some z))))))))))))

private theorem possibleReal {α : Type} (E : M → M → Prop) (ρ : α → M) (w p D V S B n s z : α) :
    Core.satisfies E (possibleF w p D V S B n s z) ρ ↔ possible E (ρ w) (ρ p) (ρ D) (ρ V) (ρ S) (ρ B) (ρ n) (ρ s) (ρ z) := by
  simp only [possibleF, possible, EmbedsReal, LiftReal, InternalPlays.childReal, Option.elim, satAll, satEx, satImp, satIff, satAnd,
    satNot, satMem, satEmpty, satSucc, satGraph, satVal, satPair, satRestr, and_assoc]

private def allowedF {α : Type} (w p D V S B v : α) : Form α :=
  (Core.univ (Core.univ ((Core.mem none (some (some w))).imp ((InternalPlays.child (some (some w)) none (some none) (some (some v))).imp (Core.univ ((possibleF (some (some (some w))) (some (some (some p))) (some (some (some D))) (some (some (some V))) (some (some (some S))) (some (some (some B))) (some none) (some (some none)) none).imp (Core.exist (Core.exist ((Core.eval (some (some (some (some (some v))))) (some (some (some none))) (some none)) ⊓
    (Core.pair (some none) none (some (some none))) ⊓
    (Core.empty none))))))))))

private theorem allowedReal {α : Type} (E : M → M → Prop) (ρ : α → M) (w p D V S B v : α) :
    Core.satisfies E (allowedF w p D V S B v) ρ ↔ allowed E (ρ w) (ρ p) (ρ D) (ρ V) (ρ S) (ρ B) (ρ v) := by
  simp only [allowedF, allowed, possibleReal, InternalPlays.childReal, Option.elim, satAll, satEx, satImp, satIff, satAnd,
    satNot, satMem, satEmpty, satSucc, satGraph, satVal, satPair, satRestr, and_assoc]


private theorem uniqueReply (P : Presentation E w a t b p D V)
    (stable : Stable E w a t p q D V S B) (hs : E s t) (gs : word E w a n s)
    (nq : E n q) {z' : M} (l : possible E w p D V S B n s z)
    (l' : possible E w p D V S B n s z') : z = z' := by
  obtain ⟨x,R,f,r,u,xd,rx,v,ef,lr,hr,hu,cu,vu⟩ := l
  obtain ⟨y,W,g,h,j,_,ry,v',eg,lh,hh,hj,cj,vj⟩ := l'
  obtain ⟨_,_,_,_,_,ass⟩ := P.2.1
  have agree : Agree E x y n := fun i hi d =>
    ⟨fun k => valSub (subRestr ry) (atRestr rx hi k),
     fun k => valSub (subRestr rx) (atRestr ry hi k)⟩
  have eg' : Embeds E n R B g := by
    refine ⟨eg.1,?_⟩
    intro i j c d ic jd
    exact (ass.2.2.2 x y R W v v' n gs.1 agree i ((eg.1.1.1.1 i).mpr ⟨c,ic⟩)
      j ((eg.1.1.1.1 j).mpr ⟨d,jd⟩)).trans (eg.2 i j c d ic jd)
  exact stable n s x R f g r h hs gs nq xd rx v ef eg' lr lh hr hh u j z z' hu hj cu cj vu vj

private theorem projectReply (H : modelsZF E) (dec : Decorated E w a t k p A T)
    (inc : incl E S T) (gs : word E w a n s) (np : ¬ E n p)
    (l : possible E w p D V S B n s z) :
    ∃ v, E v t ∧ child E w n s v ∧ ∃ d y, graphValue E v n d ∧ kuratowski E d y z ∧ voidSet E y := by
  obtain ⟨_,_,_,r,u,_,_,_,_,lr,_,hu,⟨m,mw,sn,gu,ru⟩,vu⟩ := l
  obtain ⟨j,v,hv,gv,gj,proj⟩ := (dec.2 u).mp (inc u hu)
  obtain rfl := domEq H gj gu
  obtain ⟨d,y,vd,k,_,hy⟩ := proj n z vu
  refine ⟨v,hv,⟨_,mw,sn,gv.2.1,restrOfSub H gv.2.1 gs.2.1 ?_⟩,d,y,vd,k,hy np⟩
  apply graphIncl H gs.2.1
  intro i c ic
  obtain ⟨b,ib,_⟩ := lr.1.1.2 i ((gs.2.1.1.1 i).mpr ⟨c,ic⟩)
  obtain ⟨c',y',ic',kc,_⟩ := lr.2 i b ib
  obtain ⟨e,y'',ie,ke,_⟩ := proj i b (valSub (subRestr ru) ib)
  rw [single gs.2.1 ic ic',((pairEquality E H _ _ _ _ _ _ kc ke).mp rfl).1]
  exact ie

private theorem ordinary (H : modelsZF E) (hw : leastInductive E w)
    (ac : Core.satisfies E Core.choiceAx default) (tree : treeCode E w a t)
    (aq : alternates E w q) (op : opposite E w p q) (P : Presentation E w a t b p D V)
    (dec : Decorated E w a t k p A T) (inc : incl E S T)
    (stable : Stable E w a t p q D V S B) :
    ∃ L, strategy E w a t q L ∧ ∀ x, branch E w a L x →
      ∀ n m v, E n w → E n q → nextSet E n m → isRestriction E x m v →
        allowed E w p D V S B v := by
  classical
  obtain ⟨U,hU⟩ := cut H t (allowed E w p D V S B)
    (allowedF (some 0) (some 1) (some 2) (some 3) (some 4) (some 5) none)
    (![w,p,D,V,S,B] : Fin 6 → M) (fun _ => allowedReal _ _ _ _ _ _ _ _ _)
  have total : ∀ s n, E s t → word E w a n s → E n q → ∃ v, E v U ∧ child E w n s v := by
    intro s n hs gs nq
    by_cases e : ∃ z, possible E w p D V S B n s z
    · obtain ⟨z,hz⟩ := e
      obtain ⟨v,hv,cv,k⟩ := projectReply H dec inc gs (fun h => (op n gs.1).mp h nq) hz
      refine ⟨v,(hU v).mpr ⟨hv,?_⟩,cv⟩
      intro r m hm cr
      obtain ⟨rfl,rfl⟩ := OpenGame.parentEq H hw gs.1 hm cv cr
      intro y hy
      rwa [uniqueReply P stable hs gs nq hy hz]
    obtain ⟨v,hv,cv⟩ := (tree.atLength H hs gs.2.1).2.2
    refine ⟨v,(hU v).mpr ⟨hv,?_⟩,cv⟩
    intro r m hm cr
    obtain ⟨rfl,rfl⟩ := OpenGame.parentEq H hw gs.1 hm cv cr
    exact fun y hy => (e ⟨y,hy⟩).elim
  obtain ⟨c,pol,sub⟩ := OpenGame.selectPolicy H hw tree (.inr ac)
    (fun v hv => ((hU v).mp hv).1) total
  obtain ⟨L,st,follow⟩ := OpenGame.policyTree H hw tree aq pol
  exact ⟨L,st,fun x hx n m v hn nq sn rv =>
    ((hU v).mp (sub v (follow x hx n m v hn nq sn rv))).2⟩

private theorem makeLift (H : modelsZF E) (hw : leastInductive E w)
    (gx : graphOn E x w) (p f : M) : ∃ y, Lift E w p w x f y := by
  classical
  let rule : Form (Option (Option (Fin 4))) :=
    annotationF (some (some 0)) (some (some 1)) (some (some 2)) (some (some 3)) (some none) none
  have real : ∀ i z, instanceRel E rule ![w,p,x,f] i z ↔ annotation E w p x f i z := by
    intro i z
    simp only [instanceRel,rule,annotationReal,Option.elim]
    rfl
  have total : ∀ i, E i w → ∃! z, annotation E w p x f i z := by
    intro i hi
    obtain ⟨d,vd,_⟩ := gx.1.2 i hi
    obtain ⟨m,mw,si⟩ := hw.1.2 i hi
    by_cases ip : E i p
    · obtain ⟨y,ry,_⟩ := existsRestriction E H f m
      obtain ⟨z,k,_⟩ := pairExists E H d y
      refine ⟨z,⟨d,y,vd,k,fun _ => ⟨m,mw,si,ry⟩,fun h => (h ip).elim⟩,?_⟩
      rintro u ⟨e,v,ve,l,h,_⟩
      obtain ⟨j,_,sj,rv⟩ := h ip
      rw [nextEq H sj si] at rv
      exact (pairEquality E H _ _ _ _ _ _ l k).mpr
        ⟨single gx ve vd,(existsRestriction E H f m).unique rv ry⟩
    obtain ⟨y,_,hy⟩ := hw.1.1
    obtain ⟨z,k,_⟩ := pairExists E H d y
    refine ⟨z,⟨d,y,vd,k,fun h => (ip h).elim,fun _ => hy⟩,?_⟩
    rintro u ⟨e,v,ve,l,_,h⟩
    exact (pairEquality E H _ _ _ _ _ _ l k).mpr ⟨single gx ve vd,voidEq H (h ip) hy⟩
  obtain ⟨y,gy,h⟩ := graphOfFormula H w _ rule _ real total
  exact ⟨y,gy,fun i z v => ((h i z).mp v).2⟩

private theorem prefixLift (H : modelsZF E) (hw : leastInductive E w)
    (ef : Embeds E w R B f) (ly : Lift E w p w x f y)
    (hn : E n w) (rs : isRestriction E x n s) (rr : isRestriction E y n r) :
    ∃ g, Embeds E n R B g ∧ Lift E w p n s g r := by
  obtain ⟨g,rg,_⟩ := existsRestriction E H f n
  have nw := (omegaOrder E H w hw).1 n hn
  have gr := restrOn H ly.1 nw rr
  refine ⟨g,⟨restrictSeq H ef.1 nw rg,fun i j c d h k =>
    ef.2 i j c d (valSub (subRestr rg) h) (valSub (subRestr rg) k)⟩,gr,?_⟩
  intro i z v
  have hi := (gr.1.1 i).mpr ⟨z,v⟩
  obtain ⟨d,u,vd,k,h,l⟩ := ly.2 i z (valSub (subRestr rr) v)
  refine ⟨d,u,atRestr rs hi vd,k,?_,l⟩
  intro ip
  obtain ⟨m,mw,si,ru⟩ := h ip
  exact ⟨m,mw,si,nested H ef.1.1 ru rg (Fault.limitIncl H hw hn hi si) nw⟩

private theorem legalLift (H : modelsZF E) (hw : leastInductive E w)
    (dec : Decorated E w a t k p A T) (sub : incl E B k)
    (hx : branch E w a t x) (ef : Embeds E w R B f) (ly : Lift E w p w x f y)
    (hn : E n w) (rr : isRestriction E y n r) : E r T := by
  obtain ⟨s,hs,rs⟩ := hx.2 n hn
  have nw := (omegaOrder E H w hw).1 n hn
  have gr := restrOn H ly.1 nw rr
  refine (dec.2 r).mpr ⟨n,s,hs,⟨hn,restrictSeq H hx.1 nw rs⟩,gr,?_⟩
  intro i z v
  obtain ⟨d,u,vd,k',h,l⟩ := ly.2 i z (valSub (subRestr rr) v)
  refine ⟨d,u,atRestr rs ((gr.1.1 i).mpr ⟨z,v⟩) vd,k',?_,l⟩
  intro ip
  obtain ⟨m,mw,si,ru⟩ := h ip
  have gu := restrictSeq H ef.1 ((omegaOrder E H w hw).1 m mw) ru
  exact ⟨m,mw,si,gu.1,fun j c v' => sub c (gu.2 j c v')⟩

private theorem followsLift (H : modelsZF E) (hw : leastInductive E w)
    (dec : Decorated E w a t k p A T) (sub : incl E B k)
    (st : strategy E w A T q S) (op : opposite E w p q)
    (hx : branch E w a t x) (xd : E x D) (vR : graphValue E V x R)
    (ef : Embeds E w R B f) (ly : Lift E w p w x f y)
    (follow : ∀ n m v, E n w → E n q → nextSet E n m → isRestriction E x m v →
      allowed E w p D V S B v) : branch E w A S y := by
  have ord := omegaOrder E H w hw
  refine ⟨⟨ly.1,?_⟩,?_⟩
  · intro i z vz
    obtain ⟨m,mw,si⟩ := hw.1.2 i ((ly.1.1.1 i).mpr ⟨z,vz⟩)
    obtain ⟨r,rr,_⟩ := existsRestriction E H y m
    have hr := legalLift H hw dec sub hx ef ly mw rr
    exact (dec.1.atLength H hr (restrOn H ly.1 (ord.1 m mw) rr)).1.2.2 i z
      (atRestr rr ((si i).mpr (.inr rfl)) vz)
  let P := fun i => ∃ r, E r S ∧ isRestriction E y i r
  let rule : Form (Option (Fin 2)) := Core.exist
    (Core.mem none (some (some 0)) ⊓ Core.restriction (some (some 1)) (some none) none)
  refine indBy H hw P rule ![S,y] ?_ ?_ ?_
  · intro i
    simp only [rule,P,satEx,satAnd,satMem,satRestr,Option.elim]
    rfl
  · intro i hi
    obtain ⟨u,hu,h0⟩ := st.1.2.1.1
    rw [voidEq H h0 hi] at hu
    exact ⟨i,hu,zeroRestr hi y⟩
  rintro n m hn sn ⟨r,hr,rr⟩
  have mw := closeNext H hw.1 hn sn
  have nm : incl E n m := fun i hi => (sn i).mpr (.inl hi)
  have e : E n m := (sn n).mpr (.inr rfl)
  obtain ⟨u,ru,_⟩ := existsRestriction E H y m
  have gu := restrOn H ly.1 (ord.1 m mw) ru
  have cu : child E w n r u := ⟨m,mw,sn,gu,nested H ly.1 rr ru nm (ord.1 m mw)⟩
  have gr := restrOn H ly.1 (ord.1 n hn) rr
  obtain ⟨wr,_,j,hj,cj⟩ := st.1.2.1.atLength H hr gr
  refine ⟨u,?_,ru⟩
  by_cases nq : E n q
  · obtain ⟨s,_,rs⟩ := hx.2 n hn
    obtain ⟨v,_,rv⟩ := hx.2 m mw
    obtain ⟨g,eg,lr⟩ := prefixLift H hw ef ly hn rs rr
    have cv : child E w n s v := ⟨m,mw,sn,restrOn H hx.1.1 (ord.1 m mw) rv,
      nested H hx.1.1 rs rv nm (ord.1 m mw)⟩
    obtain ⟨l,_,sl,gj,_⟩ := id cj
    obtain ⟨z,vj,_⟩ := gj.1.2 n ((sl n).mpr (.inr rfl))
    have hz : possible E w p D V S B n s z :=
      ⟨x,R,g,r,j,xd,rs,vR,eg,lr,hr,hj,cj,vj⟩
    obtain ⟨d,o,vd,kd,ho⟩ := follow n m v hn nq sn rv s n hn cv z hz
    obtain ⟨z',vu,_⟩ := gu.1.2 n e
    obtain ⟨d',o',vd',kd',_,h⟩ := ly.2 n z' (valSub (subRestr ru) vu)
    have eq := (pairEquality E H _ _ _ _ _ _ kd' kd).mpr
      ⟨single hx.1.1 vd' (valSub (subRestr rv) vd),voidEq H (h fun np => (op n hn).mp np nq) ho⟩
    rw [eq] at vu
    rwa [Fault.sameDigit H gr cu cj vu vj]
  exact st.1.2.2.2 r n ⟨hr,wr,nq⟩ u ⟨legalLift H hw dec sub hx ef ly mw ru,cu⟩

theorem transfer : Expected.transfer.{u} := by
  classical
  intro M _ E Z k hk w a t b p q D V G ap aq op P A T S B dec sol sub card stable
  have H : modelsZF E := fun σ h => Z σ ((memZFC σ).mpr (.inr h))
  have ac := Z Core.choiceAx ((memZFC _).mpr (.inl rfl))
  obtain ⟨L,st,follow⟩ := ordinary H G.1 ac G.2.1 aq op P dec sol.1.1.2.2.1 stable
  refine ⟨L,st,?_⟩
  intro x hx
  have bx := Opening.branchSub st.1.2.2.1 hx
  have xd := (P.1 x).mpr bx
  obtain ⟨_,_,_,_,_,ass⟩ := P.2.1
  obtain ⟨R,v,_⟩ := ass.2.1.1.2 x xd
  have opp := OpenGame.startOpp H G.1 op
  have lose : ¬ wins E b p x := by
    intro win
    obtain ⟨f,ef⟩ := (labels E Z k hk w a t b p q D V G ap aq op P x R v B sub card).mp
      ((P.2.2 x R v).mp win)
    obtain ⟨y,ly⟩ := makeLift H G.1 bx.1.1 p f
    have hy := followsLift H G.1 dec sub sol.1 op bx xd v ef ly (follow x hx)
    have ek : Embeds E w R k f :=
      ⟨⟨ef.1.1,fun i c h => sub c (ef.1.2 i c h)⟩,ef.2⟩
    have eq := (sol.2 y hy).mp ⟨x,R,f,xd,v,ek,ly⟩
    subst q
    exact iff_not_self opp
  unfold wins at *
  tauto

end PC2D1.FND06.Erasure
