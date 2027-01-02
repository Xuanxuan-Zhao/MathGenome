import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.WeakWins
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.WeakRanks
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND06.WeakWins
open JointFoundations.FND02 FirstOrder.Language WeakRanks
open JointFoundations.FND02.Core (setIncl graphValue)
open private satAnd satAll satEx satBall satBex satExact satEval satMem satEq satIff
  satNeg satOr satImp satGraph from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.WeakRanks

local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "u1" x:max => some x
local notation "u2" x:max => some (some x)
local notation "u3" x:max => some (some (some x))
local notation "Sat" => Core.satisfies
local notation "Weak" => fun R => SetTheory.models R WeakTheory.base
variable {α M : Type} [Nonempty M] {E : M → M → Prop}
variable {w a t c s p q r b d k x y z i j : M}

def First (E : M → M → Prop) (w p : M) :=
  Sat E (WeakTheory.turn .I v1 v0 : Form (Option (Option (Fin 0))))
    (fun l => l.elim p (fun _ => w))

def Pay (E : M → M → Prop) (w c x : M) :=
  Sat E (WeakTheory.payoff v2 v1 v0 : Form (Option (Option (Option (Fin 0)))))
    (fun l => l.elim x (fun m => m.elim c (fun _ => w)))

def Pruned (E : M → M → Prop) (w a t : M) :=
  (Tree E w a t ∧ ∃ z, E z t ∧ WeakRanks.Empty E z) ∧
  ∀ p, E p t → ∃ q, E q t ∧ Step E p q

def Win (E : M → M → Prop) (w a t c s : M) :=
  (((Pruned E w a s ∧ setIncl E s t) ∧
    ∀ p, E p s → ¬First E w p → ∀ q, E q t → Step E p q → E q s) ∧
    ∀ p, E p s → First E w p → ∀ q, E q s → ∀ r, E r s → Step E p q ∧ Step E p r → q = r) ∧
    ∀ x, Play E w a s x → Pay E w c x

def Cone (E : M → M → Prop) (t p d : M) :=
  ∀ q, E q d ↔ E q t ∧ (setIncl E q p ∨ setIncl E p q)

def AtWin (E : M → M → Prop) (w a t c p s : M) :=
  ∃ d, Cone E t p d ∧ Win E w a d c s

def Can (E : M → M → Prop) (w a t c p : M) := ∃ s, AtWin E w a t c p s

def Leaf (E : M → M → Prop) (k p : M) := ¬∃ q, E q k ∧ Step E p q

def PartialWin (E : M → M → Prop) (w a t c k : M) :=
  (((Tree E w a k ∧ ∃ z, E z k ∧ WeakRanks.Empty E z) ∧ setIncl E k t) ∧
    ∀ x, Play E w a k x → Pay E w c x) ∧
  ∀ p, E p k →
    (((∃ q, E q k ∧ Step E p q) ∧
      (First E w p → ∀ q, E q k → ∀ r, E r k → Step E p q ∧ Step E p r → q = r)) ∧
      (¬First E w p → ∀ q, E q t → Step E p q → E q k)) ∨
    (Leaf E k p ∧ Can E w a t c p)

theorem satIncl (x y : α) (v : α → M) :
    Sat E (Core.subset x y) v ↔ setIncl E (v x) (v y) := by
  simp only [Core.subset,satBall,satMem,Option.elim,setIncl]

theorem satEmpty (x : α) (v : α → M) :
    Sat E (Core.empty x) v ↔ WeakRanks.Empty E (v x) := by
  simp only [Core.empty,satAll,satNeg,satMem,Option.elim,WeakRanks.Empty]

theorem satFirst (w p : α) (v : α → M) :
    Sat E (WeakTheory.turn .I w p) v ↔ First E (v w) (v p) := by
  simp only [First,WeakTheory.turn,WeakTheory.evenLevels,Core.successor,satEx,satAnd,
    satIncl,satBex,satEmpty,satBall,satImp,satIff,satMem,satNeg,satDom,satAll,satOr,satEq,Option.elim]

theorem satPay (w c x : α) (v : α → M) :
    Sat E (WeakTheory.payoff w c x) v ↔ Pay E (v w) (v c) (v x) := by
  simp only [Pay,WeakTheory.payoff,WeakTheory.hit,satBex,satEx,satAnd,satEval,satBall,satIncl,Option.elim]

theorem satPruned (w a t : α) (v : α → M) :
    Sat E (WeakTheory.pruned w a t) v ↔ Pruned E (v w) (v a) (v t) := by
  simp only [WeakTheory.pruned,satAnd,satTree,satBex,satEmpty,satBall,satStep,Option.elim,Pruned]

theorem satWin (w a t c s : α) (v : α → M) :
    Sat E (WeakTheory.winning .I w a t s (WeakTheory.payoff (u1 w) (u1 c) v0)) v ↔
      Win E (v w) (v a) (v t) (v c) (v s) := by
  simp only [WeakTheory.winning,WeakTheory.strategy,WeakTheory.quasi,satAnd,satPruned,satIncl,
    satBall,satImp,satNeg,satFirst,satStep,satMem,satEq,satAll,satPlay,satPay,Option.elim,Win]

theorem satAt (w a t c p s : α) (v : α → M) :
    Sat E (winsAt w a t c p s) v ↔ AtWin E (v w) (v a) (v t) (v c) (v p) (v s) := by
  simp only [winsAt,cone,satEx,satAnd,satExact,satMem,satOr,satIncl,satWin,Option.elim,AtWin,Cone]

theorem satCan (w a t c p : α) (v : α → M) :
    Sat E (canWin w a t c p) v ↔ Can E (v w) (v a) (v t) (v c) (v p) := by
  simp only [canWin,satEx,satAt,Option.elim,Can]

theorem satSecond (w p : α) (v : α → M) :
    Sat E (WeakTheory.turn .II w p) v ↔ ¬First E (v w) (v p) :=
  not_congr (satFirst w p v)

theorem satPartial (w a t c k : α) (v : α → M) :
    Sat E (partialWin w a t c k) v ↔ PartialWin E (v w) (v a) (v t) (v c) (v k) := by
  simp only [partialWin,satAnd,satTree,satBex,satEmpty,satIncl,satAll,satImp,satPlay,satPay,
    satBall,satOr,satStep,satFirst,satSecond,satEq,satMem,satNeg,satCan,Option.elim,PartialWin,Leaf]

section Nodes
variable (H : Weak E) (hw : Omega E w) (ht : Tree E w a t)
local infix:50 " ⊑ " => setIncl E

omit [Nonempty M] in
theorem incSelf (E : M → M → Prop) (p : M) : setIncl E p p := fun _ h => h

omit [Nonempty M] in
theorem incTrans (h : setIncl E p q) (k : setIncl E q r) : setIncl E p r :=
  fun _ hz => k _ (h _ hz)

include H
theorem incEq (h : p ⊑ q) (k : q ⊑ p) : p = q := extWeak H fun _ => ⟨h _,k _⟩

theorem seqInc (hp : Seq E a i p) (hq : Seq E a j q) (hx : Seq E a b x)
    (u : p ⊑ x) (v : q ⊑ x) (ij : i ⊑ j) : p ⊑ q := by
  intro z hz
  obtain ⟨l,hl,y,hy,py⟩ := hp.1 z hz
  obtain ⟨m,hm,_,g,pm⟩ := (hq.2 l (ij l hl)).exists
  have f : graphValue E x l y := ⟨z,u _ hz,py⟩
  have eq := (hx.2 l (entryBound hx.1 f).1).unique ⟨hy,f⟩ ⟨hm,_,v _ g,pm⟩
  subst m
  exact (pairWeak H l y).unique pm py ▸ g

theorem restrictInc (hp : Seq E a i p) (hx : Seq E a b x) (u : p ⊑ x) : Restr E x i p := by
  intro z
  constructor
  · intro hz
    obtain ⟨l,hl,y,_,py⟩ := hp.1 z hz
    exact ⟨u _ hz,l,hl,y,py⟩
  · rintro ⟨hz,l,hl,y,py⟩
    obtain ⟨m,hm,_,g,pm⟩ := (hp.2 l hl).exists
    have f : graphValue E x l y := ⟨z,hz,py⟩
    have eq := (hx.2 l (entryBound hx.1 f).1).unique
      ⟨(entryBound hx.1 f).2,f⟩ ⟨hm,_,u _ g,pm⟩
    subst m
    exact (pairWeak H l y).unique pm py ▸ g

omit H [Nonempty M] in
theorem domInc (hp : Dom E p i) (hq : Dom E q j) (u : setIncl E p q) : setIncl E i j := by
  intro l hl
  obtain ⟨y,z,hz,k⟩ := (hp l).mp hl
  exact (hq l).mpr ⟨y,z,u z hz,k⟩

include hw ht
theorem linearBelow (hp : E p t) (hq : E q t) (hx : Seq E a b x)
    (u : p ⊑ x) (v : q ⊑ x) : p ⊑ q ∨ q ⊑ p := by
  obtain ⟨i,hi,f,_⟩ := ht p hp
  obtain ⟨j,hj,g,_⟩ := ht q hq
  have oi := (natFacts H hw i hi).1
  have oj := (natFacts H hw j hj).1
  rcases ordCompare H oi oj with e|e|e
  · subst j; exact .inl (seqInc H f g hx u v (incSelf E _))
  · exact .inl (seqInc H f g hx u v (oj.1 _ e))
  · exact .inr (seqInc H g f hx v u (oi.1 _ e))

theorem betweenStep (hp : E p t) (hq : E q t) (hr : E r t)
    (st : Step E p r) (pq : p ⊑ q) (qr : q ⊑ r) : p = q ∨ q = r := by
  obtain ⟨i,hi,f,_⟩ := ht p hp
  obtain ⟨j,hj,g,_⟩ := ht q hq
  obtain ⟨l,hl,h,_⟩ := ht r hr
  obtain ⟨_,m,dm,n,dn,sk⟩ := st
  have e : m = i := extWeak H fun z => (dm z).trans (seqDom f z).symm
  have e' : n = l := extWeak H fun z => (dn z).trans (seqDom h z).symm
  subst m n
  by_cases ij : E i j
  · right
    apply incEq H qr
    apply seqInc H h g h (incSelf E _) qr
    exact fun z hz => ((sk z).mp hz).elim ((natFacts H hw j hj).1.1 _ ij z)
      (fun he => he.symm ▸ ij)
  · left
    apply incEq H pq
    apply seqInc H g f g (incSelf E _) pq
    intro z hz
    exact ((sk z).mp (domInc (seqDom g) (seqDom h) qr z hz)).elim id
      (fun he => (ij (he ▸ hz)).elim)

theorem down (hk : Tree E w a k) (hp : E p t) (hq : E q k) (pq : p ⊑ q) : E p k := by
  obtain ⟨i,hi,f,_⟩ := ht p hp
  obtain ⟨j,hj,g,l⟩ := hk q hq
  have oj := (natFacts H hw j hj).1
  rcases ordCompare H (natFacts H hw i hi).1 oj with e|e|e
  · subst j
    exact (incEq H pq (seqInc H g f g (incSelf E _) pq (incSelf E _))).symm ▸ hq
  · obtain ⟨r,hr,hr'⟩ := l i e
    have eq := extWeak H fun z => (hr' z).trans (restrictInc H f g pq z).symm
    exact eq ▸ hr
  · have jj := domInc (seqDom f) (seqDom g) pq _ e
    exact (noCycle H j j jj jj).elim

theorem leafMax (hp : E p t) (hq : E q t) (leaf : Leaf E t p) (pq : p ⊑ q) : p = q := by
  obtain ⟨i,hi,f,_⟩ := ht p hp
  obtain ⟨j,hj,g,l⟩ := ht q hq
  by_cases ij : E i j
  · obtain ⟨m,hm,sk⟩ := hw.1.2 i hi
    have mj : m ⊑ j := fun z hz => ((sk z).mp hz).elim
      ((natFacts H hw j hj).1.1 i ij z) (fun e => e.symm ▸ ij)
    rcases ordCompare H (natFacts H hw m hm).1 (natFacts H hw j hj).1 with e|e|e
    · subst m; exact (leaf ⟨q,hq,pq,i,seqDom f,j,seqDom g,sk⟩).elim
    · obtain ⟨r,hr,rr⟩ := l m e
      have pr : p ⊑ r := by
        intro z hz
        obtain ⟨u,hu,v,_,pv⟩ := f.1 z hz
        exact (rr z).mpr ⟨pq _ hz,u,(sk _).mpr (.inl hu),v,pv⟩
      have dr : Dom E r m := by
        intro z
        constructor
        · intro hz
          obtain ⟨v,_,b,hb,h⟩ := (g.2 z (mj z hz)).exists
          exact ⟨v,b,(rr b).mpr ⟨hb,z,hz,v,h⟩,h⟩
        · rintro ⟨v,b,hb,h⟩
          obtain ⟨_,u,hu,_,k⟩ := (rr b).mp hb
          exact (pairCoords k h).1 ▸ hu
      exact (leaf ⟨r,hr,pr,i,seqDom f,m,dr,sk⟩).elim
    · exact (noCycle H j j (mj _ e) (mj _ e)).elim
  · apply incEq H pq
    apply seqInc H g f g (incSelf E _) pq
    rcases ordCompare H (natFacts H hw i hi).1 (natFacts H hw j hj).1 with e|e|e
    · subst j; exact incSelf E _
    · contradiction
    · exact (natFacts H hw i hi).1.1 j e

omit hw ht in
theorem stepNe (st : Step E p q) : p ≠ q := by
  rintro rfl
  obtain ⟨_,i,di,j,dj,sk⟩ := st
  have e := extWeak H fun z => (di z).trans (dj z).symm
  subst j
  have h := (sk i).mpr (.inr rfl)
  exact noCycle H i i h h

end Nodes

local infix:50 " ⊑ " => setIncl E

theorem reaches (H : Weak E) (hw : Omega E w) (ht : Tree E w a t)
    (hp : E p t) (hs : AtWin E w a t c p s) : E p s := by
  obtain ⟨d,hd,win⟩ := hs
  obtain ⟨pr,sub⟩ := win.1.1.1
  obtain ⟨z,hz,_⟩ := pr.1.2
  obtain ⟨i,hi,f,_⟩ := ht p hp
  obtain ⟨q,hq,j,dj,ij⟩ := cofinal H hw pr.1.1 ⟨z,hz⟩ (incSelf E _) pr.2 i hi
  rcases ((hd q).mp (sub q hq)).2 with h|h
  · have e := domInc dj (seqDom f) h _ ij
    exact (noCycle H i i e e).elim
  · exact down H hw ht pr.1.1 hp hq h

def Row (E : M → M → Prop) (R p s : M) := ∀ q, E q s ↔ graphValue E R p q

def Graft (E : M → M → Prop) (k R q : M) :=
  ∃ p, E p k ∧ Leaf E k p ∧ setIncl E p q ∧ graphValue E R p q

def graftForm (k R q : α) : Form α :=
  Core.bex k ((Core.bex (u1 k) (WeakTheory.step v1 v0)).not ⊓
    (Core.subset v0 (u1 q) ⊓ Core.eval (u1 R) v0 (u1 q)))

theorem satGraft (k R q : α) (v : α → M) :
    Sat E (graftForm k R q) v ↔ Graft E (v k) (v R) (v q) := by
  simp only [graftForm,satBex,satAnd,satNeg,satStep,satIncl,satEval,Option.elim,Graft,Leaf]

omit [Nonempty M] in
theorem subTree (ht : Tree E w a t) (sub : k ⊑ t)
    (closed : ∀ p, E p t → ∀ q, E q k → p ⊑ q → E p k) : Tree E w a k := by
  intro q hq
  obtain ⟨i,hi,f,l⟩ := ht q (sub _ hq)
  refine ⟨i,hi,f,fun j hj => ?_⟩
  obtain ⟨p,hp,r⟩ := l j hj
  exact ⟨p,closed p hp q hq (fun z hz => ((r z).mp hz).1),r⟩

theorem pasteRows (H : Weak E) (hw : Omega E w) (ht : Tree E w a t)
    (hk : PartialWin E w a t c k) (R : M)
    (rows : ∀ p, E p k → Leaf E k p → ∃ s, AtWin E w a t c p s ∧ Row E R p s) :
    ∃ u, Win E w a t c u ∧ k ⊑ u := by
  obtain ⟨⟨⟨⟨tk,root⟩,kt⟩,pay⟩,moves⟩ := hk
  obtain ⟨u,hu⟩ := subsetWeak H (Core.mem v0 (u1 (0 : Fin 2)) ⊔
    graftForm (u1 0) (u1 1) v0) ![k,R] t (fun q => E q k ∨ Graft E k R q)
    (by intro q; simp only [satOr,satMem,satGraft,Option.elim]; rfl)
  have ut : u ⊑ t := fun q e => ((hu q).mp e).1
  have ku : k ⊑ u := fun q e => (hu q).mpr ⟨kt q e,.inl e⟩
  have lin {p q x : M} (hp : E p t) (hq : E q t) (hx : E x t) (px : p ⊑ x) (qx : q ⊑ x) :
      p ⊑ q ∨ q ⊑ p := by
    obtain ⟨_,_,f,_⟩ := ht x hx
    exact linearBelow H hw ht hp hq f px qx
  have kd {p q : M} (hp : E p t) (hq : E q k) (pq : p ⊑ q) :=
    down H hw ht tk hp hq pq
  have tu : Tree E w a u := by
    apply subTree ht ut
    intro p hp q hq pq
    rcases ((hu q).mp hq).2 with e|⟨r,hr,leaf,rq,g⟩
    · exact ku _ (kd hp e pq)
    rcases lin hp (kt _ hr) (ut _ hq) pq rq with e|e
    · exact ku _ (kd hp hr e)
    obtain ⟨s,⟨_,_,win⟩,row⟩ := rows r hr leaf
    exact (hu p).mpr ⟨hp,.inr ⟨r,hr,leaf,e,(row p).mp
      (down H hw ht win.1.1.1.1.1.1 hp ((row q).mpr g) pq)⟩⟩
  have agree {p s : M} (hp : E p k) (leaf : Leaf E k p) (hs : AtWin E w a t c p s)
      (row : Row E R p s) {q : M} (pq : p ⊑ q) : E q u ↔ E q s := by
    constructor
    · intro hq
      rcases ((hu q).mp hq).2 with e|⟨r,hr,l,rq,g⟩
      · exact leafMax H hw tk hp e leaf pq ▸ reaches H hw ht (kt _ hp) hs
      have eq : p = r := (lin (kt _ hp) (kt _ hr) (ut _ hq) pq rq).elim
        (leafMax H hw tk hp hr leaf) (fun e => (leafMax H hw tk hr hp l e).symm)
      subst r; exact (row q).mpr g
    · intro hq
      obtain ⟨d,hd,win⟩ := hs
      exact (hu q).mpr ⟨((hd q).mp (win.1.1.1.2 _ hq)).1,.inr ⟨p,hp,leaf,pq,(row q).mp hq⟩⟩
  have localMoves (q : M) (hq : E q u) :
      ((∃ r, E r u ∧ Step E q r) ∧
        (First E w q → ∀ r, E r u → ∀ b, E b u → Step E q r ∧ Step E q b → r = b)) ∧
      (¬First E w q → ∀ r, E r t → Step E q r → E r u) := by
    by_cases g : Graft E k R q
    · obtain ⟨p,hp,leaf,pq,_⟩ := g
      obtain ⟨s,hs,row⟩ := rows p hp leaf
      have eq := fun {r} (qr : q ⊑ r) => agree hp leaf hs row (incTrans pq qr)
      have qs := (agree hp leaf hs row pq).mp hq
      obtain ⟨d,hd,win⟩ := hs
      obtain ⟨r,hr,st⟩ := win.1.1.1.1.2 _ qs
      exact ⟨⟨⟨r,(eq st.1).mpr hr,st⟩,fun f x hx y hy h =>
        win.1.2 q qs f x ((eq h.1.1).mp hx) y ((eq h.2.1).mp hy) h⟩,
        fun f x hx h => (eq h.1).mpr (win.1.1.2 q qs f x
          ((hd x).mpr ⟨hx,.inr (incTrans pq h.1)⟩) h)⟩
    have qk := ((hu q).mp hq).2.resolve_right g
    rcases moves q qk with ⟨⟨⟨r,hr,st⟩,one⟩,all⟩|⟨leaf,_⟩
    · have child {x : M} (hx : E x u) (h : Step E q x) : E x k := by
        rcases ((hu x).mp hx).2 with e|⟨p,hp,l,px,_⟩
        · exact e
        rcases lin (kt _ hp) (ut _ hq) (ut _ hx) px h.1 with e|e
        · have eq := leafMax H hw tk hp qk l e
          subst p; exact (l ⟨r,hr,st⟩).elim
        rcases betweenStep H hw ht (ut _ hq) (kt _ hp) (ut _ hx) h e px with j|j
        · subst p; exact (l ⟨r,hr,st⟩).elim
        · exact j ▸ hp
      exact ⟨⟨⟨r,ku _ hr,st⟩,fun f x hx y hy h => one f x (child hx h.1) y (child hy h.2) h⟩,
        fun f x hx h => ku _ (all f x hx h)⟩
    · obtain ⟨s,hs,row⟩ := rows q qk leaf
      exact (g ⟨q,qk,leaf,incSelf E _,(row q).mp (reaches H hw ht (kt _ qk) hs)⟩).elim
  obtain ⟨z,hz,ez⟩ := root
  refine ⟨u,⟨⟨⟨⟨⟨⟨tu,z,ku _ hz,ez⟩,fun q h => (localMoves q h).1.1⟩,ut⟩,
    fun q h => (localMoves q h).2⟩,fun q h => (localMoves q h).1.2⟩,?_⟩,ku⟩
  intro x hx
  by_cases h : ∃ p, E p k ∧ Leaf E k p ∧ p ⊑ x
  · obtain ⟨p,hp,l,px⟩ := h
    obtain ⟨s,hs,row⟩ := rows p hp l
    have ps := reaches H hw ht (kt _ hp) hs
    have ag := fun {q} (pq : p ⊑ q) => agree hp l hs row pq
    obtain ⟨_,_,win⟩ := hs
    apply win.2 x
    refine ⟨hx.1,fun i hi => ?_⟩
    obtain ⟨q,hq,r⟩ := hx.2 i hi
    refine ⟨q,?_,r⟩
    rcases linearBelow H hw ht (kt _ hp) (ut _ hq) hx.1 px (fun z hz => ((r z).mp hz).1) with e|e
    · exact (ag e).mp hq
    · exact down H hw ht win.1.1.1.1.1.1 (ut _ hq) ps e
  · apply pay x
    refine ⟨hx.1,fun i hi => ?_⟩
    obtain ⟨q,hq,r⟩ := hx.2 i hi
    refine ⟨q,?_,r⟩
    rcases ((hu q).mp hq).2 with e|⟨p,hp,l,pq,_⟩
    · exact e
    exact (h ⟨p,hp,l,incTrans pq (fun z hz => ((r z).mp hz).1)⟩).elim

def Table (E : M → M → Prop) (w t c : M) :=
  Core.graphOn E c w ∧ ∀ i, E i w → ∃ b, graphValue E c i b ∧
    Core.graphOn E b w ∧ ∀ j, E j w → ∃ u, graphValue E b j u ∧ setIncl E u t

theorem satTable (w t c : α) (v : α → M) :
    Sat E (WeakTheory.table w t c) v ↔ Table E (v w) (v t) (v c) := by
  simp only [WeakTheory.table,WeakTheory.row,satAnd,satGraph,satBall,satEx,satEval,satIncl,
    Option.elim,Table]

def PasteRule (E : M → M → Prop) (w a t c : M) :=
  ∀ k, PartialWin E w a t c k → ∃ s, Win E w a t c s ∧ setIncl E k s

theorem pasteRule (sim : Expected.simultaneous) (H : Weak E) (hw : Omega E w)
    (hb : Pruned E w a b) (hc : Table E w b c) (ht : Pruned E w a t) (tb : t ⊑ b) :
    PasteRule E w a t c := by
  intro k hk
  have h := (SetProof.consequence.{0} _ _).mp
    (sim (Core.eq v0 (u2 (0 : Fin 2))) (Core.eq v0 (u2 1)) (Core.eq v0 v1)) M E H
  have l := (closeInputSemantics E _).mp h k ![t,c]
  simp only [satAll,satImp,satAnd,satOmega,satPruned,satEx,satBall,satIncl,satTable,satMem,
    specifies,satApply,satEq,Function.comp_def,Option.elim,selected,satCan,satAt,satExact,satEval] at l
  obtain ⟨R,hR⟩ := l w a b ⟨hw,hb⟩
  apply pasteRows H hw ht.1.1 hk R
  intro p hp leaf
  have can := ((hk.2 p hp).resolve_left (fun e => leaf e.1.1)).2
  exact hR p hp t c p ⟨⟨⟨⟨⟨⟨⟨rfl,fun _ e => e⟩,⟨rfl,fun _ e => e⟩⟩,
    ⟨rfl,fun _ e => e⟩⟩,ht⟩,tb⟩,hc⟩,hk.1.1.2 _ hp⟩ can

theorem pastingOfSimultaneous (sim : Expected.simultaneous) : Expected.pasting := by
  apply (SetProof.consequence.{0} _ _).mpr
  intro M ne E H
  simp only [pasteSentence,onSubtrees,WeakTheory.game,satAll,satImp,satAnd,satOmega,satPruned,
    satTable,satIncl,satPartial,paste,satEx,satWin,Option.elim]
  rintro w a b c t ⟨⟨⟨⟨hw,hb⟩,hc⟩,ht⟩,tb⟩
  exact pasteRule sim H hw hb hc ht tb

theorem makeCone (H : Weak E) (t p : M) : ∃ d, Cone E t p d :=
  subsetWeak H (Core.subset v0 (u1 (0 : Fin 1)) ⊔ Core.subset (u1 0) v0)
    (fun _ => p) t _ (by intro q; simp only [satOr,satIncl,Option.elim])

theorem coneTree (H : Weak E) (hw : Omega E w) (ht : Tree E w a t) (hp : E p t)
    (hd : Cone E t p d) : Tree E w a d := by
  apply subTree ht (fun q h => ((hd q).mp h).1)
  intro q hq r hr qr
  obtain ⟨hr',e⟩ := (hd r).mp hr
  refine (hd q).mpr ⟨hq,?_⟩
  rcases e with e|e
  · exact .inl (incTrans qr e)
  obtain ⟨_,_,f,_⟩ := ht r hr'
  exact linearBelow H hw ht hq hp f qr e

theorem conePruned (H : Weak E) (hw : Omega E w) (ht : Pruned E w a t) (hp : E p t)
    (hd : Cone E t p d) : Pruned E w a d := by
  obtain ⟨z,hz,ez⟩ := ht.1.2
  have td := coneTree H hw ht.1.1 hp hd
  refine ⟨⟨td,z,(hd z).mpr ⟨hz,.inl (fun y hy => (ez y hy).elim)⟩,ez⟩,?_⟩
  intro q hq
  obtain ⟨qt,h⟩ := (hd q).mp hq
  by_cases pq : p ⊑ q
  · obtain ⟨r,hr,st⟩ := ht.2 _ qt
    exact ⟨r,(hd r).mpr ⟨hr,.inr (incTrans pq st.1)⟩,st⟩
  by_contra leaf
  have eq := leafMax H hw td hq ((hd p).mpr ⟨hp,.inl (incSelf E _)⟩) leaf (h.resolve_right pq)
  exact pq (eq ▸ incSelf E q)

theorem coneInside (H : Weak E) (hw : Omega E w) (ht : Tree E w a t)
    (hp : E p t) (hq : E q t) (pq : p ⊑ q) (hd : Cone E t p d) (hs : Cone E t q s) :
    Cone E d q s := by
  intro r
  rw [hs,hd]
  constructor
  · rintro ⟨hr,e⟩
    refine ⟨⟨hr,?_⟩,e⟩
    rcases e with e|e
    · obtain ⟨_,_,f,_⟩ := ht q hq
      exact linearBelow H hw ht hr hp f e pq
    · exact .inr (incTrans pq e)
  · exact fun h => ⟨h.1.1,h.2⟩

theorem prefixOnly (H : Weak E) (hw : Omega E w) (ht : Tree E w a t)
    (hp : E p t) (hd : Cone E t p d) (hq : E q d) (qp : q ⊑ p) (ne : q ≠ p)
    (hr : E r d) (st : Step E q r) : r ⊑ p := by
  obtain ⟨rt,e⟩ := (hd r).mp hr
  rcases e with e|e
  · exact e
  have eq := (betweenStep H hw ht ((hd q).mp hq).1 hp rt st qp e).resolve_left ne
  subst r; exact incSelf E _

theorem sameChild (H : Weak E) (ht : Tree E w a t) (hp : E p t) (hq : E q t)
    (hr : E r t) (qp : q ⊑ p) (rp : r ⊑ p) (sq : Step E x q) (sr : Step E x r) :
    q = r := by
  obtain ⟨_,_,f,_⟩ := ht p hp
  obtain ⟨i,_,g,_⟩ := ht q hq
  obtain ⟨j,_,h,_⟩ := ht r hr
  obtain ⟨_,m,dm,u,du,su⟩ := sq
  obtain ⟨_,n,dn,v,dv,sv⟩ := sr
  have mn := extWeak H fun z => (dm z).trans (dn z).symm
  subst n
  have ij : i = j := extWeak H fun z =>
    (seqDom g z).trans ((du z).symm.trans ((su z).trans ((sv z).symm.trans
      ((dv z).trans (seqDom h z).symm))))
  subst j
  exact incEq H (seqInc H g h f qp rp (incSelf E _)) (seqInc H h g f rp qp (incSelf E _))

theorem noBoundedPlay (H : Weak E) (hw : Omega E w) (ht : Tree E w a t)
    (hp : E p t) (bound : ∀ q, E q k → q ⊑ p)
    (hx : Play E w a k x) : False := by
  obtain ⟨i,hi,f,_⟩ := ht p hp
  obtain ⟨j,hj,sj⟩ := hw.1.2 i hi
  obtain ⟨q,hq,r⟩ := hx.2 j hj
  obtain ⟨y,_,z,hz,py⟩ := (hx.1.2 i hi).exists
  have e := (seqDom f i).mpr ⟨y,z,bound q hq _
    ((r z).mpr ⟨hz,i,(sj i).mpr (.inr rfl),y,py⟩),py⟩
  exact noCycle H i i e e

theorem parentEq (H : Weak E) (hw : Omega E w) (ht : Tree E w a t)
    (hp : E p t) (hq : E q t) (hr : E r t) (pr : Step E p r) (qr : Step E q r) : p = q := by
  obtain ⟨_,_,f,_⟩ := ht _ hr
  rcases linearBelow H hw ht hp hq f pr.1 qr.1 with h|h
  · exact (betweenStep H hw ht hp hq hr pr h qr.1).resolve_right (stepNe H qr)
  · exact ((betweenStep H hw ht hq hp hr qr h pr.1).resolve_right (stepNe H pr)).symm

theorem playExtends (H : Weak E) (hw : Omega E w) (ht : Tree E w a t)
    (hp : E p t) (hx : Play E w a t x) (px : p ⊑ x) : ∃ q, E q t ∧ Step E p q := by
  obtain ⟨i,hi,f,_⟩ := ht p hp
  obtain ⟨j,hj,sj⟩ := hw.1.2 i hi
  obtain ⟨q,hq,r⟩ := hx.2 j hj
  refine ⟨q,hq,?_,i,seqDom f,j,?_,sj⟩
  · intro z hz
    obtain ⟨l,hl,y,_,e⟩ := f.1 z hz
    exact (r z).mpr ⟨px _ hz,l,(sj l).mpr (.inl hl),y,e⟩
  · intro l
    constructor
    · intro hl
      obtain ⟨y,_,z,hz,e⟩ := (hx.1.2 l ((natFacts H hw j hj).2 l hl)).exists
      exact ⟨y,z,(r z).mpr ⟨hz,l,hl,y,e⟩,e⟩
    · rintro ⟨y,z,hz,e⟩
      obtain ⟨_,m,hm,_,g⟩ := (r z).mp hz
      exact (pairCoords g e).1 ▸ hm

/-- At an I node with no child in K use the specified child b.
At a II node add every omitted reply. -/
def Extra (E : M → M → Prop) (w k b q : M) :=
  ∃ p, E p k ∧ Step E p q ∧ (¬First E w p ∨ (Leaf E k p ∧ q = b))

def extraForm (w k b q : α) : Form α :=
  Core.bex k (WeakTheory.step v0 (u1 q) ⊓ ((WeakTheory.turn .I (u1 w) v0).not ⊔
    ((Core.bex (u1 k) (WeakTheory.step v1 v0)).not ⊓ Core.eq (u1 q) (u1 b))))

theorem satExtra (w k b q : α) (v : α → M) :
    Sat E (extraForm w k b q) v ↔ Extra E (v w) (v k) (v b) (v q) := by
  simp only [extraForm,satBex,satAnd,satStep,satOr,satNeg,satFirst,satEq,Option.elim,Extra,Leaf]

theorem extendByWins (H : Weak E) (hw : Omega E w) (ht : Pruned E w a t)
    (rule : PasteRule E w a t c) (hk : Tree E w a k) (root : ∃ z, E z k ∧ WeakRanks.Empty E z)
    (kt : k ⊑ t) (pay : ∀ x, Play E w a k x → Pay E w c x) (b : M)
    (one : ∀ p, E p k → First E w p → ∀ q, E q k → ∀ r, E r k → Step E p q ∧ Step E p r → q = r)
    (choice : ∀ p, E p k → First E w p → Leaf E k p → E b t ∧ Step E p b ∧ Can E w a t c b)
    (reply : ∀ p, E p k → ¬First E w p → ∀ q, E q t → Step E p q → ¬E q k → Can E w a t c q) :
    ∃ s, Win E w a t c s := by
  obtain ⟨u,hu⟩ := subsetWeak H (Core.mem v0 (u1 (0 : Fin 3)) ⊔
    extraForm (u1 1) (u1 0) (u1 2) v0) ![k,w,b] t (fun q => E q k ∨ Extra E w k b q)
    (by intro q; simp only [satOr,satMem,satExtra,Option.elim]; rfl)
  have ut : u ⊑ t := fun q h => ((hu q).mp h).1
  have ku : k ⊑ u := fun q h => (hu q).mpr ⟨kt q h,.inl h⟩
  have pred {p q : M} (hp : E p t) (hq : E q u) (st : Step E p q) : E p k := by
    rcases ((hu q).mp hq).2 with h|⟨r,hr,rq,_⟩
    · exact down H hw ht.1.1 hk hp h st.1
    · exact (parentEq H hw ht.1.1 hp (kt _ hr) (ut _ hq) st rq).symm ▸ hr
  have tu : Tree E w a u := by
    apply subTree ht.1.1 ut
    intro p hp q hq pq
    rcases ((hu q).mp hq).2 with e|⟨r,hr,rq,_⟩
    · exact ku _ (down H hw ht.1.1 hk hp e pq)
    obtain ⟨_,_,f,_⟩ := ht.1.1 q (ut _ hq)
    rcases linearBelow H hw ht.1.1 hp (kt _ hr) f pq rq.1 with e|e
    · exact ku _ (down H hw ht.1.1 hk hp hr e)
    rcases betweenStep H hw ht.1.1 (kt _ hr) hp (ut _ hq) rq e pq with j|j
    · exact j ▸ ku _ hr
    · exact j.symm ▸ hq
  suffices h : PartialWin E w a t c u from (rule u h).imp fun _ e => e.1
  obtain ⟨z,hz,ez⟩ := root
  refine ⟨⟨⟨⟨tu,z,ku _ hz,ez⟩,ut⟩,?_⟩,?_⟩
  · intro x hx
    apply pay x
    refine ⟨hx.1,fun i hi => ?_⟩
    obtain ⟨p,hp,r⟩ := hx.2 i hi
    obtain ⟨q,hq,st⟩ := playExtends H hw tu hp hx (fun z hz => ((r z).mp hz).1)
    exact ⟨p,pred (ut _ hp) hq st,r⟩
  intro p hp
  by_cases pk : E p k
  · left
    have all (f : ¬First E w p) (q : M) (hq : E q t) (st : Step E p q) : E q u :=
      (hu q).mpr ⟨hq,.inr ⟨p,pk,st,.inl f⟩⟩
    refine ⟨⟨?_,?_⟩,all⟩
    · by_cases f : First E w p
      · by_cases l : Leaf E k p
        · obtain ⟨hb,st,_⟩ := choice p pk f l
          exact ⟨b,(hu b).mpr ⟨hb,.inr ⟨p,pk,st,.inr ⟨l,rfl⟩⟩⟩,st⟩
        · obtain ⟨q,hq,st⟩ := not_not.mp l
          exact ⟨q,ku q hq,st⟩
      · obtain ⟨q,hq,st⟩ := ht.2 _ (kt _ pk)
        exact ⟨q,all f q hq st,st⟩
    · intro f q hq r hr st
      have ch {x : M} (hx : E x u) (s : Step E p x) : E x k ∨ (Leaf E k p ∧ x = b) := by
        rcases ((hu x).mp hx).2 with e|⟨y,hy,yx,e⟩
        · exact .inl e
        have eq := parentEq H hw ht.1.1 (kt _ pk) (kt _ hy) (ut _ hx) s yx
        subst y; exact .inr (e.resolve_left (fun g => g f))
      rcases ch hq st.1 with e|⟨l,rfl⟩ <;> rcases ch hr st.2 with g|⟨m,j⟩
      · exact one p pk f q e r g st
      · exact (m ⟨q,e,st.1⟩).elim
      · exact (l ⟨r,g,st.2⟩).elim
      · exact j.symm
  · right
    refine ⟨fun ⟨q,hq,st⟩ => pk (pred (ut _ hp) hq st),?_⟩
    obtain ⟨r,hr,st,e⟩ := ((hu p).mp hp).2.resolve_left pk
    by_cases f : First E w r
    · obtain ⟨l,rfl⟩ := e.resolve_left (fun g => g f)
      exact (choice r hr f l).2.2
    · exact reply r hr f p (ut _ hp) st pk

theorem forceStep (H : Weak E) (hw : Omega E w) (ht : Pruned E w a t)
    (hp : E p t) (hd : Cone E t p d) (rule : PasteRule E w a d c)
    (first : First E w p → ∃ q, E q t ∧ Step E p q ∧ Can E w a t c q)
    (second : ¬First E w p → ∀ q, E q t → Step E p q → Can E w a t c q) :
    Can E w a t c p := by
  have tr := conePruned H hw ht hp hd
  have pd := (hd p).mpr ⟨hp,.inl (incSelf E _)⟩
  obtain ⟨k,hk⟩ := subsetWeak H (Core.subset v0 (u1 (0 : Fin 1))) (fun _ => p) d
    (fun q => q ⊑ p) (fun _ => satIncl ..)
  have kd : k ⊑ d := fun q h => ((hk q).mp h).1
  have bound : ∀ q, E q k → q ⊑ p := fun q h => ((hk q).mp h).2
  have tk := subTree tr.1.1 kd (fun q h r hr qr => (hk q).mpr ⟨h,incTrans qr (bound _ hr)⟩)
  obtain ⟨z,hz,ez⟩ := tr.1.2
  have root : ∃ z, E z k ∧ WeakRanks.Empty E z :=
    ⟨z,(hk z).mpr ⟨hz,fun y hy => (ez y hy).elim⟩,ez⟩
  have transfer {q : M} (hq : E q t) (st : Step E p q) (h : Can E w a t c q) :
      Can E w a d c q := by
    obtain ⟨s,b,hs,win⟩ := h
    exact ⟨s,b,coneInside H hw ht.1.1 hp hq st.1 hd hs,win⟩
  have bExists : ∃ b, First E w p → E b d ∧ Step E p b ∧ Can E w a d c b := by
    by_cases f : First E w p
    · obtain ⟨b,hb,st,h⟩ := first f
      exact ⟨b,fun _ => ⟨(hd b).mpr ⟨hb,.inr st.1⟩,st,transfer hb st h⟩⟩
    · exact ⟨p,fun h => (f h).elim⟩
  obtain ⟨b,hb⟩ := bExists
  suffices ∃ s, Win E w a d c s by
    obtain ⟨s,hs⟩ := this
    exact ⟨s,d,hd,hs⟩
  apply extendByWins H hw tr rule tk root kd
    (fun _ hx => (noBoundedPlay H hw tr.1.1 pd bound hx).elim) b
  · exact fun _ _ _ q hq r hr h => sameChild H tr.1.1 pd (kd q hq) (kd r hr)
      (bound q hq) (bound r hr) h.1 h.2
  · intro q hq f l
    have eq := leafMax H hw tk hq ((hk p).mpr ⟨pd,incSelf E _⟩) l (bound _ hq)
    subst q; exact hb f
  · intro q hq f r hr st miss
    by_cases e : q = p
    · subst q
      have rt := ((hd r).mp hr).1
      exact transfer rt st (second f r rt st)
    exact (miss ((hk r).mpr ⟨hr,prefixOnly H hw ht.1.1 hp hd (kd _ hq) (bound _ hq) e hr st⟩)).elim

def Full (E : M → M → Prop) (w a t c d : M) :=
  ∀ q, E q d ↔ E q t ∧ ∀ p, E p t → setIncl E p q → ¬Can E w a t c p

theorem fullExists (H : Weak E) (w a t c : M) : ∃ d, Full E w a t c d := by
  apply subsetWeak H (Core.ball (u1 (2 : Fin 4)) ((Core.subset v0 v1).imp
    (canWin (u2 0) (u2 1) (u2 2) (u2 3) v0).not)) ![w,a,t,c] t
    (fun q => ∀ p, E p t → p ⊑ q → ¬Can E w a t c p)
  intro q
  simp only [satBall,satImp,satIncl,satNeg,satCan,Option.elim]
  rfl

theorem fullResult (H : Weak E) (hw : Omega E w) (ht : Pruned E w a t)
    (rules : ∀ b, Pruned E w a b → b ⊑ t → PasteRule E w a b c)
    (no : ¬∃ s, Win E w a t c s) (hd : Full E w a t c d) :
    ((Pruned E w a d ∧ d ⊑ t) ∧
      ∀ p, E p d → ¬¬First E w p → ∀ q, E q t → Step E p q → E q d) ∧
      ∀ p, E p d → ¬Can E w a d c p := by
  have dt : d ⊑ t := fun q h => ((hd q).mp h).1
  have lose {p : M} (hp : E p d) := ((hd p).mp hp).2 p (dt _ hp) (incSelf E _)
  have td := subTree ht.1.1 dt fun p hp q hq pq =>
    (hd p).mpr ⟨hp,fun r hr rp => ((hd q).mp hq).2 r hr (incTrans rp pq)⟩
  have keep {p q : M} (hp : E p d) (hq : E q t) (st : Step E p q)
      (l : ¬Can E w a t c q) : E q d := by
    apply (hd q).mpr
    refine ⟨hq,fun r hr rq => ?_⟩
    obtain ⟨_,_,f,_⟩ := ht.1.1 q hq
    rcases linearBelow H hw ht.1.1 hr (dt _ hp) f rq st.1 with e|e
    · exact ((hd p).mp hp).2 _ hr e
    rcases betweenStep H hw ht.1.1 (dt _ hp) hr hq st e rq with j|j
    · subst r; exact lose hp
    · subst r; exact l
  have block {p : M} (hp : E p d) :
      (First E w p → ∃ q, E q t ∧ Step E p q ∧ Can E w a t c q) →
      (¬First E w p → ∀ q, E q t → Step E p q → Can E w a t c q) → False := by
    obtain ⟨b,hb⟩ := makeCone H t p
    exact fun first second => lose hp (forceStep H hw ht (dt _ hp) hb
      (rules b (conePruned H hw ht (dt _ hp) hb) (fun q h => ((hb q).mp h).1)) first second)
  have all (p : M) (hp : E p d) (f : ¬¬First E w p) (q : M) (hq : E q t)
      (st : Step E p q) : E q d :=
    keep hp hq st (fun h => block hp (fun _ => ⟨q,hq,st,h⟩) (fun g => (f g).elim))
  obtain ⟨z,hz,ez⟩ := ht.1.2
  have zd : E z d := by
    refine (hd z).mpr ⟨hz,?_⟩
    rintro p _ pz ⟨s,b,hb,win⟩
    have eq : b = t := extWeak H fun q => (hb q).trans
      ⟨And.left,fun h => ⟨h,.inr (fun y hy => (ez y (pz y hy)).elim)⟩⟩
    subst b; exact no ⟨s,win⟩
  refine ⟨⟨⟨⟨⟨td,z,zd,ez⟩,?_⟩,dt⟩,all⟩,?_⟩
  · intro p hp
    by_cases f : First E w p
    · obtain ⟨q,hq,st⟩ := ht.2 p (dt _ hp)
      exact ⟨q,all p hp (not_not.mpr f) q hq st,st⟩
    by_contra leaf
    exact block hp (fun g => (f g).elim) fun _ q hq st => Classical.byContradiction
      (fun h => leaf ⟨q,keep hp hq st h,st⟩)
  · rintro p hp ⟨s,k,hk,win⟩
    obtain ⟨b,hb⟩ := makeCone H t p
    have tr := conePruned H hw ht (dt _ hp) hb
    have bt : b ⊑ t := fun q h => ((hb q).mp h).1
    have sk := win.1.1.1.2
    have sb : s ⊑ b := fun q h => (hb q).mpr
      ⟨dt _ ((hk q).mp (sk _ h)).1,((hk q).mp (sk _ h)).2⟩
    apply lose hp
    suffices ∃ u, Win E w a b c u by
      obtain ⟨u,hu⟩ := this
      exact ⟨u,b,hb,hu⟩
    have pr := win.1.1.1.1
    apply extendByWins H hw tr (rules b tr bt) pr.1.1 pr.1.2 sb win.2 p win.1.2
      (fun q hq _ l => (l (pr.2 q hq)).elim)
    intro q hq f r hr st miss
    have qd := ((hk q).mp (sk _ hq)).1
    have rt := bt _ hr
    have rd : ¬ E r d := fun e =>
      miss (win.1.1.2 q hq f r ((hk r).mpr ⟨e,((hb r).mp hr).2⟩) st)
    have can : Can E w a t c r := Classical.byContradiction (fun e => rd (keep qd rt st e))
    have e : p ⊑ r := by
      rcases ((hb r).mp hr).2 with e|e
      · exact (rd (down H hw ht.1.1 td rt hp e)).elim
      · exact e
    obtain ⟨u,v,hv,hu⟩ := can
    exact ⟨u,v,coneInside H hw ht.1.1 (dt _ hp) rt e hb hv,hu⟩

theorem satHasWin (w a t c : α) (v : α → M) :
    Sat E (WeakTheory.hasWin .I w a t (WeakTheory.payoff (u1 w) (u1 c) v0)) v ↔
      ∃ s, Win E (v w) (v a) (v t) (v c) s := by
  have aux (u : Option (Option α) → M) :
      Sat E (Formula.relabel (Option.map some) (WeakTheory.payoff (u1 w) (u1 c) v0)) u ↔
      Pay E (u (u2 w)) (u (u2 c)) (u v0) := by
    let _ := Core.interpret E
    rw [Core.satisfies,Formula.realize_relabel]
    exact satPay (u1 w) (u1 c) v0 (u ∘ Option.map some)
  simp only [WeakTheory.hasWin,satEx,WeakTheory.winning,WeakTheory.strategy,WeakTheory.quasi,
    satAnd,satPruned,satIncl,satBall,satImp,satNeg,satFirst,satStep,satMem,satEq,satAll,
    satPlay,aux,Option.elim,Win]

theorem nonlosingOfSimultaneous (sim : Expected.simultaneous) : Expected.nonlosing := by
  apply (SetProof.consequence.{0} _ _).mpr
  intro M ne E H
  simp only [nonlosingSentence,onSubtrees,WeakTheory.game,satAll,satImp,satAnd,satOmega,satPruned,
    satTable,satIncl,satNeg,satHasWin,satEx,full,satExact,satMem,satBall,satCan,WeakTheory.quasi,
    satSecond,satStep,Option.elim]
  rintro w a b c t ⟨⟨⟨⟨hw,hb⟩,hc⟩,ht⟩,tb⟩ no
  obtain ⟨d,hd⟩ := fullExists H w a t c
  have h := fullResult H hw ht (fun u hu ut => pasteRule sim H hw hb hc hu (incTrans ut tb)) no hd
  exact ⟨d,⟨hd,h.1⟩,h.2⟩

open JointFoundations.FND02.Core (kuratowski graphOn isOrdSet)
open private satK from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.WeakRanks

theorem relation (H : Weak E) {n : ℕ} (p : BinaryForm (Fin n)) (v : Fin n → M)
    (a b : M) (R : M → M → Prop)
    (hr : ∀ x y, Sat E p (fun i => i.elim y (fun j => j.elim x v)) ↔ R x y) :
    ∃ r, ∀ x, E x a → ∀ y, E y b → (graphValue E r x y ↔ R x y) := by
  have h := (SetProof.consequence.{0} _ _).mp (relations p) M E H
  have k := (closeInputSemantics E _).mp h a v
  simp only [satAll,satEx,satExact,satBex,satAnd,satK,satApply,Function.comp_def,Option.elim] at k
  obtain ⟨r,g⟩ := k b
  refine ⟨r,fun x hx y hy => ?_⟩
  constructor
  · rintro ⟨z,hz,e⟩
    obtain ⟨i,_,j,_,f,u⟩ := (g z).mp hz
    obtain ⟨rfl,rfl⟩ := pairCoords e f
    exact (hr _ _).mp u
  · intro hxy
    obtain ⟨z,e,_⟩ := pairWeak H x y
    exact ⟨z,(g z).mpr ⟨x,hx,y,hy,e,(hr _ _).mpr hxy⟩,e⟩

theorem chooseRel (H : Weak E) (a b r : M)
    (total : ∀ i, E i a → ∃ j, E j b ∧ graphValue E r i j) :
    ∃ g, graphOn E g a ∧ ∀ i, E i a → ∀ j, graphValue E g i j → E j b ∧ graphValue E r i j := by
  have h := (SetProof.consequence.{0} _ _).mp WeakRanks.choice M E H
  simp only [choiceSentence,satAll,satEx,satAnd,satExact,satMem,satBex,satEval,
    satGraph,satBall,Option.elim] at h
  obtain ⟨d,hd,g,hg,k⟩ := h a b r
  have eq : d = a := extWeak H fun i => (hd i).trans ⟨And.left,fun e => ⟨e,total i e⟩⟩
  subst d
  refine ⟨g,hg,fun i hi j e => ?_⟩
  obtain ⟨l,hl,f,u⟩ := k i hi
  have eq := (hg.1.2 i hi).unique f e
  subst l; exact ⟨hl,u⟩

theorem orbitLinear (H : Weak E) {g : M} (hx : E x d) (hg : graphOn E g d)
    (closed : ∀ i, E i d → ∀ j, graphValue E g i j → E j d) :
    ∃ u, E x u ∧ u ⊑ d ∧ Stable E d g u ∧
      ∀ i, E i u → ∀ j, E j u → Reach E d g i j ∨ Reach E d g j i := by
  obtain ⟨u,hu⟩ := orbit H (g := g) hx
  have xu := (hu x).mpr ⟨hx,fun _ _ e => e⟩
  have ud : u ⊑ d := fun _ h => ((hu _).mp h).1
  have cl : Stable E d g u := fun i hi iu j e => (hu j).mpr
    ⟨closed i hi j e,fun v sv xv => sv i hi (((hu i).mp iu).2 v sv xv) j e⟩
  obtain ⟨b,hb⟩ := subsetWeak H (Core.ball (u1 (0 : Fin 3))
    (reachForm (u2 1) (u2 2) v1 v0 ⊔ reachForm (u2 1) (u2 2) v0 v1)) ![u,d,g] u
    (fun i => ∀ j, E j u → Reach E d g i j ∨ Reach E d g j i)
    (by intro z; simp only [satBall,satOr,satReach,Option.elim]; rfl)
  have xb := (hb x).mpr ⟨xu,fun j hj => .inl ((hu j).mp hj).2⟩
  have sb : Stable E d g b := by
    intro i hi ib y e
    obtain ⟨iu,k⟩ := (hb i).mp ib
    refine (hb y).mpr ⟨cl i hi iu y e,fun j hj => ?_⟩
    by_cases ji : Reach E d g j i
    · exact .inr (fun v sv jv => sv i hi (ji v sv jv) y e)
    left
    intro v sv yv
    obtain ⟨w,hw⟩ := subsetWeak H (Core.eq v0 (u1 (0 : Fin 2)) ⊔ Core.mem v0 (u1 1))
      ![i,v] d (fun z => z = i ∨ E z v)
      (by intro z; simp only [satOr,satEq,satMem,Option.elim]; rfl)
    have sw : Stable E d g w := by
      intro a ha aw z az
      refine (hw z).mpr ⟨closed a ha z az,.inr ?_⟩
      rcases ((hw a).mp aw).2 with rfl|av
      · exact (hg.1.2 _ ha).unique e az ▸ yv
      · exact sv a ha av z az
    have jw := (k j hj).resolve_right ji w sw ((hw i).mpr ⟨hi,.inl rfl⟩)
    exact ((hw j).mp jw).2.resolve_left (fun eq => ji (fun _ _ e => eq ▸ e))
  exact ⟨u,xu,ud,cl,fun i hi => ((hb i).mp (((hu i).mp hi).2 b sb xb)).2⟩

/-- Absolute lengths work because the cone has a forced past. -/
def Miss (E : M → M → Prop) (c q i j : M) :=
  ∀ b, graphValue E c i b → ∀ u, graphValue E b j u → ∀ p, E p u → ¬setIncl E p q

def Test (E : M → M → Prop) (w c q r : M) :=
  ∃ i, E i w ∧ Dom E q i ∧ Seq E w i r ∧
    ∀ j, E j i → ∀ y, graphValue E r j y → Miss E c q j y

def Failed (E : M → M → Prop) (w c s z : M) :=
  ∃ q, E q s ∧ ∃ r, kuratowski E q r z ∧ Test E w c q r

def Next (E : M → M → Prop) (z b : M) :=
  ∃ p q r s, kuratowski E p q z ∧ kuratowski E r s b ∧ Step E p r ∧ setIncl E q s

local notation "u4" x:max => some (some (some (some x)))
local notation "v3" => some (some (some none))

def missForm (c q i j : α) : Form α :=
  Core.univ ((Core.eval (u1 c) (u1 i) v0).imp (Core.univ ((Core.eval v1 (u2 j) v0).imp
    (Core.ball v0 (Core.subset v0 (u3 q)).not))))

def testForm (w c q r : α) : Form α :=
  Core.bex w (Core.domain (u1 q) v0 ⊓ (WeakTheory.sequence (u1 w) v0 (u1 r) ⊓
    Core.ball v0 (Core.univ ((Core.eval (u3 r) v1 v0).imp (missForm (u3 c) (u3 q) v1 v0)))))

def failedForm (w c s z : α) : Form α :=
  Core.bex s (Core.exist (Core.pair v1 v0 (u2 z) ⊓ testForm (u2 w) (u2 c) v1 v0))

def nextForm (z b : α) : Form α :=
  Core.exist (Core.exist (Core.exist (Core.exist (Core.pair v3 v2 (u4 z) ⊓
    (Core.pair v1 v0 (u4 b) ⊓ (WeakTheory.step v3 v1 ⊓ Core.subset v2 v0))))))

theorem satMiss (c q i j : α) (v : α → M) :
    Sat E (missForm c q i j) v ↔ Miss E (v c) (v q) (v i) (v j) := by
  simp only [missForm,satAll,satImp,satEval,satBall,satNeg,satIncl,Option.elim,Miss]

theorem satTest (w c q r : α) (v : α → M) :
    Sat E (testForm w c q r) v ↔ Test E (v w) (v c) (v q) (v r) := by
  simp only [testForm,satBex,satAnd,satDom,satSequence,satBall,satAll,satImp,satEval,satMiss,
    Option.elim,Test]

theorem satFailed (w c s z : α) (v : α → M) :
    Sat E (failedForm w c s z) v ↔ Failed E (v w) (v c) (v s) (v z) := by
  simp only [failedForm,satBex,satEx,satAnd,satK,satTest,Option.elim,Failed]

theorem satNext (z b : α) (v : α → M) :
    Sat E (nextForm z b) v ↔ Next E (v z) (v b) := by
  simp only [nextForm,satEx,satAnd,satK,satStep,satIncl,Option.elim,Next]

theorem testSet (H : Weak E) (hw : Omega E w) (c s : M) :
    ∃ b, ∀ z, E z b ↔ Failed E w c s z := by
  obtain ⟨u,hu⟩ := stringsWeak H hw w
  obtain ⟨v,hv⟩ := productWeak H s u
  obtain ⟨b,hb⟩ := subsetWeak H (failedForm (u1 (0 : Fin 3)) (u1 1) (u1 2) v0) ![w,c,s]
    v (Failed E w c s) (fun _ => satFailed ..)
  refine ⟨b,fun z => (hb z).trans ⟨And.right,fun h => ⟨(hv z).mpr ?_,h⟩⟩⟩
  obtain ⟨q,hq,r,e,i,hi,_,f,_⟩ := h
  exact ⟨q,hq,r,(hu r).mpr ⟨i,hi,f⟩,e⟩

def Above (E : M → M → Prop) (p q z : M) :=
  ∃ r s, kuratowski E r s z ∧ setIncl E p r ∧ setIncl E q s

def aboveForm (p q z : α) : Form α :=
  Core.exist (Core.exist (Core.pair v1 v0 (u2 z) ⊓
    (Core.subset (u2 p) v1 ⊓ Core.subset (u2 q) v0)))

theorem satAbove (p q z : α) (v : α → M) :
    Sat E (aboveForm p q z) v ↔ Above E (v p) (v q) (v z) := by
  simp only [aboveForm,satEx,satAnd,satK,satIncl,Option.elim,Above]

theorem failedChain (H : Weak E) (h : ∃ z, E z d)
    (serial : ∀ z, E z d → ∃ b, E b d ∧ Next E z b) :
    ∃ u, (∃ z, E z u) ∧ u ⊑ d ∧ (∀ z, E z u → ∃ b, E b u ∧ Next E z b) ∧
      ∀ z, E z u → ∀ b, E b u → ∀ p q r s, kuratowski E p q z → kuratowski E r s b →
        (p ⊑ r ∧ q ⊑ s) ∨ (r ⊑ p ∧ s ⊑ q) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨v,hv⟩ := relation H (nextForm v1 v0) Fin.elim0 d d (Next E) (fun _ _ => satNext ..)
  obtain ⟨g,hg,sel⟩ := chooseRel H d d v (by
    intro z hz
    obtain ⟨b,hb,e⟩ := serial z hz
    exact ⟨b,hb,(hv z hz b hb).mpr e⟩)
  have step {z b : M} (hz : E z d) (e : graphValue E g z b) : E b d ∧ Next E z b := by
    obtain ⟨hb,k⟩ := sel z hz b e
    exact ⟨hb,(hv z hz b hb).mp k⟩
  obtain ⟨u,xu,ud,cl,lin⟩ := orbitLinear H hx hg (fun _ hz _ e => (step hz e).1)
  have inc {z b p q r s : M} (hz : E z d) (e : Reach E d g z b)
      (zpq : kuratowski E p q z) (brs : kuratowski E r s b) : p ⊑ r ∧ q ⊑ s := by
    obtain ⟨l,hl⟩ := subsetWeak H (aboveForm (u1 (0 : Fin 2)) (u1 1) v0)
      ![p,q] d (Above E p q) (fun _ => satAbove ..)
    have st : Stable E d g l := by
      intro i hi il j ij
      obtain ⟨_,m,n,k,pm,qn⟩ := (hl i).mp il
      obtain ⟨hj,m',n',r',s',k',k'',mr,ns⟩ := step hi ij
      obtain ⟨rfl,rfl⟩ := pairCoords k k'
      exact (hl j).mpr ⟨hj,r',s',k'',incTrans pm mr.1,incTrans qn ns⟩
    obtain ⟨_,_,_,pair,le⟩ := (hl b).mp (e l st
      ((hl z).mpr ⟨hz,p,q,zpq,incSelf E _,incSelf E _⟩))
    obtain ⟨rfl,rfl⟩ := pairCoords pair brs
    exact le
  refine ⟨u,⟨x,xu⟩,ud,?_,fun z hz b hb _ _ _ _ f k =>
    (lin z hz b hb).imp (fun e => inc (ud _ hz) e f k) (fun e => inc (ud _ hb) e k f)⟩
  intro z hz
  obtain ⟨b,e⟩ := (hg.1.1 z).mp (ud _ hz)
  exact ⟨b,cl z (ud _ hz) hz b e,(step (ud _ hz) e).2⟩

theorem failedMinimal (H : Weak E) (hw : Omega E w) (ht : Tree E w a t)
    (hc : Table E w t c) (win : Win E w a b c s)
    (hf : ∀ z, E z k ↔ Failed E w c s z)
    (he : ∀ x, E x k → ∀ y, E y k → (graphValue E r x y ↔ Next E x y)) :
    MinimalOn E k r := by
  rintro d dk ne
  by_contra bad
  obtain ⟨u,⟨z,hz⟩,ud,more,lin⟩ := failedChain H ne (by
    intro x hx
    by_contra h
    exact bad ⟨x,hx,fun y hy e => h ⟨y,hy,(he _ (dk _ hx) _ (dk _ hy)).mp e⟩⟩)
  have test {x p q : M} (hx : E x u) (pair : kuratowski E p q x) : E p s ∧ Test E w c p q := by
    obtain ⟨p',hp,q',k',f⟩ := (hf _).mp (dk _ (ud _ hx))
    obtain ⟨rfl,rfl⟩ := pairCoords pair k'
    exact ⟨hp,f⟩
  let Proj := fun p => ∃ x, E x u ∧ ∃ q, kuratowski E p q x
  obtain ⟨v,hv⟩ := subsetWeak H (Core.bex (u1 (0 : Fin 1)) (Core.exist (Core.pair v2 v0 v1)))
    (fun _ => u) s Proj (by intro p; simp only [satBex,satEx,satK,Option.elim,Proj])
  have vs : v ⊑ s := fun _ h => ((hv _).mp h).1
  obtain ⟨p,hp,q,pq,_⟩ := (hf z).mp (dk z (ud _ hz))
  have nv : ∃ p, E p v := ⟨p,(hv p).mpr ⟨hp,z,hz,q,pq⟩⟩
  have grow (x : M) (hx : E x v) : ∃ y, E y v ∧ Step E x y := by
    obtain ⟨_,i,hi,j,ij⟩ := (hv x).mp hx
    obtain ⟨l,hl,x',j',y,m,ij',lm,st,_⟩ := more i hi
    obtain ⟨rfl,rfl⟩ := pairCoords ij ij'
    exact ⟨y,(hv y).mpr ⟨(test hl lm).1,l,hl,m,lm⟩,st⟩
  have line (x : M) (hx : E x v) (y : M) (hy : E y v) : x ⊑ y ∨ y ⊑ x := by
    obtain ⟨_,i,hi,j,f⟩ := (hv x).mp hx
    obtain ⟨_,l,hl,m,g⟩ := (hv y).mp hy
    exact (lin i hi l hl x j y m f g).imp And.left And.left
  obtain ⟨l,hl⟩ := subsetWeak H (Core.bex (u1 (0 : Fin 1)) (Core.subset v1 v0))
    (fun _ => v) s (fun x => ∃ y, E y v ∧ x ⊑ y)
    (by intro x; simp only [satBex,satIncl,Option.elim])
  have vl : v ⊑ l := fun x h => (hl x).mpr ⟨vs _ h,x,h,incSelf E _⟩
  have ls : l ⊑ s := fun x h => ((hl x).mp h).1
  have ts := win.1.1.1.1.1.1
  have tl := subTree ts ls (by
    intro x hx y hy xy
    obtain ⟨_,m,hm,e⟩ := (hl y).mp hy
    exact (hl x).mpr ⟨hx,m,hm,incTrans xy e⟩)
  obtain ⟨x,play⟩ := chainPlay H hw tl nv vl grow line
  have pay := win.2 x ⟨play.1,fun i hi => by
    obtain ⟨q,hq,e⟩ := play.2 i hi
    exact ⟨q,ls q hq,e⟩⟩
  simp only [Pay,WeakTheory.payoff,WeakTheory.hit,satBex,satEx,satAnd,satEval,satBall,satIncl,
    Option.elim] at pay
  obtain ⟨i,hi,row,erow,all⟩ := pay
  obtain ⟨m,hm,n,dn,hin⟩ := cofinal H hw ts nv vs grow i hi
  obtain ⟨_,j,hj,f,jf⟩ := (hv m).mp hm
  obtain ⟨_,n',_,dn',sf,miss⟩ := test hj jf
  have eq := extWeak H fun z => (dn z).trans (dn' z).symm
  subst n'
  obtain ⟨y,hy,gy⟩ := (sf.2 i hin).exists
  obtain ⟨code,ecode,node,hn,sub⟩ := all y hy
  obtain ⟨row',e',grow',codes⟩ := hc.2 i hi
  have eq := (hc.1.1.2 i hi).unique erow e'
  subst row'
  obtain ⟨code',g',ct⟩ := codes y hy
  have e := (grow'.1.2 y hy).unique g' ecode
  subst code'
  obtain ⟨len,hlen,sn,_⟩ := ht node (ct node hn)
  obtain ⟨u',hu',rr⟩ := play.2 len hlen
  have eq := extWeak H fun z => (rr z).trans (restrictInc H sn play.1 sub z).symm
  subst u'
  obtain ⟨_,o,ho,no⟩ := (hl node).mp hu'
  obtain ⟨_,j',hj',f',jf'⟩ := (hv o).mp ho
  rcases lin j hj j' hj' m f o f' jf jf' with h|h
  · obtain ⟨_,_,_,dom,_,fail⟩ := test hj' jf'
    obtain ⟨z,hz,e⟩ := gy
    exact fail i (domInc dn dom h.1 i hin) y ⟨z,h.2 _ hz,e⟩ row erow code ecode node hn no
  · exact miss i hin y gy row erow code ecode node hn (incTrans no h.1)

/-- Only demand uniqueness of the graph on its intended domain. -/
def Ranked (E : M → M → Prop) (w c s f : M) :=
  ∀ z, Failed E w c s z → ∃ i, graphValue E f z i ∧
    (∀ j, graphValue E f z j → j = i) ∧ isOrdSet E i ∧
    ∀ b, Failed E w c s b → Next E z b → ∃ j, E j i ∧ graphValue E f b j

def rankedForm (w c s f : α) : Form α :=
  Core.univ ((failedForm (u1 w) (u1 c) (u1 s) v0).imp (Core.exist (
    Core.eval (u2 f) v1 v0 ⊓
    (Core.univ ((Core.eval (u3 f) v2 v0).imp (Core.eq v0 v1)) ⊓
    (ordCheck v0 ⊓ Core.univ ((failedForm (u3 w) (u3 c) (u3 s) v0).imp
      ((nextForm v2 v0).imp (Core.bex v1 (Core.eval (u4 f) v1 v0)))))))))

theorem satRanked (H : Weak E) (w c s f : α) (v : α → M) :
    Sat E (rankedForm w c s f) v ↔ Ranked E (v w) (v c) (v s) (v f) := by
  simp only [rankedForm,satAll,satImp,satFailed,satEx,satAnd,satEval,satEq,satOrd H,
    satNext,satBex,Option.elim,Ranked]

theorem certify (H : Weak E) (hw : Omega E w) (ht : Tree E w a t)
    (hc : Table E w t c) (win : Win E w a b c s) : ∃ f, Ranked E w c s f := by
  obtain ⟨k,hk⟩ := testSet H hw c s
  obtain ⟨r,hr⟩ := relation H (nextForm v1 v0) Fin.elim0 k k (Next E) (fun _ _ => satNext ..)
  obtain ⟨f,hf,h⟩ := rankGraph H (failedMinimal H hw ht hc win hk hr)
  refine ⟨f,fun z e => ?_⟩
  have hz := (hk z).mpr e
  obtain ⟨i,⟨g,o⟩,l⟩ := h z hz
  exact ⟨i,g,fun _ q => (hf.1.2 z hz).unique q g,o,fun y hy st =>
    l y ((hk y).mpr hy) ((hr z hz y ((hk y).mpr hy)).mpr st)⟩

theorem fixedPoint (H : Weak E) (a b z e : M) (za : E z a) (zb : E z b)
    (op : M → M → M → M → Prop)
    (edges : ∀ x, E x a → ∀ y, E y b → ∀ i, E i a → ∀ j, E j b →
      ∀ p q, kuratowski E x y p → kuratowski E i j q → (graphValue E e p q ↔ op x y i j)) :
    ∃ r, ∀ i, E i a → ∀ j, E j b → (graphValue E r i j ↔
      (i = z ∧ j = z) ∨ ∃ x, E x a ∧ ∃ y, E y b ∧ graphValue E r x y ∧ op x y i j) := by
  obtain ⟨d,hd⟩ := productWeak H a b
  obtain ⟨o,ho,_⟩ := pairWeak H z z
  obtain ⟨prod,hprod⟩ := productWeak H d d
  obtain ⟨g,hg⟩ := subsetWeak H (Core.mem v0 (u1 (0 : Fin 1))) (fun _ => e)
    prod (fun x => E x e) (fun _ => Iff.rfl)
  have bound {x y : M} (h : graphValue E g x y) : E y d := by
    obtain ⟨p,hp,k⟩ := h
    obtain ⟨_,_,_,hy,f⟩ := (hprod p).mp ((hg p).mp hp).1
    exact (pairCoords f k).2 ▸ hy
  have gedges (x : M) (hx : E x a) (y : M) (hy : E y b) (i : M) (hi : E i a)
      (j : M) (hj : E j b) (p q : M) (f : kuratowski E x y p) (k : kuratowski E i j q) :
      graphValue E g p q ↔ op x y i j := by
    rw [← edges x hx y hy i hi j hj p q f k]
    constructor
    · rintro ⟨m,hm,u⟩; exact ⟨m,((hg m).mp hm).2,u⟩
    · rintro ⟨m,hm,u⟩
      exact ⟨m,(hg m).mpr ⟨(hprod m).mpr ⟨p,(hd p).mpr ⟨x,hx,y,hy,f⟩,
        q,(hd q).mpr ⟨i,hi,j,hj,k⟩,u⟩,hm⟩,u⟩
  obtain ⟨r,hr⟩ := subsetWeak H (reachForm (u1 (0 : Fin 3)) (u1 1) (u1 2) v0) ![d,g,o]
    d (Reach E d g o) (fun _ => satReach ..)
  obtain ⟨l,hl⟩ := subsetWeak H (Core.eq v0 (u1 (0 : Fin 3)) ⊔
    Core.bex (u1 1) (Core.eval (u2 2) v0 v1)) ![o,r,g] d
    (fun i => i = o ∨ ∃ j, E j r ∧ graphValue E g j i)
    (by intro i; simp only [satOr,satEq,satBex,satEval,Option.elim]; rfl)
  have closed : Stable E d g r := by
    intro i hi ir j ij
    obtain ⟨_,h⟩ := (hr i).mp ir
    exact (hr j).mpr ⟨bound ij,fun v sv ov => sv i hi (h v sv ov) j ij⟩
  refine ⟨r,fun i hi j hj => ?_⟩
  constructor
  · rintro ⟨q,hq,k⟩
    have st : Stable E d g l := by
      intro x hx xl y xy
      have xr : E x r := by
        rcases ((hl x).mp xl).2 with eq|⟨p,hp,px⟩
        · subst x; exact (hr o).mpr ⟨hx,fun _ _ h => h⟩
        · exact closed p ((hr p).mp hp).1 hp _ px
      exact (hl y).mpr ⟨bound xy,.inr ⟨x,xr,xy⟩⟩
    have ql := ((hr q).mp hq).2 l st ((hl o).mpr ⟨(hd o).mpr ⟨z,za,z,zb,ho⟩,.inl rfl⟩)
    rcases ((hl q).mp ql).2 with eq|⟨p,hp,pq⟩
    · subst q; exact .inl (pairCoords k ho)
    obtain ⟨x,hx,y,hy,f⟩ := (hd p).mp ((hr p).mp hp).1
    exact .inr ⟨x,hx,y,hy,⟨p,hp,f⟩,(gedges x hx y hy i hi j hj p q f k).mp pq⟩
  · rintro (⟨rfl,rfl⟩|⟨x,hx,y,hy,⟨p,hp,f⟩,op'⟩)
    · exact ⟨o,(hr o).mpr ⟨(hd o).mpr ⟨_,hi,_,hj,ho⟩,fun _ _ h => h⟩,ho⟩
    obtain ⟨q,k,_⟩ := pairWeak H i j
    exact ⟨q,closed p ((hr p).mp hp).1 hp q
      ((gedges x hx y hy i hi j hj p q f k).mpr op'),k⟩

theorem makeFixed (H : Weak E) (a b z : M) (za : E z a) (zb : E z b)
    {n : ℕ} (form : BinaryForm (Fin n)) (v : Fin n → M) (op : M → M → M → M → Prop)
    (sat : ∀ p q x y i j, kuratowski E x y p → kuratowski E i j q →
      (Sat E form (fun l => l.elim q (fun m => m.elim p v)) ↔ op x y i j)) :
    ∃ r, ∀ i, E i a → ∀ j, E j b → (graphValue E r i j ↔
      (i = z ∧ j = z) ∨ ∃ x, E x a ∧ ∃ y, E y b ∧ graphValue E r x y ∧ op x y i j) := by
  obtain ⟨d,hd⟩ := productWeak H a b
  obtain ⟨e,he⟩ := relation H form v d d _ (fun _ _ => Iff.rfl)
  apply fixedPoint H a b z e za zb op
  intro x hx y hy i hi j hj p q f k
  exact (he p ((hd p).mpr ⟨x,hx,y,hy,f⟩) q ((hd q).mpr ⟨i,hi,j,hj,k⟩)).trans
    (sat p q x y i j f k)

theorem satSucc (x y : α) (v : α → M) :
    Sat E (Core.successor x y) v ↔ Succ E (v x) (v y) := by
  simp only [Core.successor,satAll,satIff,satOr,satMem,satEq,Option.elim,Succ]

theorem succEq (H : Weak E) (h : Succ E x y) (k : Succ E x z) : y = z :=
  extWeak H fun i => (h i).trans (k i).symm

theorem predEq (H : Weak E) (h : Succ E x z) (k : Succ E y z) : x = y := by
  rcases (k x).mp ((h x).mpr (.inr rfl)) with e|e
  · rcases (h y).mp ((k y).mpr (.inr rfl)) with f|f
    · exact (noCycle H x y e f).elim
    · exact f.symm
  · exact e

omit [Nonempty M] in
theorem succNotZero {E : M → M → Prop} (hz : WeakRanks.Empty E z) (h : Succ E i z) : False :=
  hz i ((h i).mpr (.inr rfl))

theorem zeroEq (H : Weak E) (h : WeakRanks.Empty E x) (k : WeakRanks.Empty E y) : x = y :=
  extWeak H fun i => iff_of_false (h i) (k i)

local notation "v4" => some (some (some (some none)))
local notation "v5" => some (some (some (some (some none))))
def pairedOp (p q : α) (f : Form (Option (Option (Option (Option α))))) : Form α :=
  Core.exist (Core.exist (Core.exist (Core.exist
    (Core.pair v3 v2 (u4 p) ⊓ (Core.pair v1 v0 (u4 q) ⊓ f)))))

theorem satPaired {p q x y i j : M} (h : kuratowski E x y p) (k : kuratowski E i j q)
    (u v : α) (f : Form (Option (Option (Option (Option α))))) (s : α → M)
    (pu : s u = p) (qv : s v = q) :
    Sat E (pairedOp u v f) s ↔ Sat E f
      (fun a => a.elim j (fun b => b.elim i (fun c => c.elim y (fun d => d.elim x s)))) := by
  simp only [pairedOp,satEx,satAnd,satK,Option.elim,pu,qv]
  constructor
  · rintro ⟨_,_,_,_,h',k',e⟩
    obtain ⟨rfl,rfl⟩ := pairCoords h h'
    obtain ⟨rfl,rfl⟩ := pairCoords k k'
    exact e
  · exact fun e => ⟨x,y,i,j,h,k,e⟩

def Apart (E : M → M → Prop) (w r i : M) :=
  ∀ x, E x w → graphValue E r i x → ∀ j, E j w → ∀ y, E y w → graphValue E r j y →
    (x = y → i = j) ∧ ¬Succ E x y ∧ ¬Succ E y x

def apartForm (w r i : α) : Form α :=
  Core.ball w ((Core.eval (u1 r) (u1 i) v0).imp (Core.ball (u1 w) (Core.ball (u2 w)
    ((Core.eval (u3 r) v1 v0).imp (((Core.eq v2 v0).imp (Core.eq (u3 i) v1)) ⊓
      ((Core.successor v2 v0).not ⊓ (Core.successor v0 v2).not))))))

theorem satApart (w r i : α) (s : α → M) :
    Sat E (apartForm w r i) s ↔ Apart E (s w) (s r) (s i) := by
  simp only [apartForm,satBall,satImp,satEval,satEq,satNeg,satSucc,satAnd,Option.elim,Apart]

theorem doubleGraph (H : Weak E) (hw : Omega E w) (hz : E z w) (ez : WeakRanks.Empty E z) :
    ∃ r, (∀ i, E i w → ∃ x, E x w ∧ i ⊑ x ∧ graphValue E r i x) ∧ ∀ i, E i w → Apart E w r i := by
  obtain ⟨r,hr⟩ := makeFixed H w w z hz hz (n := 0) (pairedOp v1 v0
    (Core.successor v3 v1 ⊓ Core.exist (Core.successor v3 v0 ⊓ Core.successor v0 v1))) Fin.elim0
    (fun x y i j => Succ E x i ∧ ∃ l, Succ E y l ∧ Succ E l j) (by
      intro p q x y i j h k
      rw [satPaired h k _ _ _ _ rfl rfl]
      simp only [satAnd,satSucc,satEx,Option.elim])
  refine ⟨r,?_,?_⟩
  · apply inductionWeak H hw (Core.bex (u1 (0 : Fin 2)) (Core.subset v1 v0 ⊓ Core.eval (u2 1) v1 v0)) ![w,r]
      (fun i => ∃ x, E x w ∧ i ⊑ x ∧ graphValue E r i x)
      (by intro i; simp only [satBex,satAnd,satIncl,satEval,Option.elim]; rfl)
    · intro i ei
      have eq := zeroEq H ei ez
      subst i; exact ⟨z,hz,incSelf E _,(hr z hz z hz).mpr (.inl ⟨rfl,rfl⟩)⟩
    · rintro i j hi sj ⟨x,hx,ix,g⟩
      obtain ⟨j',hj,h⟩ := hw.1.2 i hi
      have eq := succEq H h sj
      subst j'
      obtain ⟨m,hm,u⟩ := hw.1.2 x hx
      obtain ⟨y,hy,v⟩ := hw.1.2 m hm
      have im : E i m := by
        rcases ordCompare H (natFacts H hw i hi).1 (natFacts H hw x hx).1 with e|e|e
        · exact (u _).mpr (.inr e)
        · exact (u _).mpr (.inl e)
        · exact (noCycle H x x (ix _ e) (ix _ e)).elim
      have jm : j ⊑ m := fun t ht => ((sj t).mp ht).elim
        (fun h => (u t).mpr (.inl (ix _ h))) (fun h => h.symm ▸ im)
      exact ⟨y,hy,fun t ht => (v t).mpr (.inl (jm t ht)),(hr j hj y hy).mpr (.inr ⟨i,hi,x,hx,g,sj,m,u,v⟩)⟩
  · have base {j y : M} (hj : E j w) (hy : E y w) (e : graphValue E r j y) :
        (z = y → z = j) ∧ ¬Succ E z y ∧ ¬Succ E y z := by
      refine ⟨?_,?_,succNotZero ez⟩
      · rintro rfl
        rcases (hr j hj z hy).mp e with h|⟨_,_,_,_,_,_,_,_,v⟩
        · exact h.1.symm
        · exact (succNotZero ez v).elim
      · intro s
        rcases (hr j hj y hy).mp e with ⟨_,rfl⟩|⟨_,_,_,_,_,_,m,u,v⟩
        · exact succNotZero ez s
        · have eq := predEq H v s
          subst m; exact succNotZero ez u
    apply inductionWeak H hw (apartForm (u1 (0 : Fin 2)) (u1 1) v0) ![w,r]
      (Apart E w r) (fun _ => satApart ..)
    · intro i ei x hx g j hj y hy f
      have eq := zeroEq H ei ez
      subst i
      rcases (hr z hz x hx).mp g with ⟨_,rfl⟩|⟨_,_,_,_,_,u,_⟩
      · exact base hj hy f
      · exact (succNotZero ez u).elim
    · intro i k hi sk ih x hx g j hj y hy f
      obtain ⟨k',hk,h⟩ := hw.1.2 i hi
      have eq := succEq H h sk
      subst k'
      rcases (hr j hj y hy).mp f with ⟨rfl,rfl⟩|⟨l,hl,b,hb,gb,sj,n,v,v'⟩
      · have e := base hk hx g
        exact ⟨fun eq => (e.1 eq.symm).symm,e.2.2,e.2.1⟩
      rcases (hr k hk x hx).mp g with ⟨rfl,_⟩|⟨i',_,a,ha,ga,sk',m,u,u'⟩
      · exact (succNotZero ez sk).elim
      have eq := predEq H sk' sk
      subst i'
      obtain ⟨inj,h1,h2⟩ := ih a ha ga l hl b hb gb
      refine ⟨?_,?_,?_⟩
      · rintro rfl
        have eq := predEq H u' v'
        subst n
        have eq := inj (predEq H u v)
        subst l; exact succEq H sk sj
      · intro e
        have eq := predEq H e v'
        subst n
        have eq := predEq H u' v
        subst m; exact h1 u
      · intro e
        have eq := predEq H e u'
        subst m
        have eq := predEq H v' u
        subst n; exact h2 v

def Names (E : M → M → Prop) (w d r p n : M) :=
  ∃ i, E i w ∧ setIncl E n i ∧ graphValue E r i p ∧ ∀ q, E q d → graphValue E r i q → q = p

def namesForm (w d r p n : α) : Form α :=
  Core.bex w (Core.subset (u1 n) v0 ⊓ (Core.eval (u1 r) v0 (u1 p) ⊓ Core.ball (u1 d)
    ((Core.eval (u2 r) v1 v0).imp (Core.eq v0 (u2 p)))))

theorem satNames (w d r p n : α) (v : α → M) :
    Sat E (namesForm w d r p n) v ↔ Names E (v w) (v d) (v r) (v p) (v n) := by
  simp only [namesForm,satBex,satAnd,satIncl,satEval,satBall,satImp,satEq,Option.elim,Names]

def Fork (E : M → M → Prop) (w r l h i p j q : M) :=
  ∃ m, E m w ∧ graphValue E r i m ∧
    ((Succ E m j ∧ graphValue E l p q) ∨
      (∃ n, Succ E m n ∧ Succ E n j ∧ graphValue E h p q))

def forkForm (w r l h i p j q : α) : Form α :=
  Core.bex w (Core.eval (u1 r) (u1 i) v0 ⊓
    ((Core.successor v0 (u1 j) ⊓ Core.eval (u1 l) (u1 p) (u1 q)) ⊔
      Core.exist (Core.successor v1 v0 ⊓
        (Core.successor v0 (u2 j) ⊓ Core.eval (u2 h) (u2 p) (u2 q)))))

theorem satFork (w r l h i p j q : α) (v : α → M) :
    Sat E (forkForm w r l h i p j q) v ↔ Fork E (v w) (v r) (v l) (v h)
      (v i) (v p) (v j) (v q) := by
  simp only [forkForm,satBex,satAnd,satEval,satOr,satSucc,satEx,Option.elim,Fork]

def Single (E : M → M → Prop) (d f : M) :=
  ∀ p, E p d → ∀ q, E q d → ∀ r, E r d → graphValue E f p q → graphValue E f p r → q = r

theorem binaryNames (H : Weak E) (hw : Omega E w) (hz : E z w) (ez : WeakRanks.Empty E z)
    (zd : E z d) {l h : M} (left : Single E d l) (right : Single E d h) :
    ∃ f, Names E w d f z z ∧ ∀ p n k, E n w → (k = n ∨ Succ E n k) → E p d → Names E w d f p n → ∀ q, E q d →
      graphValue E l p q ∨ graphValue E h p q → Names E w d f q k := by
  obtain ⟨r,total,apart⟩ := doubleGraph H hw hz ez
  obtain ⟨f,hf⟩ := makeFixed H w d z hz zd (n := 4) (pairedOp v1 v0
    (forkForm (u4 (u2 0)) (u4 (u2 1)) (u4 (u2 2)) (u4 (u2 3)) v3 v2 v1 v0))
    ![w,r,l,h] (Fork E w r l h) (by
      intro p q x y i j e k
      rw [satPaired e k _ _ _ _ rfl rfl]
      simp only [satFork,Option.elim]; rfl)
  refine ⟨f,⟨z,hz,incSelf E _,(hf z hz z zd).mpr (.inl ⟨rfl,rfl⟩),?_⟩,?_⟩
  · intro q hq e
    rcases (hf z hz q hq).mp e with h|⟨_,_,_,_,_,_,_,_,h⟩
    · exact h.2
    rcases h with h|⟨_,_,h,_⟩
    · exact (succNotZero ez h.1).elim
    · exact (succNotZero ez h).elim
  rintro p len next hlen sk hp ⟨i,hi,le,g,uniq⟩ q hq step
  obtain ⟨m,hm,im,gm⟩ := total i hi
  obtain ⟨n,hn,sn⟩ := hw.1.2 m hm
  obtain ⟨b,hb,sb⟩ := hw.1.2 n hn
  have ln : next ⊑ n := by
    have lm := incTrans le im
    rcases sk with eq|sk
    · subst next; exact fun t ht => (sn t).mpr (.inl (lm t ht))
    have ln : E len n := by
      by_cases e : len = m
      · exact (sn _).mpr (.inr e)
      rcases ordCompare H (natFacts H hw len hlen).1 (natFacts H hw m hm).1 with e'|e'|e'
      · contradiction
      · exact (sn _).mpr (.inl e')
      · exact (noCycle H m m (lm _ e') (lm _ e')).elim
    exact fun t ht => ((sk t).mp ht).elim (fun h => (sn t).mpr (.inl (lm t h))) (fun h => h.symm ▸ ln)
  rcases step with e|e
  · refine ⟨n,hn,ln,(hf n hn q hq).mpr (.inr ⟨i,hi,p,hp,g,m,hm,gm,.inl ⟨sn,e⟩⟩),?_⟩
    intro x hx gx
    rcases (hf n hn x hx).mp gx with ⟨rfl,_⟩|⟨j,hj,y,hy,gy,a,ha,ga,v⟩
    · exact (succNotZero ez sn).elim
    obtain ⟨inj,_,dis⟩ := apart i hi m hm gm j hj a ha ga
    rcases v with ⟨s,u⟩|⟨k,t,s,_⟩
    · have eq := inj (predEq H sn s)
      subst j
      have eq := uniq y hy gy
      subst y; exact left p hp x hx q hq u e
    · have eq := predEq H s sn
      subst k; exact (dis t).elim
  · refine ⟨b,hb,fun t ht => (sb t).mpr (.inl (ln t ht)),(hf b hb q hq).mpr (.inr ⟨i,hi,p,hp,g,m,hm,gm,.inr ⟨n,sn,sb,e⟩⟩),?_⟩
    intro x hx gx
    rcases (hf b hb x hx).mp gx with ⟨rfl,_⟩|⟨j,hj,y,hy,gy,a,ha,ga,v⟩
    · exact (succNotZero ez sb).elim
    obtain ⟨inj,dis,_⟩ := apart i hi m hm gm j hj a ha ga
    rcases v with ⟨s,_⟩|⟨k,t,s,u⟩
    · have eq := predEq H s sb
      subst a; exact (dis sn).elim
    · have eq := predEq H s sb
      subst k
      have eq := inj (predEq H sn t)
      subst j
      have eq := uniq y hy gy
      subst y; exact right p hp x hx q hq u e

theorem appendSeq (H : Weak E) (sj : Succ E i j)
    (hp : Seq E a i p) (hy : E y a) (add : Added E p i y q) : Seq E a j q := by
  have ii : ¬E i i := fun h => noCycle H i i h h
  constructor
  · intro z hz
    rcases (add z).mp hz with e|e
    · obtain ⟨l,hl,u⟩ := hp.1 z e
      exact ⟨l,(sj l).mpr (.inl hl),u⟩
    · exact ⟨i,(sj i).mpr (.inr rfl),y,hy,e⟩
  intro l hl
  rcases (sj l).mp hl with h|eq
  · obtain ⟨x,⟨hx,z,hz,k⟩,u⟩ := hp.2 l h
    refine ⟨x,⟨hx,z,(add z).mpr (.inl hz),k⟩,?_⟩
    rintro b ⟨hb,m,hm,f⟩
    rcases (add m).mp hm with e|e
    · exact u b ⟨hb,m,e,f⟩
    · exact (ii ((pairCoords f e).1 ▸ h)).elim
  · subst l
    obtain ⟨z,k,_⟩ := pairWeak H i y
    refine ⟨y,⟨hy,z,(add z).mpr (.inr k),k⟩,?_⟩
    rintro b ⟨_,m,hm,f⟩
    rcases (add m).mp hm with e|e
    · exact (ii (entryBound hp.1 (show graphValue E p i b from ⟨m,e,f⟩)).1).elim
    · exact (pairCoords f e).2

def Raise (E : M → M → Prop) (p q : M) :=
  ∃ i j f x y, Dom E p j ∧ Succ E i j ∧ Restr E p i f ∧ graphValue E p i x ∧
    Succ E x y ∧ Added E f i y q

def raiseForm (p q : α) : Form α :=
  Core.exist (Core.exist (Core.exist (Core.exist (Core.exist
    (Core.domain (u4 (u1 p)) v3 ⊓ (Core.successor v4 v3 ⊓
     (Core.restriction (u4 (u1 p)) v4 v2 ⊓ (Core.eval (u4 (u1 p)) v4 v1 ⊓
      (Core.successor v1 v0 ⊓ addCheck v2 v4 v0 (u4 (u1 q)))))))))))

theorem satRaise (H : Weak E) (p q : α) (v : α → M) :
    Sat E (raiseForm p q) v ↔ Raise E (v p) (v q) := by
  simp only [raiseForm,satEx,satAnd,satDom,satSucc,satRestr,satEval,satAdd H,Option.elim,Raise]

omit [Nonempty M] in
theorem emptySeq (hz : WeakRanks.Empty E z) (a : M) : Seq E a z z :=
  ⟨fun i h => (hz i h).elim,fun i h => (hz i h).elim⟩

theorem emptyUnique (H : Weak E) (hz : WeakRanks.Empty E z) (hp : Seq E a z p) : p = z :=
  zeroEq H (fun x hx => by obtain ⟨i,hi,_⟩ := hp.1 x hx; exact hz i hi) hz

def Strings (E : M → M → Prop) (w d : M) := ∀ p, E p d ↔ ∃ i, E i w ∧ Seq E w i p

theorem countStrings (H : Weak E) (hw : Omega E w) (hd : Strings E w d) :
    ∃ f, ∀ i, E i w → ∀ p, Seq E w i p → Names E w d f p i := by
  obtain ⟨z,hz,ez⟩ := hw.1.1
  have zd := (hd z).mpr ⟨z,hz,emptySeq ez w⟩
  obtain ⟨l,hl⟩ := relation H (Core.exist (Core.domain v2 v0 ⊓ addCheck v2 v0
    (u3 (0 : Fin 1)) v1)) (fun _ => z) d d (fun p q => ∃ i, Dom E p i ∧ Added E p i z q)
    (by intro p q; simp only [satEx,satAnd,satDom,satAdd H,Option.elim])
  obtain ⟨h,hh⟩ := relation H (raiseForm v1 v0) Fin.elim0 d d (Raise E) (fun _ _ => satRaise H ..)
  have left : Single E d l := by
    intro p hp q hq r hr e k
    obtain ⟨i,di,u⟩ := (hl p hp q hq).mp e
    obtain ⟨j,dj,v⟩ := (hl p hp r hr).mp k
    have eq := extWeak H fun n => (di n).trans (dj n).symm
    subst j; exact (addWeak H p i z).unique u v
  have right : Single E d h := by
    intro p hp q hq r hr e k
    obtain ⟨i,j,b,x,y,dj,sj,rb,gx,sy,u⟩ := (hh p hp q hq).mp e
    obtain ⟨i',j',b',x',y',dj',sj',rb',gx',sy',v⟩ := (hh p hp r hr).mp k
    have eq := extWeak H fun n => (dj n).trans (dj' n).symm
    subst j'
    have eq := predEq H sj sj'
    subst i'
    have eq := extWeak H fun n => (rb n).trans (rb' n).symm
    subst b'
    obtain ⟨m,_,f⟩ := (hd p).mp hp
    have eq := (f.2 i (entryBound f.1 gx).1).unique ⟨(entryBound f.1 gx).2,gx⟩
      ⟨(entryBound f.1 gx').2,gx'⟩
    subst x'
    have eq := succEq H sy sy'
    subst y'
    exact (addWeak H b i y).unique u v
  obtain ⟨f,base,step⟩ := binaryNames H hw hz ez zd left right
  have level : ∀ i, E i w → ∀ p, Seq E w i p → Names E w d f p i := by
    apply inductionWeak H hw (Core.univ ((seqCheck (u2 (0 : Fin 3)) v1 v0).imp
      (namesForm (u2 0) (u2 1) (u2 2) v0 v1))) ![w,d,f]
      (fun i => ∀ p, Seq E w i p → Names E w d f p i)
      (by intro i; simp only [satAll,satImp,satSeq,satNames,Option.elim]; rfl)
    · intro i ei p fp
      have eq := zeroEq H ei ez
      subst i
      exact (emptyUnique H ez fp).symm ▸ base
    intro i j hi sj ih q fq
    obtain ⟨j',hj,sk⟩ := hw.1.2 i hi
    have eq := succEq H sj sk
    subst j'
    obtain ⟨p,fp,x,hx,add⟩ := splitSeq H sj fq
    have pd := (hd p).mpr ⟨i,hi,fp⟩
    have mem {y r : M} (hy : E y w) (e : Added E p i y r) :=
      (hd r).mpr ⟨j,hj,appendSeq H sj fp hy e⟩
    suffices ∀ y, E y w → ∀ r, E r d → Added E p i y r → Names E w d f r j from
      this x hx q (mem hx add) add
    apply inductionWeak H hw (Core.ball (u1 (1 : Fin 6))
      ((addCheck (u2 3) (u2 4) v1 v0).imp (namesForm (u2 0) (u2 1) (u2 2) v0 (u2 5))))
      ![w,d,f,p,i,j] (fun y => ∀ r, E r d → Added E p i y r → Names E w d f r j)
      (by intro y; simp only [satBall,satImp,satAdd H,satNames,Option.elim]; rfl)
    · intro y ey r hr e
      have eq := zeroEq H ey ez
      subst y
      exact step p i j hi (.inr sj) pd (ih p fp) r hr (.inl ((hl p pd r hr).mpr ⟨i,seqDom fp,e⟩))
    intro y b hy sy prev r hr e
    obtain ⟨m,em,_⟩ := addWeak H p i y
    have hm := mem hy em
    have fm := appendSeq H sj fp hy em
    obtain ⟨u,pu,_⟩ := pairWeak H i y
    exact step m j j hj (.inl rfl) hm (prev m hm em) r hr (.inr ((hh m hm r hr).mpr
      ⟨i,j,p,y,b,seqDom fm,sj,restrictInc H fp fm (fun n hn => (em n).mpr (.inl hn)),
        ⟨u,(em u).mpr (.inr pu),pu⟩,sy,e⟩))
  exact ⟨f,level⟩

variable {f g l m n u v : M}

/-- A slot is present only when its uniquely decoded test survives.
The length condition makes old slots invariant under extension. -/
def Slot (E : M → M → Prop) (w t c d g q i z : M) :=
  ∃ r, E r d ∧ graphValue E g i r ∧ (∀ y, E y d → graphValue E g i y → y = r) ∧
    (∃ j, Dom E r j ∧ setIncl E j i) ∧
    ∃ p, E p t ∧ setIncl E p q ∧ kuratowski E p r z ∧ Test E w c p r

def slotForm (w t c d g q i z : α) : Form α :=
  Core.bex d (Core.eval (u1 g) (u1 i) v0 ⊓
    (Core.ball (u1 d) ((Core.eval (u2 g) (u2 i) v0).imp (Core.eq v0 v1)) ⊓
    (Core.exist (Core.domain v1 v0 ⊓ Core.subset v0 (u2 i)) ⊓
     Core.bex (u1 t) (Core.subset v0 (u2 q) ⊓ (Core.pair v0 v1 (u2 z) ⊓
       testForm (u2 w) (u2 c) v0 v1)))))

theorem satSlot (w t c d g q i z : α) (v : α → M) :
    Sat E (slotForm w t c d g q i z) v ↔ Slot E (v w) (v t) (v c) (v d) (v g) (v q) (v i) (v z) := by
  simp only [slotForm,satBex,satAnd,satEval,satBall,satImp,satEq,satEx,satDom,satIncl,satK,
    satTest,Option.elim,Slot]

def Cert (E : M → M → Prop) (w a t c q s f : M) :=
  Win E w a t c s ∧ E q s ∧ Ranked E w c s f

def certForm (w a t c q s f : α) : Form α :=
  WeakTheory.winning .I w a t s (WeakTheory.payoff (u1 w) (u1 c) v0) ⊓
    (Core.mem q s ⊓ rankedForm w c s f)

theorem satCert (H : Weak E) (w a t c q s f : α) (v : α → M) :
    Sat E (certForm w a t c q s f) v ↔ Cert E (v w) (v a) (v t) (v c) (v q) (v s) (v f) := by
  simp only [certForm,satAnd,satWin,satMem,satRanked H,Cert]

theorem slotUnique (H : Weak E) (ht : Tree E w a t) (hq : E q t)
    (h : Slot E w t c d g q i x) (k : Slot E w t c d g q i y) : x = y := by
  obtain ⟨r,_,_,un,_,p,hp,pq,e,j,_,dj,sj,_⟩ := h
  obtain ⟨r',hr',gr',_,_,b,hb,bq,e',l,_,dl,sl,_⟩ := k
  have eq := un r' hr' gr'
  subst r'
  have eq := extWeak H fun z => (seqDom sj z).trans (seqDom sl z).symm
  subst l
  obtain ⟨m,_,fp,_⟩ := ht p hp
  obtain ⟨n,_,fb,_⟩ := ht b hb
  obtain ⟨_,_,fq,_⟩ := ht q hq
  have eq := extWeak H fun z => (seqDom fp z).trans (dj z).symm
  subst m
  have eq := extWeak H fun z => (seqDom fb z).trans (dl z).symm
  subst n
  have eq := incEq H (seqInc H fp fb fq pq bq (incSelf E _))
    (seqInc H fb fp fq bq pq (incSelf E _))
  subst b
  exact (pairWeak H p r).unique e e'

theorem slotStable (H : Weak E) (ht : Tree E w a t) (hp : E p t) (hq : E q t)
    (pq : p ⊑ q) (dn : Dom E p n) (le : i ⊑ n) :
    Slot E w t c d g p i z ↔ Slot E w t c d g q i z := by
  constructor
  · rintro ⟨r,h1,h2,h3,h4,b,hb,bp,k⟩
    exact ⟨r,h1,h2,h3,h4,b,hb,incTrans bp pq,k⟩
  rintro ⟨r,h1,h2,h3,⟨j,dj,ji⟩,b,hb,bq,k,tt⟩
  refine ⟨r,h1,h2,h3,⟨j,dj,ji⟩,b,hb,?_,k,tt⟩
  obtain ⟨l,_,dl,f,_⟩ := tt
  obtain ⟨_,_,fp,_⟩ := ht p hp
  obtain ⟨_,_,fq,_⟩ := ht q hq
  obtain ⟨_,_,fb,_⟩ := ht b hb
  apply seqInc H fb fp fq bq pq
  intro x hx
  exact (seqDom fp x).mpr ((dn x).mp (le x (ji x ((dj x).mpr
    ((seqDom f x).mp ((dl x).mpr ((seqDom fb x).mp hx)))))))

theorem slotRank (H : Weak E) (hw : Omega E w) (ht : Tree E w a t)
    (h : Cert E w a t c q s f) (k : Slot E w t c d g q i z) :
    ∃ x, graphValue E f z x ∧ (∀ y, graphValue E f z y → y = x) ∧ isOrdSet E x := by
  obtain ⟨r,_,_,_,_,p,hp,pq,e,tt⟩ := k
  obtain ⟨x,v,un,o,_⟩ := h.2.2 z ⟨p,down H hw ht h.1.1.1.1.1.1.1 hp h.2.1 pq,r,e,tt⟩
  exact ⟨x,v,un,o⟩

def MatchAt (E : M → M → Prop) (w t c d g q f l n : M) :=
  ∀ i, E i n → ∀ z, Slot E w t c d g q i z → ∀ x, graphValue E f z x ↔ graphValue E l z x

def matchForm (w t c d g q f l n : α) : Form α :=
  Core.ball n (Core.univ ((slotForm (u2 w) (u2 t) (u2 c) (u2 d) (u2 g) (u2 q) v1 v0).imp
    (Core.univ ((Core.eval (u3 f) v1 v0).iff (Core.eval (u3 l) v1 v0)))))

theorem satMatch (w t c d g q f l n : α) (v : α → M) :
    Sat E (matchForm w t c d g q f l n) v ↔
      MatchAt E (v w) (v t) (v c) (v d) (v g) (v q) (v f) (v l) (v n) := by
  simp only [matchForm,satBall,satAll,satImp,satSlot,satIff,satEval,Option.elim,MatchAt]

def Best (E : M → M → Prop) (w a t c d g q f n : M) :=
  ∀ i, E i n → ∀ u l, Cert E w a t c q u l → MatchAt E w t c d g q f l i →
    ∀ z, Slot E w t c d g q i z → ∀ x, graphValue E f z x → ∀ y, E y x → ¬graphValue E l z y

def bestForm (w a t c d g q f n : α) : Form α :=
  Core.ball n (Core.univ (Core.univ ((certForm (u3 w) (u3 a) (u3 t) (u3 c) (u3 q) v1 v0).imp
    ((matchForm (u3 w) (u3 t) (u3 c) (u3 d) (u3 g) (u3 q) (u3 f) v0 v2).imp
      (Core.univ ((slotForm (u4 w) (u4 t) (u4 c) (u4 d) (u4 g) (u4 q) v3 v0).imp
        (Core.univ ((Core.eval (u4 (u1 f)) v1 v0).imp
          (Core.ball v0 (Core.eval v3 v2 v0).not)))))))))

theorem satBest (H : Weak E) (w a t c d g q f n : α) (v : α → M) :
    Sat E (bestForm w a t c d g q f n) v ↔
      Best E (v w) (v a) (v t) (v c) (v d) (v g) (v q) (v f) (v n) := by
  simp only [bestForm,satBall,satAll,satImp,satCert H,satMatch,satSlot,satEval,satNeg,Option.elim,Best]

theorem leastBelow (H : Weak E) [Fintype α] (p : Form (Option α)) (v : α → M)
    (P : M → Prop) (sat : ∀ x, Sat E p (fun i => i.elim x v) ↔ P x)
    (o : isOrdSet E x) (h : P x) : ∃ y, P y ∧ ∀ b, E b y → ¬P b := by
  obtain ⟨d,hd⟩ := subsetWeak H p v x P sat
  by_cases ne : ∃ y, E y d
  · obtain ⟨y,hy,k⟩ := minimalWeak H d ne
    obtain ⟨yx,hp⟩ := (hd y).mp hy
    exact ⟨y,hp,fun b by' hb => k b ((hd b).mpr ⟨o.1 y yx b by',hb⟩) by'⟩
  · exact ⟨x,h,fun b bx hb => ne ⟨b,(hd b).mpr ⟨bx,hb⟩⟩⟩

theorem bestTransfer (H : Weak E) (hw : Omega E w) (hn : E n w)
    (h : Best E w a t c d g q f n) (e : MatchAt E w t c d g q f l n) :
    Best E w a t c d g q l n := by
  intro i hi s b k m z hz x hx
  exact h i hi s b k (fun j hj y hy r =>
    (e j ((natFacts H hw n hn).1.1 i hi j hj) y hy r).trans (m j hj y hy r))
    z hz x ((e i hi z hz x).mpr hx)

theorem bestExists (H : Weak E) (hw : Omega E w) (ht : Tree E w a t)
    (d g : M) (start : ∃ s f, Cert E w a t c q s f) :
    ∀ n, E n w → ∃ s f, Cert E w a t c q s f ∧ Best E w a t c d g q f n := by
  apply inductionWeak H hw (Core.exist (Core.exist
    (certForm (u3 (0 : Fin 7)) (u3 1) (u3 2) (u3 3) (u3 6) v1 v0 ⊓
      bestForm (u3 0) (u3 1) (u3 2) (u3 3) (u3 4) (u3 5) (u3 6) v0 v2)))
    ![w,a,t,c,d,g,q] (fun n => ∃ s f, Cert E w a t c q s f ∧ Best E w a t c d g q f n)
    (by intro n; simp only [satEx,satAnd,satCert H,satBest H,Option.elim]; rfl)
  · intro z ez
    obtain ⟨s,f,h⟩ := start
    exact ⟨s,f,h,fun i hi => (ez i hi).elim⟩
  rintro n m hn sm ⟨s,f,h,k⟩
  by_cases sl : ∃ z, Slot E w t c d g q n z
  · obtain ⟨z,hz⟩ := sl
    obtain ⟨x,hx,_,ox⟩ := slotRank H hw ht h hz
    let P := fun y => ∃ u l, Cert E w a t c q u l ∧ MatchAt E w t c d g q f l n ∧ graphValue E l z y
    obtain ⟨y,⟨u,l,cl,eq,gy⟩,least⟩ := leastBelow H
      (Core.exist (Core.exist (certForm (u3 (0 : Fin 10)) (u3 1) (u3 2) (u3 3) (u3 6) v1 v0 ⊓
        (matchForm (u3 0) (u3 2) (u3 3) (u3 4) (u3 5) (u3 6) (u3 7) v0 (u3 8) ⊓
          Core.eval v0 (u3 9) v2)))) ![w,a,t,c,d,g,q,f,n,z] P
      (by intro y; simp only [satEx,satAnd,satCert H,satMatch,satEval,Option.elim,P]; rfl)
      ox ⟨s,f,h,fun _ _ _ _ _ => Iff.rfl,hx⟩
    refine ⟨u,l,cl,?_⟩
    intro i hi
    rcases (sm i).mp hi with e|e
    · exact bestTransfer H hw hn k eq i e
    subst i
    intro v b cb mb r hr j gj y' lt gy'
    have qr := h.1.1.1.1.2 q h.2.1
    have same := slotUnique H ht qr hr hz
    subst r
    obtain ⟨_,_,uniq,_⟩ := slotRank H hw ht cl hz
    have je := (uniq _ gj).trans (uniq _ gy).symm
    subst j
    exact least y' lt ⟨v,b,cb,fun _ hi _ he r => (eq _ hi _ he r).trans (mb _ hi _ he r),gy'⟩
  · refine ⟨s,f,h,?_⟩
    intro i hi
    rcases (sm i).mp hi with e|e
    · exact k i e
    · subst i; exact fun _ _ _ _ z hz => (sl ⟨z,hz⟩).elim

theorem certDown (H : Weak E) (hw : Omega E w) (ht : Tree E w a t)
    (hp : E p t) (pq : p ⊑ q) (h : Cert E w a t c q s f) : Cert E w a t c p s f :=
  ⟨h.1,down H hw ht h.1.1.1.1.1.1.1 hp h.2.1 pq,h.2.2⟩

theorem inheritBest (H : Weak E) (hw : Omega E w) (ht : Tree E w a t)
    (hp : E p t) (pq : p ⊑ q) (dn : Dom E p n) (dm : Dom E q m)
    (h : Cert E w a t c q s f) (k : Best E w a t c d g q f m)
    (h' : Cert E w a t c q u l) (k' : Best E w a t c d g p l n) :
    Best E w a t c d g p f n ∧ MatchAt E w t c d g p l f n := by
  have qt := h.1.1.1.1.2 q h.2.1
  obtain ⟨n',hn,fp,_⟩ := ht p hp
  have eq := extWeak H fun z => (seqDom fp z).trans (dn z).symm
  subst n'
  have on' := (natFacts H hw n hn).1
  have stable {i z : M} (hi : E i n) := slotStable (c := c) (d := d) (g := g) (z := z)
    H ht hp qt pq dn (on'.1 i hi)
  suffices mt : MatchAt E w t c d g p l f n from ⟨bestTransfer H hw hn k' mt,mt⟩
  let Same := fun i => ∀ z, Slot E w t c d g p i z → ∀ x, graphValue E l z x ↔ graphValue E f z x
  obtain ⟨b,hb⟩ := subsetWeak H (Core.univ
    ((slotForm (u2 (0 : Fin 8)) (u2 1) (u2 2) (u2 3) (u2 4) (u2 5) v1 v0).imp
      (Core.univ ((Core.eval (u3 6) v1 v0).iff (Core.eval (u3 7) v1 v0))))).not
    ![w,t,c,d,g,p,l,f] n (fun i => ¬Same i)
    (by intro i; simp only [satNeg,satAll,satImp,satSlot,satIff,satEval,Option.elim,Same]; rfl)
  by_contra fail
  obtain ⟨i,hi,minimal⟩ := minimalWeak H b (by
    by_contra empty
    exact fail (fun j hj => Classical.byContradiction (fun e => empty ⟨j,(hb j).mpr ⟨hj,e⟩⟩)))
  obtain ⟨hin,diff⟩ := (hb i).mp hi
  have prev : MatchAt E w t c d g p l f i := fun j hj =>
    Classical.byContradiction (fun e => minimal j ((hb j).mpr ⟨on'.1 i hin j hj,e⟩) hj)
  apply diff
  intro z hz
  have zq := (stable hin).mp hz
  obtain ⟨x,hx,ux,ox⟩ := slotRank H hw ht h zq
  obtain ⟨y,hy,uy,oy⟩ := slotRank H hw ht h' zq
  rcases ordCompare H ox oy with e|e|e
  · subst y
    exact fun v => ⟨fun a => (uy v a).symm ▸ hx,fun a => (ux v a).symm ▸ hy⟩
  · exact (k' i hin s f (certDown H hw ht hp pq h) prev z hz y hy x e hx).elim
  · exact (k i (domInc dn dm pq i hin) u l h' (fun j hj r hr a =>
      (prev j hj r ((stable (on'.1 i hin j hj)).mpr hr) a).symm) z zq x hx y e hy).elim

def Kept (E : M → M → Prop) (w a t c d g q s f : M) :=
  Cert E w a t c q s f ∧ ∀ p, E p t → setIncl E p q → ∀ n, Dom E p n → Best E w a t c d g p f n

def keptForm (w a t c d g q s f : α) : Form α :=
  certForm w a t c q s f ⊓ Core.ball t ((Core.subset v0 (u1 q)).imp
    (Core.univ ((Core.domain v1 v0).imp
      (bestForm (u2 w) (u2 a) (u2 t) (u2 c) (u2 d) (u2 g) v1 (u2 f) v0))))

theorem satKept (H : Weak E) (w a t c d g q s f : α) (v : α → M) :
    Sat E (keptForm w a t c d g q s f) v ↔
      Kept E (v w) (v a) (v t) (v c) (v d) (v g) (v q) (v s) (v f) := by
  simp only [keptForm,satAnd,satCert H,satBall,satImp,satIncl,satAll,satDom,satBest H,
    Option.elim,Kept]

theorem keptDown (H : Weak E) (hw : Omega E w) (ht : Tree E w a t)
    (hp : E p t) (pq : p ⊑ q) (h : Kept E w a t c d g q s f) : Kept E w a t c d g p s f :=
  ⟨certDown H hw ht hp pq h.1,fun r hr e => h.2 r hr (incTrans e pq)⟩

theorem keptChild (H : Weak E) (hw : Omega E w) (ht : Tree E w a t)
    (h : Kept E w a t c d g p s f) (hq : E q s) (st : Step E p q) :
    ∃ u l, Kept E w a t c d g q u l := by
  have qt := h.1.1.1.1.1.2 _ hq
  have pt := h.1.1.1.1.1.2 _ h.1.2.1
  have cf : Cert E w a t c q s f := ⟨h.1.1,hq,h.1.2.2⟩
  obtain ⟨m,hm,fq,_⟩ := ht q qt
  obtain ⟨u,l,cl,k⟩ := bestExists H hw ht d g ⟨s,f,cf⟩ m hm
  refine ⟨u,l,cl,?_⟩
  intro r hr rq n dn
  rcases linearBelow H hw ht hr pt fq rq st.1 with e|e
  · exact (inheritBest H hw ht hr rq dn (seqDom fq) cl k cf (h.2 r hr e n dn)).1
  rcases betweenStep H hw ht pt hr qt st e rq with j|j
  · subst r
    exact (inheritBest H hw ht pt rq dn (seqDom fq) cl k cf (h.2 p pt (incSelf E _) n dn)).1
  · subst r
    have eq := extWeak H fun z => (seqDom fq z).trans (dn z).symm
    subst n; exact k

theorem keptRoot (H : Weak E) (hw : Omega E w) (ht : Tree E w a t)
    (hc : Table E w t c) (win : Win E w a b c s) (d g : M) :
    ∃ z, WeakRanks.Empty E z ∧ ∃ f, Kept E w a b c d g z s f := by
  obtain ⟨f,hf⟩ := certify H hw ht hc win
  obtain ⟨z,hz,ez⟩ := win.1.1.1.1.1.2
  refine ⟨z,ez,f,⟨win,hz,hf⟩,?_⟩
  intro p _ pz n dn i hi
  obtain ⟨_,x,hx,_⟩ := (dn i).mp hi
  exact (ez x (pz _ hx)).elim

def Live (E : M → M → Prop) (w a t c d g q : M) :=
  ∃ s f, Kept E w a t c d g q s f

def liveForm (w a t c d g q : α) : Form α :=
  Core.exist (Core.exist (keptForm (u2 w) (u2 a) (u2 t) (u2 c) (u2 d) (u2 g) (u2 q) v1 v0))

theorem satLive (H : Weak E) (w a t c d g q : α) (v : α → M) :
    Sat E (liveForm w a t c d g q) v ↔ Live E (v w) (v a) (v t) (v c) (v d) (v g) (v q) := by
  simp only [liveForm,satEx,satKept H,Option.elim,Live]

theorem liveStep (H : Weak E) (hw : Omega E w) (ht : Tree E w a t)
    (h : Live E w a t c d g p) :
    (∃ q, E q t ∧ Step E p q ∧ Live E w a t c d g q) ∧
    (¬First E w p → ∀ q, E q t → Step E p q → Live E w a t c d g q) := by
  obtain ⟨s,f,k⟩ := h
  obtain ⟨q,hq,st⟩ := k.1.1.1.1.1.1.2 _ k.1.2.1
  exact ⟨⟨q,k.1.1.1.1.1.2 q hq,st,keptChild H hw ht k hq st⟩,
    fun nf r hr e => keptChild H hw ht k (k.1.1.1.1.2 p k.1.2.1 nf r hr e) e⟩

theorem failures (H : Weak E) (hc : Table E w b c) (loss : ¬Pay E w c x) :
    ∃ y, Seq E w w y ∧ ∀ i, E i w → ∀ j, graphValue E y i j → Miss E c x i j := by
  obtain ⟨r,hr⟩ := relation H (missForm (u2 (0 : Fin 2)) (u2 1) v1 v0)
    ![c,x] w w (Miss E c x) (fun _ _ => satMiss ..)
  obtain ⟨y,hy,sel⟩ := chooseRel H w w r (by
    intro i hi
    obtain ⟨row,er,gr,_⟩ := hc.2 i hi
    by_contra none
    apply loss
    simp only [Pay,WeakTheory.payoff,WeakTheory.hit,satBex,satEx,satAnd,satEval,satBall,satIncl,
      Option.elim]
    refine ⟨i,hi,row,er,fun j hj => ?_⟩
    by_contra h
    apply none
    refine ⟨j,hj,(hr i hi j hj).mpr ?_⟩
    intro m em u eu p hp px
    have eq := (hc.1.1.2 i hi).unique em er
    subst m; exact h ⟨u,eu,p,hp,px⟩)
  have sy : Seq E w w y := by
    constructor
    · intro p hp
      obtain ⟨i,hi,j,k⟩ := hy.2 p hp
      exact ⟨i,hi,j,(sel i hi j ⟨p,hp,k⟩).1,k⟩
    · intro i hi
      obtain ⟨j,e,u⟩ := hy.1.2 i hi
      exact ⟨j,⟨(sel i hi j e).1,e⟩,fun a ha => u a ha.2⟩
  exact ⟨y,sy,fun i hi j e => (hr i hi j (sel i hi j e).1).mp (sel i hi j e).2⟩

theorem seqPrefix (H : Weak E) (f : Seq E a w x) (nw : n ⊑ w) :
    ∃ p, Seq E a n p ∧ p ⊑ x := by
  obtain ⟨p,hp⟩ := subsetWeak H (Core.bex (u1 (0 : Fin 1)) (Core.exist (Core.pair v1 v0 v2)))
    (fun _ => n) x (fun z => ∃ i, E i n ∧ ∃ y, kuratowski E i y z)
    (by intro z; simp only [satBex,satEx,satK,Option.elim])
  refine ⟨p,⟨?_,?_⟩,fun z h => ((hp z).mp h).1⟩
  · intro z h
    obtain ⟨hx,i,hi,y,k⟩ := (hp z).mp h
    exact ⟨i,hi,y,(entryBound f.1 (show graphValue E x i y from ⟨z,hx,k⟩)).2,k⟩
  · intro i hi
    obtain ⟨y,⟨hy,z,hz,k⟩,un⟩ := f.2 i (nw _ hi)
    refine ⟨y,⟨hy,z,(hp z).mpr ⟨hz,i,hi,y,k⟩,k⟩,?_⟩
    rintro b ⟨hb,u,hu,e⟩
    exact un b ⟨hb,u,((hp u).mp hu).1,e⟩

theorem playPrefix (H : Weak E) (hw : Omega E w) (h : Play E w a t x) (hn : E n w) :
    ∃ p, E p t ∧ Seq E a n p ∧ p ⊑ x := by
  obtain ⟨p,fp,px⟩ := seqPrefix H h.1 (natFacts H hw n hn).2
  obtain ⟨q,hq,r⟩ := h.2 n hn
  have eq := extWeak H fun z => (r z).trans (restrictInc H fp h.1 px z).symm
  exact ⟨p,eq ▸ hq,fp,px⟩

def Recorded (E : M → M → Prop) (w a t c d g x y n z b : M) :=
  (∃ p r, kuratowski E p r z ∧ Dom E p n ∧ setIncl E p x ∧ setIncl E r y) ∧
  ∃ q, E q t ∧ setIncl E q x ∧ ∃ s f, Kept E w a t c d g q s f ∧
    graphValue E f z b ∧ ∃ m, Dom E q m ∧ ∃ i, E i m ∧ Slot E w t c d g q i z

local notation "u5" x:max => some (some (some (some (some x))))
local notation "u6" x:max => some (some (some (some (some (some x)))))

def recordedForm (w a t c d g x y n z b : α) : Form α :=
  Core.exist (Core.exist (Core.pair v1 v0 (u2 z) ⊓ (Core.domain v1 (u2 n) ⊓
    (Core.subset v1 (u2 x) ⊓ Core.subset v0 (u2 y))))) ⊓
  Core.bex t (Core.subset v0 (u1 x) ⊓ Core.exist (Core.exist
    (keptForm (u3 w) (u3 a) (u3 t) (u3 c) (u3 d) (u3 g) v2 v1 v0 ⊓
     (Core.eval v0 (u3 z) (u3 b) ⊓ Core.exist (Core.domain v3 v0 ⊓
       Core.bex v0 (slotForm (u5 w) (u5 t) (u5 c) (u5 d) (u5 g) v4 v0 (u5 z)))))))

theorem satRecorded (H : Weak E) (w a t c d g x y n z b : α) (v : α → M) :
    Sat E (recordedForm w a t c d g x y n z b) v ↔
    Recorded E (v w) (v a) (v t) (v c) (v d) (v g) (v x) (v y) (v n) (v z) (v b) := by
  simp only [recordedForm,satEx,satAnd,satK,satDom,satIncl,satBex,satKept H,satEval,satSlot,
    Option.elim,Recorded]

def Enumeration (E : M → M → Prop) (w d g : M) :=
  Strings E w d ∧ ∀ i, E i w → ∀ p, Seq E w i p → Names E w d g p i

theorem recordAll (H : Weak E) (hw : Omega E w) (ht : Tree E w a t)
    (enum : Enumeration E w d g) (hx : Play E w a t x) (hy : Seq E w w y)
    (miss : ∀ i, E i w → ∀ j, graphValue E y i j → Miss E c x i j)
    (live : ∀ q, E q t → q ⊑ x → Live E w a t c d g q)
    (hn : E n w) : ∃ z b, Recorded E w a t c d g x y n z b ∧ isOrdSet E b := by
  obtain ⟨p,hp,fp,px⟩ := playPrefix H hw hx hn
  obtain ⟨r,fr,ry⟩ := seqPrefix H hy (natFacts H hw n hn).2
  obtain ⟨z,k,_⟩ := pairWeak H p r
  obtain ⟨i,hi,ni,gi,un⟩ := enum.2 n hn r fr
  obtain ⟨m,hm,sm⟩ := hw.1.2 i hi
  obtain ⟨q,hq,fq,qx⟩ := playPrefix H hw hx hm
  have pq := seqInc H fp fq hx.1 px qx (fun j hj => (sm j).mpr (.inl (ni j hj)))
  have slot : Slot E w t c d g q i z := by
    refine ⟨r,(enum.1 r).mpr ⟨n,hn,fr⟩,gi,un,⟨n,seqDom fr,ni⟩,p,hp,pq,k,n,hn,seqDom fp,fr,?_⟩
    rintro j hj b ⟨v,hv,e⟩ row er code ec node hnode sub
    exact miss j ((natFacts H hw n hn).2 _ hj) b ⟨v,ry _ hv,e⟩ row er code ec node hnode
      (incTrans sub px)
  obtain ⟨s,f,kept⟩ := live q hq qx
  obtain ⟨b,hb,_,o⟩ := slotRank H hw ht kept.1 slot
  exact ⟨z,b,⟨⟨p,r,k,seqDom fp,px,ry⟩,q,hq,qx,s,f,kept,hb,m,seqDom fq,i,
    (sm i).mpr (.inr rfl),slot⟩,o⟩

theorem recordedLater (H : Weak E) (hw : Omega E w) (ht : Tree E w a t)
    (h : Kept E w a t c d g p s f) (hp : E p t) (pq : p ⊑ q)
    (dn : Dom E p n) (hi : E i n) (slot : Slot E w t c d g p i z) (e : graphValue E f z b)
    (k : Kept E w a t c d g q u l) : Failed E w c u z ∧ graphValue E l z b := by
  have kp := keptDown H hw ht hp pq k
  have eq := (inheritBest H hw ht hp (incSelf E _) dn dn kp.1
    (kp.2 p hp (incSelf E _) n dn) h.1 (h.2 p hp (incSelf E _) n dn)).2
  refine ⟨?_,(eq i hi z slot b).mp e⟩
  obtain ⟨r,_,_,_,_,a',ha,ap,pair,test⟩ := slot
  exact ⟨a',(certDown H hw ht ha ap kp.1).2.1,r,pair,test⟩

theorem recordDrop (H : Weak E) (hw : Omega E w) (ht : Tree E w a t)
    (hx : Play E w a t x) (hy : Seq E w w y)
    (h : Recorded E w a t c d g x y n z b) (k : Recorded E w a t c d g x y m v l)
    (sm : Succ E n m) : E l b := by
  obtain ⟨⟨p,r,pr,dn,px,ry⟩,q,hq,qx,s,f,ks,gb,j,dj,i,ij,sl⟩ := h
  obtain ⟨⟨p',r',pr',dm,px',ry'⟩,q',hq',qx',s',f',ks',gl,j',dj',i',ij',sl'⟩ := k
  have data {p r z q i n : M} (e : kuratowski E p r z) (dom : Dom E p n)
      (slot : Slot E w t c d g q i z) : Seq E a n p ∧ Seq E w n r := by
    obtain ⟨_,_,_,_,_,_,hp,_,e',u,_,du,fr,_⟩ := slot
    obtain ⟨rfl,rfl⟩ := pairCoords e' e
    obtain ⟨m,_,fp,_⟩ := ht _ hp
    have eq := extWeak H fun z => (seqDom fp z).trans (dom z).symm
    have eq' := extWeak H fun z => (du z).trans (dom z).symm
    subst m u; exact ⟨fp,fr⟩
  obtain ⟨fp,fr⟩ := data pr dn sl
  obtain ⟨fp',fr'⟩ := data pr' dm sl'
  have nm : n ⊑ m := fun i hi => (sm i).mpr (.inl hi)
  have step : Next E z v := ⟨p,r,p',r',pr,pr',
    ⟨seqInc H fp fp' hx.1 px px' nm,n,dn,m,dm,sm⟩,seqInc H fr fr' hy ry ry' nm⟩
  have drop {u g : M} (rk : Ranked E w c u g) (z' : Failed E w c u z ∧ graphValue E g z b)
      (v' : Failed E w c u v ∧ graphValue E g v l) : E l b := by
    obtain ⟨a',_,un,_,decr⟩ := rk z z'.1
    obtain ⟨j,hj,gj⟩ := decr v v'.1 step
    obtain ⟨_,_,un',_⟩ := rk v v'.1
    have eq := (un' j gj).trans (un' l v'.2).symm
    have eq' := un b z'.2
    subst j a'; exact hj
  rcases linearBelow H hw ht hq hq' hx.1 qx qx' with e|e
  · exact drop ks'.1.2.2 (recordedLater H hw ht ks hq e dj ij sl gb ks')
      (recordedLater H hw ht ks' hq' (incSelf E _) dj' ij' sl' gl ks')
  · exact drop ks.1.2.2 (recordedLater H hw ht ks hq (incSelf E _) dj ij sl gb ks)
      (recordedLater H hw ht ks' hq' e dj' ij' sl' gl ks)

theorem livePay (H : Weak E) (hw : Omega E w) (ht : Tree E w a t)
    (hc : Table E w b c) (enum : Enumeration E w d g) (hx : Play E w a t x)
    (live : ∀ q, E q t → q ⊑ x → Live E w a t c d g q) : Pay E w c x := by
  by_contra loss
  obtain ⟨y,hy,miss⟩ := failures H hc loss
  obtain ⟨zero,hz,_⟩ := hw.1.1
  have total := fun n (hn : E n w) => recordAll H hw ht enum hx hy miss live hn
  obtain ⟨z,b,h,o⟩ := total zero hz
  let Occurs := fun l => ∃ n, E n w ∧ ∃ v, Recorded E w a t c d g x y n v l
  obtain ⟨l,⟨n,hn,v,hv⟩,least⟩ := leastBelow H
    (Core.bex (u1 (0 : Fin 8)) (Core.exist (recordedForm (u3 0) (u3 1) (u3 2) (u3 3)
      (u3 4) (u3 5) (u3 6) (u3 7) v1 v0 v2))) ![w,a,t,c,d,g,x,y] Occurs
    (by intro l; simp only [satBex,satEx,satRecorded H,Option.elim,Occurs]; rfl)
    o ⟨zero,hz,z,h⟩
  obtain ⟨m,hm,sm⟩ := hw.1.2 n hn
  obtain ⟨v',l',hv',_⟩ := total m hm
  exact least l' (recordDrop H hw ht hx hy hv hv' sm) ⟨m,hm,v',hv'⟩

/-- Construct a bounded relation with no extraneous pairs, including for
parameter contexts with additional distinguished variables. -/
theorem separateRows (H : Weak E) [Fintype α] (p : BinaryForm α) (v : α → M)
    (a b : M) (R : M → M → Prop)
    (hr : ∀ x y, Sat E p (fun i => i.elim y (fun j => j.elim x v)) ↔ R x y) :
    ∃ r, ∀ x y, graphValue E r x y ↔ E x a ∧ E y b ∧ R x y := by
  let e := Fintype.equivFin α
  let form := Formula.relabel (Option.map (Option.map e)) p
  obtain ⟨u,hu⟩ := relation H form (v ∘ e.symm) a b R (by
    intro x y
    rw [← hr]
    let _ := Core.interpret E
    simp only [form,Core.satisfies,Formula.realize_relabel]
    apply iff_of_eq
    congr 1
    funext i
    rcases i with _|(_|j) <;> simp [Function.comp_def])
  obtain ⟨d,hd⟩ := productWeak H a b
  obtain ⟨r,h⟩ := subsetWeak H (Core.mem v0 (u1 (0 : Fin 1))) (fun _ => u)
    d (fun z => E z u) (fun _ => Iff.rfl)
  refine ⟨r,fun x y => ?_⟩
  constructor
  · rintro ⟨z,hz,k⟩
    obtain ⟨dz,uz⟩ := (h z).mp hz
    obtain ⟨i,hi,j,hj,k'⟩ := (hd z).mp dz
    obtain ⟨rfl,rfl⟩ := pairCoords k k'
    exact ⟨hi,hj,(hu x hi y hj).mp ⟨z,uz,k⟩⟩
  · rintro ⟨hx,hy,e⟩
    obtain ⟨z,hz,k⟩ := (hu x hx y hy).mpr e
    exact ⟨z,(h z).mpr ⟨(hd z).mpr ⟨x,hx,y,hy,k⟩,hz⟩,k⟩

def Pick (E : M → M → Prop) (f i p q : M) :=
  ∃ z, kuratowski E i p z ∧ graphValue E f z q

def Follows (E : M → M → Prop) (w b f i q : M) :=
  ∀ p, E p b → First E w p → ∀ r, E r b → Step E p r → setIncl E r q → Pick E f i p r

def followsForm (w b f i q : α) : Form α :=
  Core.ball b ((WeakTheory.turn .I (u1 w) v0).imp (Core.ball (u1 b)
    ((WeakTheory.step v1 v0).imp ((Core.subset v0 (u2 q)).imp
      (Core.exist (Core.pair (u3 i) v2 v0 ⊓ Core.eval (u3 f) v0 v1))))))

theorem satFollows (w b f i q : α) (v : α → M) :
    Sat E (followsForm w b f i q) v ↔ Follows E (v w) (v b) (v f) (v i) (v q) := by
  simp only [followsForm,satBall,satImp,satFirst,satStep,satIncl,satEx,satAnd,satK,satEval,
    Option.elim,Follows,Pick]

theorem pickReplies (H : Weak E) (u b r : M) :
    ∃ f, (∀ i p x y, Pick E f i p x → Pick E f i p y → x = y) ∧
      ∀ i, E i u → ∀ p, E p b → (∃ q, E q b ∧ Step E p q ∧ graphValue E r i q) →
      ∃ q, E q b ∧ Step E p q ∧ graphValue E r i q ∧ Pick E f i p q := by
  obtain ⟨d,hd⟩ := productWeak H u b
  obtain ⟨l,hl⟩ := relation H (Core.exist (Core.exist (Core.pair v1 v0 v3 ⊓
    (WeakTheory.step v0 v2 ⊓ Core.eval (u4 (0 : Fin 1)) v1 v2)))) (fun _ => r) d b
    (fun z q => ∃ i p, kuratowski E i p z ∧ Step E p q ∧ graphValue E r i q)
    (by intro z q; simp only [satEx,satAnd,satK,satStep,satEval,Option.elim])
  have h := (SetProof.consequence.{0} _ _).mp WeakRanks.choice M E H
  simp only [choiceSentence,satAll,satEx,satAnd,satExact,satMem,satBex,satEval,
    satGraph,satBall,Option.elim] at h
  obtain ⟨m,hm,f,hf,sel⟩ := h d b l
  refine ⟨f,?_,?_⟩
  · rintro i p x y ⟨z,k,e⟩ ⟨z',k',e'⟩
    have eq := (pairWeak H i p).unique k k'
    subst z'
    exact (hf.1.2 z ((hf.1.1 z).mpr ⟨x,e⟩)).unique e e'
  rintro i hi p hp ⟨q,hq,st,e⟩
  obtain ⟨z,k,_⟩ := pairWeak H i p
  have hz := (hd z).mpr ⟨i,hi,p,hp,k⟩
  obtain ⟨x,hx,g,lx⟩ := sel z ((hm z).mpr ⟨hz,q,hq,(hl z hz q hq).mpr ⟨i,p,k,st,e⟩⟩)
  obtain ⟨i',p',k',px,rx⟩ := (hl z hz x hx).mp lx
  obtain ⟨rfl,rfl⟩ := pairCoords k k'
  exact ⟨x,hx,px,rx,z,k,g⟩

theorem followsChild (H : Weak E) (hw : Omega E w) (ht : Tree E w a b)
    (hp : E p b) (hq : E q b) (st : Step E p q)
    (h : Follows E w b f i p) (k : First E w p → Pick E f i p q) : Follows E w b f i q := by
  intro x hx fx y hy xy yq
  obtain ⟨_,_,fq,_⟩ := ht q hq
  rcases linearBelow H hw ht hy hp fq yq st.1 with e|e
  · exact h x hx fx y hy xy e
  rcases betweenStep H hw ht hp hy hq st e yq with j|j
  · subst y; exact h x hx fx p hp xy (incSelf E _)
  · subst y
    have eq := parentEq H hw ht hx hp hq xy st
    subst x; exact k fx

theorem selectedWin (H : Weak E) (hw : Omega E w) (hb : Tree E w a b)
    (ht : Tree E w a t) (tb : t ⊑ b) (hc : Table E w b c) (enum : Enumeration E w d g)
    (win : Win E w a t c u)
    (single : ∀ p x y, Pick E f i p x → Pick E f i p y → x = y)
    (pick : ∀ p, E p t → Live E w a t c d g p →
      ∃ q, E q t ∧ Step E p q ∧ Live E w a t c d g q ∧ Pick E f i p q)
    (hs : ∀ q, E q s ↔ Live E w a t c d g q ∧ Follows E w b f i q) : Win E w a t c s := by
  have sub : s ⊑ t := by
    intro q hq
    obtain ⟨⟨_,_,k⟩,_⟩ := (hs q).mp hq
    exact k.1.1.1.1.1.2 q k.1.2.1
  have ts := subTree ht sub (by
    intro p hp q hq pq
    obtain ⟨⟨l,m,k⟩,h⟩ := (hs q).mp hq
    exact (hs p).mpr ⟨⟨l,m,keptDown H hw ht hp pq k⟩,
      fun x hx fx y hy xy yp => h x hx fx y hy xy (incTrans yp pq)⟩)
  obtain ⟨z,ez,l,k⟩ := keptRoot H hw hb hc win d g
  have zs : E z s := by
    refine (hs z).mpr ⟨⟨u,l,k⟩,?_⟩
    intro x _ _ y _ e yz
    have ex : WeakRanks.Empty E x := fun t ht => ez t (yz _ (e.1 _ ht))
    have ey : WeakRanks.Empty E y := fun t ht => ez t (yz _ ht)
    exact (stepNe H e (zeroEq H ex ey)).elim
  refine ⟨⟨⟨⟨⟨⟨ts,z,zs,ez⟩,?_⟩,sub⟩,?_⟩,?_⟩,?_⟩
  · intro p hp
    obtain ⟨v,h⟩ := (hs p).mp hp
    obtain ⟨q,hq,st,lq,e⟩ := pick p (sub _ hp) v
    exact ⟨q,(hs q).mpr ⟨lq,followsChild H hw hb (tb _ (sub _ hp)) (tb _ hq) st h (fun _ => e)⟩,st⟩
  · intro p hp nf q hq st
    obtain ⟨v,h⟩ := (hs p).mp hp
    exact (hs q).mpr ⟨(liveStep H hw ht v).2 nf q hq st,
      followsChild H hw hb (tb _ (sub _ hp)) (tb _ hq) st h (fun e => (nf e).elim)⟩
  · intro p hp first q hq r hr st
    have ch {x : M} (hx : E x s) (e : Step E p x) :=
      ((hs x).mp hx).2 p (tb _ (sub _ hp)) first x (tb _ (sub _ hx)) e (incSelf E _)
    exact single p q r (ch hq st.1) (ch hr st.2)
  · intro x hx
    have play : Play E w a t x := ⟨hx.1,fun j hj => by
      obtain ⟨p,hp,r⟩ := hx.2 j hj
      exact ⟨p,sub _ hp,r⟩⟩
    apply livePay H hw ht hc enum play
    intro p hp px
    obtain ⟨j,hj,fp,_⟩ := ht p hp
    obtain ⟨q,hq,r⟩ := hx.2 j hj
    have e := extWeak H fun z => (r z).trans (restrictInc H fp hx.1 px z).symm
    subst q; exact ((hs p).mp hq).1

def Describes {n : ℕ} (E : M → M → Prop) (φ : BinaryForm (Fin n)) (v : Fin n → M)
    (i x : M) := Sat E φ (fun j => j.elim x (fun k => k.elim i v))

def UniqueCase {n : ℕ} (E : M → M → Prop) (φ : BinaryForm (Fin n)) (v : Fin n → M)
    (i x : M) := Describes E φ v i x ∧ ∀ y, Describes E φ v i y → y = x

theorem satSpecifies {n : ℕ} (φ : BinaryForm (Fin n)) (u : Fin n → α) (i x : α) (v : α → M) :
    Sat E (specifies φ u i x) v ↔ UniqueCase E φ (v ∘ u) (v i) (v x) := by
  simp only [specifies,satAnd,satApply,satAll,satImp,satEq,Option.elim,Function.comp_def,
    UniqueCase,Describes]

theorem satCone (t p q : α) (v : α → M) :
    Sat E (cone t p q) v ↔ Cone E (v t) (v p) (v q) := by
  simp only [cone,satExact,satAnd,satMem,satOr,satIncl,Option.elim,Cone]

theorem simultaneous : Expected.simultaneous := by
  intro n trees codes starts
  apply (SetProof.consequence.{0} _ _).mpr
  intro M ne E H
  apply (closeInputSemantics E _).mpr
  intro u v
  simp only [satAll,satImp,satAnd,satOmega,satPruned,satEx,satBall,satSpecifies,satIncl,satTable,
    satMem,selected,satCan,satAt,satExact,satEval,Function.comp_def,Option.elim]
  intro w a b hw'
  obtain ⟨hw,hb⟩ := hw'
  obtain ⟨d,hd⟩ := stringsWeak H hw w
  obtain ⟨g,hg⟩ := countStrings H hw hd
  let R := fun i q => ∃ t c p k, Describes E trees v i t ∧ Describes E codes v i c ∧
    Describes E starts v i p ∧ Cone E t p k ∧ Live E w a k c d g q
  let params : Option (Option (Option (Option (Fin n)))) → M :=
    fun e => e.elim w (fun j => j.elim a (fun l => l.elim d (fun m => m.elim g v)))
  let form : BinaryForm (Option (Option (Option (Option (Fin n))))) :=
    Core.exist (Core.exist (Core.exist (Core.exist (
      let par := fun j : Fin n => u6 (u4 j)
      Core.applyReplacement trees v5 v3 par ⊓
      (Core.applyReplacement codes v5 v2 par ⊓
      (Core.applyReplacement starts v5 v1 par ⊓ (cone v3 v1 v0 ⊓
        liveForm (u6 v0) (u6 v1) v0 v2 (u6 v2) (u6 v3) v4)))))))
  obtain ⟨r,hr⟩ := separateRows H form params u b R (by
    intro i q
    simp only [form,params,satEx,satAnd,satApply,satCone,satLive H,Function.comp_def,Option.elim,
      R,Describes])
  obtain ⟨f,single,pick⟩ := pickReplies H u b r
  obtain ⟨result,hresult⟩ := separateRows H
    (Core.eval (u2 (0 : Fin 4)) v1 v0 ⊓ followsForm (u2 1) (u2 2) (u2 3) v1 v0)
    ![r,w,b,f] u b (fun i q => graphValue E r i q ∧ Follows E w b f i q)
    (by intro i q; simp only [satAnd,satEval,satFollows,Option.elim]; rfl)
  refine ⟨result,?_⟩
  rintro i hi t c p ⟨⟨⟨⟨⟨⟨st,sc⟩,sp⟩,ht⟩,tb⟩,hc⟩,hp⟩ ⟨s,k,hk,win⟩
  have tk := coneTree H hw ht.1.1 hp hk
  have kb : setIncl E k b := fun q h => tb _ ((hk q).mp h).1
  have liveSub {q : M} (h : Live E w a k c d g q) : E q k := by
    obtain ⟨_,_,l⟩ := h
    exact l.1.1.1.1.1.2 _ l.1.2.1
  have row (q : M) : graphValue E r i q ↔ Live E w a k c d g q := by
    rw [hr]
    constructor
    · rintro ⟨_,_,t',c',p',k',h1,h2,h3,h4,l⟩
      have e1 := st.2 t' h1
      have e2 := sc.2 c' h2
      have e3 := sp.2 p' h3
      subst t' c' p'
      have eq := extWeak H fun x => (h4 x).trans (hk x).symm
      subst k'; exact l
    · exact fun h => ⟨hi,kb _ (liveSub h),t,c,p,k,st.1,sc.1,sp.1,hk,h⟩
  obtain ⟨l,hl⟩ := subsetWeak H (Core.eval (u1 (0 : Fin 2)) (u1 1) v0)
    ![result,i] b (graphValue E result i) (fun _ => satEval ..)
  have out (q : M) : E q l ↔ graphValue E result i q := (hl q).trans
    ⟨And.right,fun e => ⟨((hresult i q).mp e).2.1,e⟩⟩
  refine ⟨l,⟨k,hk,?_⟩,out⟩
  apply selectedWin H hw hb.1.1 tk kb hc ⟨hd,hg⟩ win (single i)
  · intro x hx lx
    obtain ⟨q,hq,st',lq⟩ := (liveStep H hw tk lx).1
    obtain ⟨y,_,e,ry,sel⟩ := pick i hi x (kb _ hx) ⟨q,kb _ hq,st',(row q).mpr lq⟩
    exact ⟨y,liveSub ((row y).mp ry),e,(row y).mp ry,sel⟩
  · intro q
    rw [out,hresult,row]
    exact ⟨fun h => h.2.2,fun h => ⟨hi,kb _ (liveSub h.1),h⟩⟩

theorem pasting : Expected.pasting := pastingOfSimultaneous simultaneous
theorem nonlosing : Expected.nonlosing := nonlosingOfSimultaneous simultaneous

end PC2D1.FND06.WeakWins
