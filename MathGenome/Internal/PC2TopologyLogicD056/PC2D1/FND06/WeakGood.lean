import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.WeakGood
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.WeakWins
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND06.WeakGood
open JointFoundations.FND02 FirstOrder.Language WeakRanks WeakWins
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
open JointFoundations.FND02.Core (isOrdSet)
local infix:50 " ⊑ " => setIncl E
variable {l m n f g h u v : M}

def Hit (E : M → M → Prop) (r i x : M) :=
  ∃ U, graphValue E r i U ∧ ∃ y, E y U ∧ setIncl E y x

def Avoid (E : M → M → Prop) (w a r s : M) :=
  ∀ x, Play E w a s x → ¬∀ i, E i w → Hit E r i x

def Pending (E : M → M → Prop) (r x i : M) :=
  ¬Hit E r i x ∧ ∀ j, E j i → Hit E r j x

/- A strict extension advances if it hits the least outstanding test.
If every test has already been hit, every strict extension advances. -/
def Jump (E : M → M → Prop) (w r x y : M) :=
  (setIncl E x y ∧ x ≠ y) ∧ ∀ i, E i w → Pending E r x i → Hit E r i y

def pending (r x i : α) : Form α :=
  (entered r i x).not ⊓ Core.ball i (entered (u1 r) v0 (u1 x))

def jump (w r x y : α) : Form α :=
  Core.subset x y ⊓ (Core.eq x y).not ⊓
    Core.ball w ((pending (u1 r) (u1 x) v0).imp (entered (u1 r) v0 (u1 y)))

theorem satHit (r i x : α) (v : α → M) :
    Sat E (entered r i x) v ↔ Hit E (v r) (v i) (v x) := by
  simp only [entered,WeakTheory.hit,satEx,satAnd,satEval,satBex,satIncl,Option.elim,Hit]

theorem satAvoid (w a r s : α) (v : α → M) :
    Sat E (avoids w a r s) v ↔ Avoid E (v w) (v a) (v r) (v s) := by
  simp only [avoids,satAll,satImp,satPlay,satNeg,satBall,satHit,Option.elim,Avoid]

theorem satJump (w r x y : α) (v : α → M) :
    Sat E (jump w r x y) v ↔ Jump E (v w) (v r) (v x) (v y) := by
  simp only [jump,pending,satAnd,satIncl,satNeg,satEq,satBall,satImp,satHit,Option.elim,Jump,Pending]

omit [Nonempty M] in
theorem hitUp (hx : Hit E r i x) (xy : x ⊑ y) : Hit E r i y := by
  obtain ⟨u,e,z,hz,zx⟩ := hx
  exact ⟨u,e,z,hz,incTrans zx xy⟩

theorem childBelow (H : Weak E) (hw : Omega E w) (ht : Tree E w a t)
    (hp : E p t) (hq : E q t) (pq : p ⊑ q) (ne : p ≠ q) :
    ∃ y, E y t ∧ Step E p y ∧ y ⊑ q := by
  obtain ⟨d,hd⟩ := makeCone H t q
  have td := coneTree H hw ht hq hd
  have pd := (hd p).mpr ⟨hp,.inl pq⟩
  by_contra bad
  apply ne
  apply leafMax H hw td pd ((hd q).mpr ⟨hq,.inl (incSelf E _)⟩) _ pq
  rintro ⟨y,hy,st⟩
  exact bad ⟨y,((hd y).mp hy).1,st,prefixOnly H hw ht hq hd pd pq ne hy st⟩

theorem jumpMinimal (H : Weak E) (hw : Omega E w) (ht : Tree E w a t)
    (avoid : Avoid E w a r t)
    (edges : ∀ x, E x t → ∀ y, E y t → (graphValue E f x y ↔ Jump E w r x y)) :
    MinimalOn E t f := by
  rintro d dt ⟨p,hp⟩
  by_contra bad
  obtain ⟨g,hg,pick⟩ := chooseRel H d d f (by
    intro x hx
    by_contra k
    exact bad ⟨x,hx,fun y hy e => k ⟨y,hy,e⟩⟩)
  have grow (x : M) (hx : E x d) (y : M) (e : graphValue E g x y) :
      E y d ∧ Jump E w r x y :=
    ⟨(pick x hx y e).1,(edges x (dt _ hx) y (dt _ (pick x hx y e).1)).mp (pick x hx y e).2⟩
  obtain ⟨u,ne,ud,cl,lin⟩ := chainWeak H hp hg fun x hx y e =>
    ⟨(grow x hx y e).1,(grow x hx y e).2.1.1⟩
  have ut : u ⊑ t := fun _ hx => dt _ (ud _ hx)
  have more (x : M) (hx : E x u) : ∃ y, E y u ∧ Jump E w r x y := by
    obtain ⟨y,e⟩ := (hg.1.1 x).mp (ud x hx)
    exact ⟨y,cl x (ud x hx) hx y e,(grow x (ud x hx) y e).2⟩
  obtain ⟨l,hl⟩ := subsetWeak H (Core.bex (u1 (0 : Fin 1)) (Core.subset v1 v0))
    (fun _ => u) t (fun x => ∃ y, E y u ∧ x ⊑ y)
    (by intro x; simp only [satBex,satIncl,Option.elim])
  have ul : u ⊑ l := fun x h => (hl x).mpr ⟨ut _ h,x,h,incSelf E _⟩
  have lt : l ⊑ t := fun _ h => ((hl _).mp h).1
  have tl := subTree ht lt (by
    intro x hx y hy xy
    obtain ⟨_,m,hm,e⟩ := (hl y).mp hy
    exact (hl x).mpr ⟨hx,m,hm,incTrans xy e⟩)
  have line (x : M) (hx : E x l) (y : M) (hy : E y l) : x ⊑ y ∨ y ⊑ x := by
    obtain ⟨xt,i,hi,xi⟩ := (hl x).mp hx
    obtain ⟨yt,j,hj,yj⟩ := (hl y).mp hy
    rcases lin i hi j hj with ij|ji
    · obtain ⟨_,_,sq,_⟩ := ht j (ut _ hj)
      exact linearBelow H hw ht xt yt sq (incTrans xi ij) yj
    · obtain ⟨_,_,sq,_⟩ := ht i (ut _ hi)
      exact linearBelow H hw ht xt yt sq xi (incTrans yj ji)
  have next (x : M) (hx : E x l) : ∃ y, E y l ∧ Step E x y := by
    obtain ⟨_,i,hi,xi⟩ := (hl x).mp hx
    obtain ⟨j,hj,⟨ij,ne'⟩,_⟩ := more i hi
    obtain ⟨y,hy,st,_⟩ := childBelow H hw tl hx (ul _ hj) (incTrans xi ij)
      (fun e => ne' (incEq H ij (e ▸ xi)))
    exact ⟨y,hy,st⟩
  obtain ⟨z,hz⟩ := ne
  obtain ⟨x,play⟩ := chainPlay H hw tl ⟨z,ul _ hz⟩ (incSelf E _) next line
  have ux (q : M) (hq : E q u) : q ⊑ x := by
    obtain ⟨i,hi,sq,_⟩ := ht q (ut _ hq)
    obtain ⟨y,hy,sy,yx⟩ := playPrefix H hw play hi
    rcases line q (ul _ hq) y hy with e|e
    · exact incTrans e yx
    · exact incTrans (seqInc H sq sy sq (incSelf E _) e (incSelf E _)) yx
  apply avoid x ⟨play.1,fun i hi => by
    obtain ⟨q,hq,e⟩ := play.2 i hi
    exact ⟨q,lt _ hq,e⟩⟩
  intro i hi
  suffices ∃ q, E q u ∧ Hit E r i q by
    obtain ⟨q,hq,h⟩ := this
    exact hitUp h (ux _ hq)
  have all := inductionWeak H hw (Core.bex (u1 (0 : Fin 2))
    (Core.ball v1 (entered (u3 1) v0 v1))) ![u,r]
    (fun n => ∃ q, E q u ∧ ∀ j, E j n → Hit E r j q)
    (by intro n; simp only [satBex,satBall,satHit,Option.elim]; rfl)
    (fun e he => ⟨z,hz,fun j hj => (he j hj).elim⟩) (by
      rintro n k hn sk ⟨q,hq,prev⟩
      obtain ⟨y,hy,⟨qy,_⟩,adv⟩ := more q hq
      refine ⟨y,hy,fun j hj => ?_⟩
      rcases (sk j).mp hj with jn|rfl
      · exact hitUp (prev j jn) qy
      · by_cases h : Hit E r j q
        · exact hitUp h qy
        · exact adv j hn ⟨h,prev⟩)
  obtain ⟨j,hj,sj⟩ := hw.1.2 i hi
  obtain ⟨q,hq,k⟩ := all j hj
  exact ⟨q,hq,k i ((sj i).mpr (.inr rfl))⟩

/-- Keep the original tree as a certificate at its descendants. Only the
moves above the current node are required to be unrestricted for I. -/
def Adm (E : M → M → Prop) (w a t c r p s f : M) :=
  (((((Pruned E w a s ∧ setIncl E s t) ∧ E p s) ∧ Avoid E w a r s) ∧
    ∀ x, E x s → ¬Can E w a s c x) ∧
    ∀ x, E x s → setIncl E p x → First E w x → ∀ y, E y t → Step E x y → E y s) ∧
    ∀ x, E x s → ∀ y, E y s → (graphValue E f x y ↔ Jump E w r x y)

def adm (w a t c r p s f : α) : Form α :=
  WeakTheory.pruned w a s ⊓ Core.subset s t ⊓ Core.mem p s ⊓ avoids w a r s ⊓
  Core.ball s (canWin (u1 w) (u1 a) (u1 s) (u1 c) v0).not ⊓
  Core.ball s ((Core.subset (u1 p) v0).imp ((WeakTheory.turn .I (u1 w) v0).imp
    (Core.ball (u1 t) ((WeakTheory.step v1 v0).imp (Core.mem v0 (u2 s)))))) ⊓
  Core.ball s (Core.ball (u1 s) ((Core.eval (u2 f) v1 v0).iff (jump (u2 w) (u2 r) v1 v0)))

theorem satAdm (w a t c r p s f : α) (v : α → M) :
    Sat E (adm w a t c r p s f) v ↔ Adm E (v w) (v a) (v t) (v c) (v r) (v p) (v s) (v f) := by
  simp only [adm,satAnd,satPruned,satIncl,satMem,satAvoid,satBall,satNeg,satCan,satImp,
    satFirst,satStep,satIff,satEval,satJump,Option.elim,Adm]

def Possible (E : M → M → Prop) (w a t c r p h : M) :=
  ∃ s f, Adm E w a t c r p s f ∧ HasRank E s f p h

def possible (w a t c r p h : α) : Form α :=
  Core.exist (Core.exist (adm (u2 w) (u2 a) (u2 t) (u2 c) (u2 r) (u2 p) v1 v0 ⊓
    hasCheck v1 v0 (u2 p) (u2 h)))

def Low (E : M → M → Prop) (w a t c r p h : M) :=
  Possible E w a t c r p h ∧ ∀ i, E i h → ¬Possible E w a t c r p i

def low (w a t c r p h : α) : Form α :=
  possible w a t c r p h ⊓ Core.ball h
    (possible (u1 w) (u1 a) (u1 t) (u1 c) (u1 r) (u1 p) v0).not

theorem satPossible (H : Weak E) (w a t c r p h : α) (v : α → M) :
    Sat E (possible w a t c r p h) v ↔ Possible E (v w) (v a) (v t) (v c) (v r) (v p) (v h) := by
  simp only [possible,satEx,satAnd,satAdm,satHas H,Option.elim,Possible]

theorem satLow (H : Weak E) (w a t c r p h : α) (v : α → M) :
    Sat E (low w a t c r p h) v ↔ Low E (v w) (v a) (v t) (v c) (v r) (v p) (v h) := by
  simp only [low,satAnd,satPossible H,satBall,satNeg,Option.elim,Low]

theorem ordPossible (h : Possible E w a t c r p i) : isOrdSet E i := by
  obtain ⟨s,f,ad,rk⟩ := h
  exact (rankLower ad.1.1.1.1.2 rk).1

theorem lowExists (H : Weak E) (h : Possible E w a t c r p i) :
    ∃ j, Low E w a t c r p j :=
  leastBelow H (possible (u1 (0 : Fin 6)) (u1 1) (u1 2) (u1 3) (u1 4) (u1 5) v0)
    ![w,a,t,c,r,p] (Possible E w a t c r p) (fun _ => satPossible H ..) (ordPossible h) h

theorem lowEq (H : Weak E) (hi : Low E w a t c r p i) (hj : Low E w a t c r p j) : i = j := by
  rcases ordCompare H (ordPossible hi.1) (ordPossible hj.1) with e|e|e
  · exact e
  · exact (hj.2 _ e hi.1).elim
  · exact (hi.2 _ e hj.1).elim

theorem jumpBack (H : Weak E) (px : p ⊑ x) (j : Jump E w r x y) : Jump E w r p y := by
  refine ⟨⟨incTrans px j.1.1,fun e => j.1.2 (incEq H j.1.1 (e ▸ px))⟩,?_⟩
  intro i hi k
  by_cases h : Hit E r i x
  · exact hitUp h j.1.1
  exact j.2 i hi ⟨h,fun m hm => hitUp (k.2 m hm) px⟩

def OrderOK (E : M → M → Prop) (w r p q i j : M) :=
  E j i ∨ (i = j ∧ ¬Jump E w r p q)

theorem descend (H : Weak E) (hw : Omega E w) (ad : Adm E w a t c r p s f)
    (rk : HasRank E s f p i) (hq : E q s) (pq : p ⊑ q) :
    ∃ j, Low E w a t c r q j ∧ OrderOK E w r p q i j := by
  have hp := ad.1.1.1.1.2
  have wf := jumpMinimal H hw ad.1.1.1.1.1.1.1.1 ad.1.1.1.2 ad.2
  obtain ⟨m,hm⟩ := rankTotal H wf q hq
  have aq : Adm E w a t c r q s f :=
    ⟨⟨⟨⟨⟨ad.1.1.1.1.1,hq⟩,ad.1.1.1.2⟩,ad.1.1.2⟩,
      fun x hx qx => ad.1.2 x hx (incTrans pq qx)⟩,ad.2⟩
  have pm : Possible E w a t c r q m := ⟨s,f,aq,hm⟩
  obtain ⟨j,hj⟩ := lowExists H pm
  have ri := rankLower hp rk
  have rm := rankLower hq hm
  have mi : m ⊑ i := by
    intro z hz
    obtain ⟨x,hx,e,b,hb,k⟩ := rm.2.2 z hz
    obtain ⟨l,hl,li⟩ := ri.2.1 x hx ((ad.2 p hp x hx).mpr
      (jumpBack H pq ((ad.2 q hq x hx).mp e)))
    have eq := rankUnique H wf x hx b l hb hl
    subst l
    exact k.elim (fun h => h.symm ▸ li) (ri.1.1 b li z)
  have jm : j ⊑ m := by
    rcases ordCompare H (ordPossible hj.1) rm.1 with e|e|e
    · subst j; exact incSelf E _
    · exact rm.1.1 _ e
    · exact (hj.2 _ e pm).elim
  refine ⟨j,hj,?_⟩
  rcases ordCompare H ri.1 (ordPossible hj.1) with e|e|e
  · right
    refine ⟨e,fun jump' => ?_⟩
    obtain ⟨l,hl,li⟩ := ri.2.1 q hq ((ad.2 p hp q hq).mpr jump')
    have eq := rankUnique H wf q hq l m hl hm
    subst l
    exact hj.2 m (e ▸ li) pm
  · have ii := mi _ (jm _ e)
    exact (noCycle H _ _ ii ii).elim
  · exact .inl e

theorem orderTrans (H : Weak E) (hw : Omega E w) (oi : isOrdSet E i)
    (px : p ⊑ x) (xy : x ⊑ y) (a1 : OrderOK E w r p x i j)
    (a2 : OrderOK E w r x y j k) : OrderOK E w r p y i k := by
  rcases a1 with e|⟨rfl,na⟩
  · rcases a2 with f|⟨rfl,_⟩
    · exact .inl (oi.1 j e k f)
    · exact .inl e
  rcases a2 with f|⟨rfl,nb⟩
  · exact .inl f
  refine .inr ⟨rfl,fun h => ?_⟩
  by_cases eq : p = x
  · subst x; exact nb h
  by_cases eq' : x = y
  · subst y; exact na h
  apply na
  refine ⟨⟨px,eq⟩,?_⟩
  intro l hl pl
  by_contra miss
  apply nb
  refine ⟨⟨xy,eq'⟩,?_⟩
  intro m hm pm
  rcases ordCompare H (natFacts H hw l hl).1 (natFacts H hw m hm).1 with e|e|e
  · subst m; exact h.2 l hl pl
  · exact (miss (pm.2 _ e)).elim
  · exact hitUp (pl.2 _ e) h.1.1

def Link (E : M → M → Prop) (w a t c r x y : M) :=
  ∃ i j, (Low E w a t c r x i ∧ Low E w a t c r y j) ∧ OrderOK E w r x y i j

def link (w a t c r x y : α) : Form α :=
  Core.exist (Core.exist (
    low (u2 w) (u2 a) (u2 t) (u2 c) (u2 r) (u2 x) v1 ⊓
    low (u2 w) (u2 a) (u2 t) (u2 c) (u2 r) (u2 y) v0 ⊓
    (Core.mem v0 v1 ⊔ (Core.eq v1 v0 ⊓ (jump (u2 w) (u2 r) (u2 x) (u2 y)).not))))

theorem satLink (H : Weak E) (w a t c r x y : α) (v : α → M) :
    Sat E (link w a t c r x y) v ↔ Link E (v w) (v a) (v t) (v c) (v r) (v x) (v y) := by
  simp only [link,satEx,satAnd,satLow H,satOr,satMem,satEq,satNeg,satJump,Option.elim,Link,OrderOK]

/- Compare every pair of prefixes after p. This allows switching witnesses
without recording a sequence of trees. Equal height forbids an advance. -/
def Route (E : M → M → Prop) (w a t c r p q : M) :=
  ∀ x, E x t → ∀ y, E y t → ((setIncl E p x ∧ setIncl E x y) ∧ setIncl E y q) →
    Link E w a t c r x y

def route (w a t c r p q : α) : Form α :=
  Core.ball t (Core.ball (u1 t) ((Core.subset (u2 p) v1 ⊓ Core.subset v1 v0 ⊓
    Core.subset v0 (u2 q)).imp (link (u2 w) (u2 a) (u2 t) (u2 c) (u2 r) v1 v0)))

theorem satRoute (H : Weak E) (w a t c r p q : α) (v : α → M) :
    Sat E (route w a t c r p q) v ↔ Route E (v w) (v a) (v t) (v c) (v r) (v p) (v q) := by
  simp only [route,satBall,satImp,satAnd,satIncl,satLink H,Option.elim,Route]

theorem reflLink (h : Low E w a t c r x i) : Link E w a t c r x x :=
  ⟨i,i,⟨h,h⟩,.inr ⟨rfl,fun e => e.1.2 rfl⟩⟩

theorem extendRoute (H : Weak E) (hw : Omega E w) (ht : Tree E w a t)
    (hq : E q t) (hl : E l t) (st : Step E q l)
    (rt : Route E w a t c r p q) (lk : Link E w a t c r q l) :
    Route E w a t c r p l := by
  rintro x hx y hy ⟨⟨px,xy⟩,yl⟩
  obtain ⟨_,_,sq,_⟩ := ht l hl
  rcases linearBelow H hw ht hy hq sq yl st.1 with yq|qy
  · exact rt x hx y hy ⟨⟨px,xy⟩,yq⟩
  rcases betweenStep H hw ht hq hy hl st qy yl with e|e
  · subst y; exact rt x hx q hq ⟨⟨px,xy⟩,incSelf E _⟩
  subst y
  obtain ⟨i,j,⟨hi,hj⟩,ij⟩ := lk
  have xq : x ⊑ q ∨ x = l := by
    rcases linearBelow H hw ht hx hq sq xy st.1 with e|e
    · exact .inl e
    rcases betweenStep H hw ht hq hx hl st e xy with h|h
    · subst x; exact .inl (incSelf E _)
    · exact .inr h
  rcases xq with xq|e
  · obtain ⟨m,n,⟨hm,hn⟩,mn⟩ := rt x hx q hq ⟨⟨px,xq⟩,incSelf E _⟩
    have eq := lowEq H hn hi
    subst n
    exact ⟨m,j,⟨hm,hj⟩,orderTrans H hw (ordPossible hm.1) xq st.1 mn ij⟩
  · subst x; exact reflLink hj

def Built (E : M → M → Prop) (w a t c r p d k : M) :=
  ∀ q, E q k ↔ E q d ∧ Route E w a t c r p q

def Quasi (E : M → M → Prop) (w a d k : M) :=
  (Pruned E w a k ∧ setIncl E k d) ∧
  ∀ x, E x k → ¬¬First E w x → ∀ y, E y d → Step E x y → E y k

theorem through (H : Weak E) (hw : Omega E w) (ht : Tree E w a t) (hp : E p t)
    (hd : Cone E t p d) (hs : Pruned E w a s) (sd : s ⊑ d) : E p s := by
  obtain ⟨i,hi,f,_⟩ := ht p hp
  obtain ⟨z,hz,_⟩ := hs.1.2
  obtain ⟨q,hq,j,dj,ij⟩ := cofinal H hw hs.1.1 ⟨z,hz⟩ (incSelf E _) hs.2 i hi
  rcases ((hd q).mp (sd _ hq)).2 with h|h
  · have e := domInc dj (seqDom f) h _ ij
    exact (noCycle H i i e e).elim
  exact down H hw ht hs.1.1 hp hq h

theorem startLow (H : Weak E) (hw : Omega E w) (hb : Pruned E w a b)
    (hc : Table E w b c) (ht : Tree E w a t) (tb : t ⊑ b) (hp : E p t)
    (hd : Cone E t p d) (qs : Quasi E w a d s) (av : Avoid E w a r s)
    (no : ¬∃ y, Win E w a s c y) : ∃ i, Low E w a t c r p i := by
  have st : s ⊑ t := fun x hx => ((hd x).mp (qs.1.2 _ hx)).1
  obtain ⟨u,hu⟩ := fullExists H w a s c
  obtain ⟨⟨⟨pr,us⟩,keep⟩,lose⟩ := fullResult H hw qs.1.1
    (fun v hv vs => pasteRule simultaneous H hw hb hc hv (incTrans vs (incTrans st tb))) no hu
  have pu := through H hw ht hp hd pr (incTrans us qs.1.2)
  have avoid : Avoid E w a r u := by
    intro x hx
    exact av x ⟨hx.1,fun i hi => by
      obtain ⟨q,hq,e⟩ := hx.2 i hi
      exact ⟨q,us _ hq,e⟩⟩
  obtain ⟨f,hf⟩ := separateRows H (jump (u2 (0 : Fin 2)) (u2 1) v1 v0)
    ![w,r] u u (Jump E w r) (fun _ _ => satJump ..)
  have edges (x : M) (hx : E x u) (y : M) (hy : E y u) :
      graphValue E f x y ↔ Jump E w r x y :=
    (hf x y).trans ⟨fun h => h.2.2,fun h => ⟨hx,hy,h⟩⟩
  obtain ⟨i,hi⟩ := rankTotal H (jumpMinimal H hw pr.1.1 avoid edges) p pu
  apply lowExists H (i := i)
  refine ⟨u,f,⟨⟨⟨⟨⟨⟨pr,incTrans us st⟩,pu⟩,avoid⟩,lose⟩,?_⟩,edges⟩,hi⟩
  intro x hx px first y hy step
  have nn := not_not.mpr first
  exact keep x hx nn y (qs.2 x (us _ hx) nn y
    ((hd y).mpr ⟨hy,.inr (incTrans px step.1)⟩) step) step

theorem builtQuasi (H : Weak E) (hw : Omega E w) (ht : Tree E w a t)
    (hp : E p t) (hd : Cone E t p d) (start : Low E w a t c r p i)
    (hk : Built E w a t c r p d k) (root : ∃ z, E z t ∧ WeakRanks.Empty E z) :
    Quasi E w a d k := by
  have kd : k ⊑ d := fun _ h => ((hk _).mp h).1
  have kt : k ⊑ t := fun _ h => ((hd _).mp (kd _ h)).1
  have pk : E p k := by
    refine (hk p).mpr ⟨(hd p).mpr ⟨hp,.inl (incSelf E _)⟩,?_⟩
    rintro x hx y hy ⟨⟨px,xy⟩,yp⟩
    have e := incEq H px (incTrans xy yp)
    have e' := incEq H (incTrans px xy) yp
    subst x; subst y; exact reflLink start
  have td := coneTree H hw ht hp hd
  have tk := subTree td kd (by
    intro x hx y hy xy
    exact (hk x).mpr ⟨hx,fun m hm n hn e =>
      ((hk y).mp hy).2 m hm n hn ⟨e.1,incTrans e.2 xy⟩⟩)
  obtain ⟨z,hz,ez⟩ := root
  have zk := down H hw ht tk hz pk (fun y hy => (ez y hy).elim)
  have children (x : M) (hx : E x k) :
      (∃ y, E y k ∧ Step E x y) ∧ (¬¬First E w x → ∀ y, E y d → Step E x y → E y k) := by
    obtain ⟨xd,rt⟩ := (hk x).mp hx
    obtain ⟨xt,e⟩ := (hd x).mp xd
    by_cases px : p ⊑ x
    · obtain ⟨m,_,⟨hm,_⟩,_⟩ := rt x xt x xt ⟨⟨px,incSelf E _⟩,incSelf E _⟩
      obtain ⟨s,f,ad,rk⟩ := hm.1
      have add (y : M) (hy : E y s) (st : Step E x y) : E y k := by
        have yt := ad.1.1.1.1.1.2 y hy
        obtain ⟨j,hj,cmp⟩ := descend H hw ad rk hy st.1
        exact (hk y).mpr ⟨(hd y).mpr ⟨yt,.inr (incTrans px st.1)⟩,
          extendRoute H hw ht xt yt st rt ⟨m,j,⟨hm,hj⟩,cmp⟩⟩
      obtain ⟨y,hy,st⟩ := ad.1.1.1.1.1.1.2 x ad.1.1.1.1.2
      exact ⟨⟨y,add y hy st,st⟩,fun nn l hl sl => add l
        (ad.1.2 x ad.1.1.1.1.2 (incSelf E _) (not_not.mp nn) l ((hd l).mp hl).1 sl) sl⟩
    · have xp := e.resolve_right px
      have ne : x ≠ p := fun e => px (e ▸ incSelf E x)
      obtain ⟨y,hy,st,_⟩ := childBelow H hw tk hx pk xp ne
      exact ⟨⟨y,hy,st⟩,fun _ l hl sl => down H hw td tk hl pk
        (prefixOnly H hw ht hp hd xd xp ne hl sl)⟩
  exact ⟨⟨⟨⟨tk,z,zk,ez⟩,fun x hx => (children x hx).1⟩,kd⟩,fun x hx => (children x hx).2⟩

/- Separation below the initial height suffices even when the ranks
across all good positions have no given bound. -/
theorem minimumOn (H : Weak E) (hd : Cone E t p d)
    (hk : Built E w a t c r p d k) (sk : s ⊑ k) (ps : E p s) :
    ∃ q i, E q s ∧ p ⊑ q ∧ Low E w a t c r q i ∧
      ∀ x, E x s → q ⊑ x → Low E w a t c r x i ∧ ¬Jump E w r q x := by
  have st : s ⊑ t := fun _ h => ((hd _).mp ((hk _).mp (sk _ h)).1).1
  let P := fun i => ∃ q, E q s ∧ p ⊑ q ∧ Low E w a t c r q i
  obtain ⟨m,_,⟨hm,_⟩,_⟩ := ((hk p).mp (sk _ ps)).2 p (st _ ps) p (st _ ps)
    ⟨⟨incSelf E _,incSelf E _⟩,incSelf E _⟩
  obtain ⟨i,⟨q,hq,pq,hi⟩,mn⟩ := leastBelow H (Core.bex (u1 (0 : Fin 7))
    (Core.subset (u2 1) v0 ⊓ low (u2 2) (u2 3) (u2 4) (u2 5) (u2 6) v0 v1))
    ![s,p,w,a,t,c,r] P (by intro j; simp only [satBex,satAnd,satIncl,satLow H,Option.elim,P]; rfl)
    (ordPossible hm.1) ⟨p,ps,incSelf E _,hm⟩
  refine ⟨q,i,hq,pq,hi,?_⟩
  intro x hx qx
  obtain ⟨l,j,⟨hl,hj⟩,cmp⟩ := ((hk x).mp (sk _ hx)).2 q (st _ hq) x (st _ hx)
    ⟨⟨pq,qx⟩,incSelf E _⟩
  have eq := lowEq H hi hl
  subst l
  rcases cmp with e|⟨e,h⟩
  · exact (mn j e ⟨x,hx,incTrans pq qx,hj⟩).elim
  · subst j; exact ⟨hj,h⟩

theorem builtAvoid (H : Weak E) (hw : Omega E w) (hb : Tree E w a b)
    (row : Core.graphOn E r w ∧ ∀ i, E i w → ∃ u, graphValue E r i u ∧ u ⊑ b)
    (ht : Tree E w a t) (hp : E p t) (hd : Cone E t p d)
    (hk : Built E w a t c r p d k) (qs : Quasi E w a d k) :
    Avoid E w a r k := by
  intro x play hits
  obtain ⟨s,hs⟩ := subsetWeak H (Core.subset v0 (u1 (0 : Fin 1))) (fun _ => x) k
    (fun q => q ⊑ x) (fun _ => satIncl ..)
  have sk : s ⊑ k := fun _ h => ((hs _).mp h).1
  have ps : Play E w a s x := by
    refine ⟨play.1,fun i hi => ?_⟩
    obtain ⟨q,hq,e⟩ := play.2 i hi
    exact ⟨q,(hs q).mpr ⟨hq,fun z hz => ((e z).mp hz).1⟩,e⟩
  have sp : E p s := by
    by_contra bad
    apply noBoundedPlay H hw ht hp _ ps
    intro q hq
    obtain ⟨qk,qx⟩ := (hs q).mp hq
    exact ((hd q).mp (qs.1.2 _ qk)).2.resolve_right (fun pq =>
      bad ((hs p).mpr ⟨down H hw ht qs.1.1.1.1 hp qk pq,incTrans pq qx⟩))
  obtain ⟨q,i,hq,_,_,mn⟩ := minimumOn H hd hk sk sp
  have tk := qs.1.1.1.1
  obtain ⟨qk,qx⟩ := (hs q).mp hq
  apply noBoundedPlay H hw tk qk _ ps
  intro y hy
  obtain ⟨yk,yx⟩ := (hs y).mp hy
  by_contra ny
  have qy := (linearBelow H hw tk yk qk play.1 yx qx).resolve_left ny
  have miss : ∃ j, E j w ∧ Pending E r q j := by
    by_contra none'
    exact (mn y hy qy).2 ⟨⟨qy,fun e => ny (e ▸ incSelf E q)⟩,
      fun j hj pend => (none' ⟨j,hj,pend⟩).elim⟩
  obtain ⟨j,hj,pend⟩ := miss
  obtain ⟨u,gu,z,hz,zx⟩ := hits j hj
  obtain ⟨v,gv,vb⟩ := row.2 j hj
  have eq := (row.1.1.2 j hj).unique gu gv
  subst v
  obtain ⟨l,hl,sz,_⟩ := hb z (vb _ hz)
  obtain ⟨m,hm,rm⟩ := ps.2 l hl
  have eq := extWeak H fun n => (rm n).trans (restrictInc H sz play.1 zx n).symm
  subst m
  have nz : ¬z ⊑ q := fun zq => pend.1 ⟨u,gu,z,hz,zq⟩
  have qz := (linearBelow H hw tk (sk _ hm) qk play.1 zx qx).resolve_left nz
  apply (mn z hm qz).2
  refine ⟨⟨qz,fun e => nz (e ▸ incSelf E q)⟩,fun n hn pn => ?_⟩
  rcases ordCompare H (natFacts H hw n hn).1 (natFacts H hw j hj).1 with e|e|e
  · subst n; exact ⟨u,gu,z,hz,incSelf E _⟩
  · exact (pn.1 (pend.2 _ e)).elim
  · exact (pend.1 (pn.2 _ e)).elim

/-- Intersect a proposed win with a minimizing tree at a least height
reached by the strategy. Every II reply there is still available. -/
theorem builtNoWin (H : Weak E) (hw : Omega E w) (ht : Tree E w a t)
    (hp : E p t) (hd : Cone E t p d) (hk : Built E w a t c r p d k)
    (qs : Quasi E w a d k) : ¬∃ v, Win E w a k c v := by
  rintro ⟨v,win⟩
  obtain ⟨pv,vk⟩ := win.1.1.1
  have vt : v ⊑ t := fun _ h => ((hd _).mp (qs.1.2 _ (vk _ h))).1
  have pp := through H hw ht hp hd pv (incTrans vk qs.1.2)
  obtain ⟨q,i,qv,pq,hi,mn⟩ := minimumOn H hd hk vk pp
  obtain ⟨s,f,ad,rk⟩ := hi.1
  have ps := ad.1.1.1.1.1.1
  have st := ad.1.1.1.1.1.2
  have qS := ad.1.1.1.1.2
  obtain ⟨u,hu⟩ := makeCone H s q
  have tu := coneTree H hw ps.1.1 qS hu
  have qu := (hu q).mpr ⟨qS,.inl (incSelf E _)⟩
  obtain ⟨l,hl⟩ := subsetWeak H (Core.mem v0 (u1 (0 : Fin 1))) (fun _ => u) v
    (fun x => E x u) (fun _ => Iff.rfl)
  have lv : l ⊑ v := fun _ h => ((hl _).mp h).1
  have lu : l ⊑ u := fun _ h => ((hl _).mp h).2
  have ql := (hl q).mpr ⟨qv,qu⟩
  have tl := subTree pv.1.1 lv (fun x hx y hy xy =>
    (hl x).mpr ⟨hx,down H hw pv.1.1 tu hx (lu _ hy) xy⟩)
  have reply (x : M) (hx : E x l) (second : ¬First E w x)
      (y : M) (hy : E y u) (step : Step E x y) : E y l := by
    have xv := lv _ hx
    have ys := ((hu y).mp hy).1
    by_cases qx : q ⊑ x
    · obtain ⟨j,hj,cmp⟩ := descend H hw ad rk ys (incTrans qx step.1)
      have lk : Link E w a t c r x y := by
        refine ⟨i,j,⟨(mn x xv qx).1,hj⟩,?_⟩
        rcases cmp with e|⟨e,nj⟩
        · exact .inl e
        · exact .inr ⟨e,fun jp => nj (jumpBack H qx jp)⟩
      have px := incTrans pq qx
      have yk := (hk y).mpr ⟨(hd y).mpr ⟨st _ ys,.inr (incTrans px step.1)⟩,
        extendRoute H hw ht (vt _ xv) (st _ ys) step ((hk x).mp (vk _ xv)).2 lk⟩
      exact (hl y).mpr ⟨win.1.1.2 x xv second y yk step,hy⟩
    · have xu := lu _ hx
      have xq := ((hu x).mp xu).2.resolve_right qx
      have yq := prefixOnly H hw ps.1.1 qS hu xu xq (fun e => qx (e ▸ incSelf E x)) hy step
      exact down H hw tu tl hy ql yq
  have grow (x : M) (hx : E x l) : ∃ y, E y l ∧ Step E x y := by
    have xu := lu _ hx
    by_cases qx : q ⊑ x
    · by_cases first : First E w x
      · obtain ⟨y,hy,step⟩ := pv.2 x (lv _ hx)
        have ys := ad.1.2 x ((hu x).mp xu).1 qx first y (vt _ hy) step
        exact ⟨y,(hl y).mpr ⟨hy,(hu y).mpr ⟨ys,.inr (incTrans qx step.1)⟩⟩,step⟩
      · obtain ⟨y,hy,step⟩ := (conePruned H hw ps qS hu).2 x xu
        exact ⟨y,reply x hx first y hy step,step⟩
    · obtain ⟨y,hy,step,_⟩ := childBelow H hw tl hx ql (((hu x).mp xu).2.resolve_right qx)
        (fun e => qx (e ▸ incSelf E x))
      exact ⟨y,hy,step⟩
  obtain ⟨z,hz,ez⟩ := pv.1.2
  have zl := down H hw pv.1.1 tl hz ql (fun y hy => (ez y hy).elim)
  apply ad.1.1.2 q qS
  refine ⟨l,u,hu,⟨⟨⟨⟨⟨⟨tl,z,zl,ez⟩,grow⟩,lu⟩,reply⟩,?_⟩,?_⟩⟩
  · exact fun x hx first y hy z hz => win.1.2 x (lv _ hx) first y (lv _ hy) z (lv _ hz)
  · intro x hx
    exact win.2 x ⟨hx.1,fun i hi => by
      obtain ⟨m,hm,e⟩ := hx.2 i hi
      exact ⟨m,lv _ hm,e⟩⟩

def selector : Form (Fin 7) :=
  Core.mem 6 2 ⊓ (Core.subset 6 5 ⊔ Core.subset 5 6) ⊓ route 0 1 2 3 4 5 6

theorem satSelector (H : Weak E) (w a t c r p q : α) (v : α → M) :
    Sat E (Formula.relabel ![w,a,t,c,r,p,q] selector) v ↔
      (E (v q) (v t) ∧ ((v q) ⊑ (v p) ∨ (v p) ⊑ (v q))) ∧
      Route E (v w) (v a) (v t) (v c) (v r) (v p) (v q) := by
  let _ := Core.interpret E
  rw [Core.satisfies,Formula.realize_relabel]
  change Sat E selector (v ∘ ![w,a,t,c,r,p,q]) ↔ _
  simp only [selector,satAnd,satMem,satOr,satIncl,satRoute H]
  rfl

theorem satQuasi (w a d k : α) (v : α → M) :
    Sat E (WeakTheory.quasi .II w a d k) v ↔ Quasi E (v w) (v a) (v d) (v k) := by
  simp only [WeakTheory.quasi,satAnd,satPruned,satIncl,satBall,satImp,satNeg,satSecond,
    satStep,satMem,Option.elim,Quasi]

theorem uniform : Expected.uniform := by
  refine ⟨selector,(SetProof.consequence.{0} _ _).mpr ?_⟩
  intro M ne E H
  simp only [uniformSentence,WeakTheory.game,WeakTheory.row,selection,good,witness,
    satAll,satImp,satAnd,satOmega,satPruned,satTable,satIncl,satGraph,satBall,satEx,satEval,
    satCone,satQuasi,satAvoid,satNeg,satHasWin,satExact,satSelector H,Option.elim]
  rintro w a b c t r ⟨⟨⟨⟨⟨hw,hb⟩,hc⟩,ht⟩,tb⟩,hr⟩ p hp ⟨s,⟨⟨d,hd,qs⟩,av⟩,no⟩
  obtain ⟨i,hi⟩ := startLow H hw hb hc ht.1.1 tb hp hd qs av no
  obtain ⟨k,hk⟩ := subsetWeak H
    (route (u1 (0 : Fin 6)) (u1 1) (u1 2) (u1 3) (u1 4) (u1 5) v0)
    ![w,a,t,c,r,p] d (Route E w a t c r p) (fun _ => satRoute H ..)
  have qk := builtQuasi H hw ht.1.1 hp hd hi hk ht.1.2
  refine ⟨k,⟨⟨⟨d,hd,qk⟩,builtAvoid H hw hb.1.1 hr ht.1.1 hp hd hk qk⟩,
    builtNoWin H hw ht.1.1 hp hd hk qk⟩,?_⟩
  intro q
  rw [hk q,hd q]

end PC2D1.FND06.WeakGood
