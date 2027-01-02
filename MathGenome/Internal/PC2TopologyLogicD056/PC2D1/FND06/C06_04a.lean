import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C06_04a
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.WeakGood
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND06.C06_04a
open WeakGood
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

local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "u4" x:max => some (some (some (some x)))
local notation "u5" x:max => some (some (some (some (some x))))
local notation "u6" x:max => some (some (some (some (some (some x)))))
open private satK from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.WeakRanks

theorem pay_iff : Pay E w c x ↔ ∃ i, E i w ∧ ∃ r, graphValue E c i r ∧
    ∀ j, E j w → Hit E r j x := by
  simp only [Pay,WeakTheory.payoff,WeakTheory.hit,satBex,satEx,satAnd,satEval,satBall,
    satIncl,Option.elim,Hit]

omit [Nonempty M] in
theorem playMono (sub : s ⊑ t) (hx : Play E w a s x) : Play E w a t x := by
  refine ⟨hx.1,fun i hi => ?_⟩
  obtain ⟨p,hp,e⟩ := hx.2 i hi
  exact ⟨p,sub _ hp,e⟩

theorem onPlay (H : Weak E) (ht : Tree E w a t) (hp : E p t)
    (hx : Play E w a s x) (px : p ⊑ x) : E p s := by
  obtain ⟨i,hi,sp,_⟩ := ht p hp
  obtain ⟨q,hq,rq⟩ := hx.2 i hi
  exact (extWeak H fun z => (rq z).trans (restrictInc H sp hx.1 px z).symm) ▸ hq

theorem minNode (H : Weak E) (hw : Omega E w) (ht : Tree E w a t)
    [Fintype α] (φ : Form (Option α)) (env : α → M) (P : M → Prop)
    (sat : ∀ x, Sat E φ (fun i => i.elim x env) ↔ P x)
    (hp : E p t) (h : P p) :
    ∃ q, E q t ∧ P q ∧ ∀ y, E y t → y ⊑ q → P y → y = q := by
  obtain ⟨u,hu⟩ := subsetWeak H φ env t P sat
  obtain ⟨i,hi,f,_⟩ := ht p hp
  obtain ⟨j,⟨q,hq,dq⟩,mn⟩ := leastBelow H
    (Core.bex (u1 (0 : Fin 1)) (Core.domain v0 v1)) (fun _ => u)
    (fun n => ∃ q, E q u ∧ Dom E q n)
    (by intro n; simp only [satBex,satDom,Option.elim])
    (natFacts H hw i hi).1 ⟨p,(hu p).mpr ⟨hp,h⟩,seqDom f⟩
  obtain ⟨qt,k⟩ := (hu q).mp hq
  refine ⟨q,qt,k,?_⟩
  intro y hy yq py
  obtain ⟨l,hl,sy,_⟩ := ht y hy
  obtain ⟨m,hm,sq,_⟩ := ht q qt
  have e : j = m := extWeak H fun z => (dq z).trans (seqDom sq z).symm
  subst j
  apply incEq H yq
  apply seqInc H sq sy sq (incSelf E _) yq
  rcases ordCompare H (natFacts H hw l hl).1 (natFacts H hw m hm).1 with e|e|e
  · subst m; exact incSelf E _
  · exact (mn l e ⟨y,(hu y).mpr ⟨hy,py⟩,seqDom sy⟩).elim
  · exact (natFacts H hw l hl).1.1 _ e

def Safe (E : M → M → Prop) (w a s c : M) :=
  Pruned E w a s ∧ ∀ x, E x s → ¬Can E w a s c x

def safe (w a s c : α) : Form α :=
  WeakTheory.pruned w a s ⊓ Core.ball s (canWin (u1 w) (u1 a) (u1 s) (u1 c) v0).not

theorem satSafe (w a s c : α) (v : α → M) :
    Sat E (safe w a s c) v ↔ Safe E (v w) (v a) (v s) (v c) := by
  simp only [safe,satAnd,satPruned,satBall,satNeg,satCan,Option.elim,Safe]

def Good (E : M → M → Prop) (w a t c r p : M) :=
  ∃ s, ((∃ d, Cone E t p d ∧ Quasi E w a d s) ∧ Avoid E w a r s) ∧ ¬∃ y, Win E w a s c y

theorem satGood (w a t c r p : α) (v : α → M) :
    Sat E (good w a t c r p) v ↔ Good E (v w) (v a) (v t) (v c) (v r) (v p) := by
  simp only [good,witness,satEx,satAnd,satCone,satQuasi,satAvoid,satNeg,satHasWin,Option.elim,Good]

def RowsGood (E : M → M → Prop) (w a b c : M) :=
  ∀ t, Safe E w a t c → setIncl E t b → ∀ p, E p t → ∀ i, E i w →
    ∀ r, graphValue E c i r → Good E w a t c r p

/-- At a history of length i take the canonical witness excluding row i,
then the full nonlosing subtree of that witness. All tests still use c. -/
def Cut (E : M → M → Prop) (w a t c p s : M) :=
  ∃ i r k, ((Dom E p i ∧ graphValue E c i r) ∧
    (∀ x, E x k ↔ (E x t ∧ (setIncl E x p ∨ setIncl E p x)) ∧ Route E w a t c r p x)) ∧
    Full E w a k c s

def cut (w a t c p s : α) : Form α :=
  Core.exist (Core.exist (Core.exist (Core.domain (u3 p) v2 ⊓ Core.eval (u3 c) v2 v1 ⊓
    Core.exactSet (Core.mem v0 (u4 t) ⊓ (Core.subset v0 (u4 p) ⊔ Core.subset (u4 p) v0) ⊓
      route (u4 w) (u4 a) (u4 t) (u4 c) v2 (u4 p) v0) v0 ⊓
    full (u3 w) (u3 a) v0 (u3 c) (u3 s))))

theorem satCut (H : Weak E) (w a t c p s : α) (v : α → M) :
    Sat E (cut w a t c p s) v ↔ Cut E (v w) (v a) (v t) (v c) (v p) (v s) := by
  simp only [cut,full,satEx,satAnd,satDom,satEval,satExact,satMem,satOr,satIncl,satRoute H,
    satBall,satImp,satNeg,satCan,Option.elim,Cut,Full]


theorem cutUnique (H : Weak E) (ht : Tree E w a t) (hp : E p t) (hc : Table E w b c)
    (hs : Cut E w a t c p s) (hu : Cut E w a t c p u) : s = u := by
  obtain ⟨i,hi,sp,_⟩ := ht p hp
  obtain ⟨j,r,k,⟨⟨dj,er⟩,hk⟩,fs⟩ := hs
  obtain ⟨l,m,n,⟨⟨dl,em⟩,hn⟩,fu⟩ := hu
  have ej : j = i := extWeak H fun z => (dj z).trans (seqDom sp z).symm
  have el : l = i := extWeak H fun z => (dl z).trans (seqDom sp z).symm
  subst j l
  have e := (hc.1.1.2 i hi).unique er em
  subst m
  have e := extWeak H fun z => (hk z).trans (hn z).symm
  subst n
  exact extWeak H fun z => (fs z).trans (fu z).symm

theorem cutExists (H : Weak E) (hw : Omega E w) (hb : Pruned E w a b)
    (hc : Table E w b c) (rows : RowsGood E w a b c) (ht : Safe E w a t c)
    (tb : t ⊑ b) (hp : E p t) :
    ∃ s, Cut E w a t c p s ∧ Safe E w a s c ∧ s ⊑ t ∧ E p s ∧
      (∀ x, E x s → p ⊑ x → First E w x → ∀ q, E q t → Step E x q → E q s) ∧
      ∀ i, Dom E p i → ∀ r, graphValue E c i r → Avoid E w a r s := by
  obtain ⟨i,hi,sp,_⟩ := ht.1.1.1 p hp
  obtain ⟨r,er,hr⟩ := hc.2 i hi
  obtain ⟨v,⟨⟨d,hd,qs⟩,av⟩,no⟩ := rows t ht tb p hp i hi r er
  obtain ⟨j,hj⟩ := startLow H hw hb hc ht.1.1.1 tb hp hd qs av no
  obtain ⟨k,hk⟩ := subsetWeak H
    (route (u1 (0 : Fin 6)) (u1 1) (u1 2) (u1 3) (u1 4) (u1 5) v0)
    ![w,a,t,c,r,p] d (Route E w a t c r p) (fun _ => satRoute H ..)
  have qk := builtQuasi H hw ht.1.1.1 hp hd hj hk ht.1.1.2
  have kt : k ⊑ t := fun _ h => ((hd _).mp (qk.1.2 _ h)).1
  obtain ⟨s,fs⟩ := fullExists H w a k c
  obtain ⟨⟨⟨pr,sk⟩,keep⟩,lose⟩ := fullResult H hw qk.1.1
    (fun u hu uk => pasteRule simultaneous H hw hb hc hu (incTrans uk (incTrans kt tb)))
    (builtNoWin H hw ht.1.1.1 hp hd hk qk) fs
  have ps := through H hw ht.1.1.1 hp hd pr (incTrans sk qk.1.2)
  refine ⟨s,⟨i,r,k,⟨⟨seqDom sp,er⟩,?_⟩,fs⟩,⟨pr,lose⟩,incTrans sk kt,ps,?_,?_⟩
  · intro x; rw [hk x,hd x]
  · intro x hx px first q hq st
    have nn := not_not.mpr first
    exact keep x hx nn q (qk.2 x (sk _ hx) nn q ((hd q).mpr ⟨hq,.inr (incTrans px st.1)⟩) st) st
  · intro l dl m em
    have e : l = i := extWeak H fun z => (dl z).trans (seqDom sp z).symm
    subst l
    have e := (hc.1.1.2 i hi).unique er em
    subst m
    exact fun x hx => builtAvoid H hw hb.1.1 hr ht.1.1.1 hp hd hk qk x (playMono sk hx)

-- Each entry is the tree available immediately before processing that node.
def Entry (E : M → M → Prop) (w a t c f p s : M) :=
  ((Safe E w a s c ∧ setIncl E s t) ∧ E p s) ∧
  ((WeakRanks.Empty E p ∧ s = t) ∨
    ∃ y, E y t ∧ ∃ u, (Step E y p ∧ graphValue E f y u) ∧ Cut E w a u c y s)

def entry (w a t c f p s : α) : Form α :=
  safe w a s c ⊓ Core.subset s t ⊓ Core.mem p s ⊓
  ((Core.empty p ⊓ Core.eq s t) ⊔ Core.bex t (Core.exist
    (WeakTheory.step v1 (u2 p) ⊓ Core.eval (u2 f) v1 v0 ⊓
      cut (u2 w) (u2 a) v0 (u2 c) v1 (u2 s))))

theorem satEntry (H : Weak E) (w a t c f p s : α) (v : α → M) :
    Sat E (entry w a t c f p s) v ↔
    Entry E (v w) (v a) (v t) (v c) (v f) (v p) (v s) := by
  simp only [entry,satAnd,satSafe,satIncl,satMem,satOr,satEmpty,satEq,satBex,satEx,
    satStep,satEval,satCut H,Option.elim,Entry]

/-- A log can contain several histories. Each entry must be justified
by a predecessor entry or the initial tree. A least disagreement argument
gives uniqueness even between different logs in nonstandard models. -/
def Log (E : M → M → Prop) (w a t c f : M) :=
  ∀ p s, graphValue E f p s → Entry E w a t c f p s

def logForm (w a t c f : α) : Form α :=
  Core.univ (Core.univ ((Core.eval (u2 f) v1 v0).imp
    (entry (u2 w) (u2 a) (u2 t) (u2 c) (u2 f) v1 v0)))

theorem satLog (H : Weak E) (w a t c f : α) (v : α → M) :
    Sat E (logForm w a t c f) v ↔ Log E (v w) (v a) (v t) (v c) (v f) := by
  simp only [logForm,satAll,satImp,satEval,satEntry H,Option.elim,Log]

def State (E : M → M → Prop) (w a t c p s : M) :=
  ∃ f, Log E w a t c f ∧ graphValue E f p s

def stateForm (w a t c p s : α) : Form α :=
  Core.exist (logForm (u1 w) (u1 a) (u1 t) (u1 c) v0 ⊓ Core.eval v0 (u1 p) (u1 s))

theorem satState (H : Weak E) (w a t c p s : α) (v : α → M) :
    Sat E (stateForm w a t c p s) v ↔ State E (v w) (v a) (v t) (v c) (v p) (v s) := by
  simp only [stateForm,satEx,satAnd,satLog H,satEval,Option.elim,State]

theorem stateInfo (h : State E w a t c p s) :
    ((Safe E w a s c ∧ s ⊑ t) ∧ E p s) ∧
    ((WeakRanks.Empty E p ∧ s = t) ∨
      ∃ y, E y t ∧ ∃ u, (Step E y p ∧ State E w a t c y u) ∧ Cut E w a u c y s) := by
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨i,k⟩ := hf p s e
  refine ⟨i,k.imp_right ?_⟩
  rintro ⟨y,hy,u,⟨st,g⟩,cut'⟩
  exact ⟨y,hy,u,⟨st,f,hf,g⟩,cut'⟩

theorem extendLog (H : Weak E) (hf : Log E w a t c f) (en : Entry E w a t c f p s) :
    State E w a t c p s := by
  obtain ⟨g,hg,_⟩ := addWeak H f p s
  obtain ⟨z,hz,_⟩ := pairWeak H p s
  refine ⟨g,?_,z,(hg z).mpr (.inr hz),hz⟩
  rintro x y ⟨l,hl,kl⟩
  have e : Entry E w a t c f x y := by
    rcases (hg l).mp hl with h|h
    · exact hf _ _ ⟨l,h,kl⟩
    · obtain ⟨rfl,rfl⟩ := pairCoords kl h
      exact en
  refine ⟨e.1,e.2.imp_right ?_⟩
  rintro ⟨q,hq,u,⟨st,m,hm,km⟩,k⟩
  exact ⟨q,hq,u,⟨st,m,(hg m).mpr (.inl hm),km⟩,k⟩


theorem strictEmpty (H : Weak E) (e : WeakRanks.Empty E y) (xy : x ⊑ y) : x = y :=
  incEq H xy (fun z hz => (e z hz).elim)

theorem stateUnique (H : Weak E) (hw : Omega E w) (ht : Tree E w a t)
    (hc : Table E w b c) (hs : State E w a t c p s) (hu : State E w a t c p u) : s = u := by
  by_contra ne
  have hp := (stateInfo hs).1
  obtain ⟨q,hq,⟨x,y,⟨hx,hy⟩,nxy⟩,mn⟩ := minNode H hw ht
    (Core.exist (Core.exist (
      stateForm (u3 (0 : Fin 4)) (u3 1) (u3 2) (u3 3) v2 v1 ⊓
      stateForm (u3 0) (u3 1) (u3 2) (u3 3) v2 v0 ⊓ (Core.eq v1 v0).not)))
    ![w,a,t,c] (fun q => ∃ x y, (State E w a t c q x ∧ State E w a t c q y) ∧ x ≠ y)
    (by intro q; simp only [satEx,satAnd,satState H,satNeg,satEq,Option.elim]; rfl)
    (hp.1.2 _ hp.2) ⟨s,u,⟨hs,hu⟩,ne⟩
  rcases (stateInfo hx).2 with ⟨e,ex⟩|⟨l,hl,i,⟨st,hi⟩,cx⟩ <;>
    rcases (stateInfo hy).2 with ⟨d,ey⟩|⟨m,hm,j,⟨su,hj⟩,cy⟩
  · exact nxy (ex.trans ey.symm)
  · exact stepNe H su (strictEmpty H e su.1)
  · exact stepNe H st (strictEmpty H d st.1)
  · have e := parentEq H hw ht hl hm hq st su
    subst m
    have e : i = j := by
      by_contra bad
      exact stepNe H st (mn l hl st.1 ⟨i,j,⟨hi,hj⟩,bad⟩)
    subst j
    have h := (stateInfo hi).1
    exact nxy (cutUnique H h.1.1.1.1.1 h.2 hc cx cy)

theorem before (H : Weak E) (hw : Omega E w) (ht : Safe E w a t c)
    (hb : Pruned E w a b) (tb : t ⊑ b) (hc : Table E w b c) (rows : RowsGood E w a b c)
    (hs : State E w a t c q s) (hp : E p t) (pq : p ⊑ q) (ne : p ≠ q) :
    ∃ u v, State E w a t c p u ∧ Cut E w a u c p v ∧ s ⊑ v := by
  have tr := ht.1.1.1
  have h := (stateInfo hs).1
  have hq := h.1.2 _ h.2
  obtain ⟨x,hx,⟨⟨px,npx⟩,v,hv,sv⟩,mn⟩ := minNode H hw tr
    (Core.subset (u1 (4 : Fin 6)) v0 ⊓ (Core.eq (u1 4) v0).not ⊓
      Core.exist (stateForm (u2 0) (u2 1) (u2 2) (u2 3) v1 v0 ⊓ Core.subset (u2 5) v0))
    ![w,a,t,c,p,s] (fun x => (p ⊑ x ∧ p ≠ x) ∧ ∃ v, State E w a t c x v ∧ s ⊑ v)
    (by intro x; simp only [satEx,satAnd,satState H,satNeg,satEq,satIncl,Option.elim]; rfl)
    hq ⟨⟨pq,ne⟩,s,hs,incSelf E _⟩
  rcases (stateInfo hv).2 with ⟨e,_⟩|⟨y,hy,u,⟨st,hu⟩,cv⟩
  · exact (npx (strictEmpty H e px)).elim
  have info := (stateInfo hu).1
  obtain ⟨l,cl,_,lu,_⟩ := cutExists H hw hb hc rows info.1.1 (incTrans info.1.2 tb) info.2
  have e := cutUnique H info.1.1.1.1.1 info.2 hc cl cv
  subst l
  obtain ⟨_,_,sx,_⟩ := tr x hx
  have py : p ⊑ y := by
    rcases linearBelow H hw tr hp hy sx px st.1 with k|k
    · exact k
    have eq := (betweenStep H hw tr hy hp hx st k px).resolve_right npx
    subst y; exact incSelf E _
  by_cases e : p = y
  · subst y; exact ⟨u,v,hu,cv,sv⟩
  exact (stepNe H st (mn y hy st.1 ⟨⟨py,e⟩,u,hu,incTrans sv lu⟩)).elim

/-- Processing a row at every ply lets us use the domain of the current
sequence as the stage number. Separation collects the reachable positions.
The lemma before shows that all subsequent positions respect a given cut. -/
theorem fusion (H : Weak E) (hw : Omega E w) (ht : Safe E w a t c)
    (hb : Pruned E w a b) (tb : t ⊑ b) (hc : Table E w b c) (rows : RowsGood E w a b c) :
    ∃ k, Quasi E w a t k ∧ ∀ x, Play E w a k x → ¬Pay E w c x := by
  obtain ⟨k,hk⟩ := subsetWeak H
    (Core.exist (stateForm (u2 (0 : Fin 4)) (u2 1) (u2 2) (u2 3) v1 v0))
    ![w,a,t,c] t (fun p => ∃ s, State E w a t c p s)
    (by intro p; simp only [satEx,satState H,Option.elim]; rfl)
  have kt : k ⊑ t := fun _ h => ((hk _).mp h).1
  have tr := ht.1.1.1
  have tk := subTree tr kt (by
    intro p hp q hq pq
    by_cases e : p = q
    · exact e.symm ▸ hq
    obtain ⟨s,hs⟩ := ((hk q).mp hq).2
    obtain ⟨u,_,hu,_⟩ := before H hw ht hb tb hc rows hs hp pq e
    exact (hk p).mpr ⟨hp,u,hu⟩)
  obtain ⟨z,hz,ez⟩ := ht.1.1.2
  have lz : Log E w a t c z := by
    rintro _ _ ⟨j,hj,_⟩
    exact (ez j hj).elim
  have zk := (hk z).mpr ⟨hz,t,extendLog H lz
    ⟨⟨⟨ht,incSelf E _⟩,hz⟩,.inl ⟨ez,rfl⟩⟩⟩
  have next (p : M) (hp : E p k) :
      (∃ q, E q k ∧ Step E p q) ∧ (¬¬First E w p → ∀ q, E q t → Step E p q → E q k) := by
    obtain ⟨pt,s,hs⟩ := (hk p).mp hp
    have info := (stateInfo hs).1
    obtain ⟨u,cu,su,us,pu,keep,_⟩ := cutExists H hw hb hc rows info.1.1 (incTrans info.1.2 tb) info.2
    have add (q : M) (hq : E q u) (st : Step E p q) : E q k := by
      obtain ⟨f,hf,e⟩ := hs
      have ut := incTrans us info.1.2
      exact (hk q).mpr ⟨ut _ hq,u,extendLog H hf
        ⟨⟨⟨su,ut⟩,hq⟩,.inr ⟨p,pt,s,⟨st,e⟩,cu⟩⟩⟩
    obtain ⟨q,hq,st⟩ := su.1.2 p pu
    refine ⟨⟨q,add q hq st,st⟩,?_⟩
    intro nn y hy step
    have first := not_not.mp nn
    have ys : E y s := by
      by_contra bad
      obtain ⟨x,hx,⟨v,⟨xp,hv⟩,ny⟩,mn⟩ := minNode H hw tr
        (Core.exist (Core.subset v1 (u2 (4 : Fin 6)) ⊓
          stateForm (u2 0) (u2 1) (u2 2) (u2 3) v1 v0 ⊓ (Core.mem (u2 5) v0).not))
        ![w,a,t,c,p,y] (fun x => ∃ v, (x ⊑ p ∧ State E w a t c x v) ∧ ¬E y v)
        (by intro x; simp only [satEx,satAnd,satState H,satNeg,satMem,satIncl,Option.elim]; rfl)
        pt ⟨s,⟨incSelf E _,hs⟩,bad⟩
      rcases (stateInfo hv).2 with ⟨_,e⟩|⟨l,hl,m,⟨st,hm⟩,cv⟩
      · exact ny (e.symm ▸ hy)
      have im := (stateInfo hm).1
      obtain ⟨d,cd,_,_,_,all,_⟩ := cutExists H hw hb hc rows im.1.1 (incTrans im.1.2 tb) im.2
      have e := cutUnique H im.1.1.1.1.1 im.2 hc cd cv
      subst d
      have pv : E p v := by
        by_cases ep : x = p
        · subst x; exact (stateInfo hv).1.2
        obtain ⟨i,j,hj,cj,sj⟩ := before H hw ht hb tb hc rows hs hx xp ep
        have eq := stateUnique H hw tr hc hv hj
        subst i
        obtain ⟨d,cd,_,dv,_⟩ := cutExists H hw hb hc rows (stateInfo hv).1.1.1
          (incTrans (stateInfo hv).1.1.2 tb) (stateInfo hv).1.2
        have eq := cutUnique H (stateInfo hv).1.1.1.1.1.1 (stateInfo hv).1.2 hc cd cj
        subst d
        exact dv _ (sj _ info.2)
      have lp := incTrans st.1 xp
      exact stepNe H st (mn l hl st.1 ⟨m,⟨lp,hm⟩,fun ym => ny (all p pv lp first y ym step)⟩)
    exact add y (keep p pu (incSelf E _) first y ys step) step
  refine ⟨k,⟨⟨⟨⟨tk,z,zk,ez⟩,fun p hp => (next p hp).1⟩,kt⟩,fun p hp => (next p hp).2⟩,?_⟩
  intro x hx pay
  obtain ⟨i,hi,r,er,hits⟩ := pay_iff.mp pay
  obtain ⟨p,hp,sp,px⟩ := playPrefix H hw hx hi
  obtain ⟨pt,s,hs⟩ := (hk p).mp hp
  have info := (stateInfo hs).1
  obtain ⟨u,cu,su,us,pu,_,av⟩ := cutExists H hw hb hc rows info.1.1 (incTrans info.1.2 tb) info.2
  apply av i (seqDom sp) r er x _ hits
  refine ⟨hx.1,fun j hj => ?_⟩
  obtain ⟨q,hq,rq⟩ := hx.2 j hj
  refine ⟨q,?_,rq⟩
  have qt := kt _ hq
  by_cases qp : q ⊑ p
  · exact down H hw tr su.1.1.1 qt pu qp
  have pq := (linearBelow H hw tr qt pt hx.1 (fun z hz => ((rq z).mp hz).1) px).resolve_left qp
  obtain ⟨v,hv⟩ := ((hk q).mp hq).2
  obtain ⟨l,m,hl,cm,vm⟩ := before H hw ht hb tb hc rows hv pt pq (fun e => qp (e ▸ incSelf E p))
  have e := stateUnique H hw tr hc hs hl
  subst l
  have e := cutUnique H info.1.1.1.1.1 info.2 hc cu cm
  subst m
  exact vm _ (stateInfo hv).1.2


def Thin (E : M → M → Prop) (w t f q : M) :=
  ∀ p, E p t → ¬First E w p → ∀ y, E y t → Step E p y → setIncl E y q → graphValue E f p y

def thin (w t f q : α) : Form α :=
  Core.ball t ((WeakTheory.turn .II (u1 w) v0).imp (Core.ball (u1 t)
    ((WeakTheory.step v1 v0).imp ((Core.subset v0 (u2 q)).imp (Core.eval (u2 f) v1 v0)))))

def WinII (E : M → M → Prop) (w a t c s : M) :=
  (Quasi E w a t s ∧ ∀ p, E p s → ¬First E w p → ∀ x, E x s → ∀ y, E y s →
    Step E p x ∧ Step E p y → x = y) ∧ ∀ x, Play E w a s x → ¬Pay E w c x

theorem thinWin (H : Weak E) (hw : Omega E w)
    (qs : Quasi E w a t k) (avoid : ∀ x, Play E w a k x → ¬Pay E w c x) :
    ∃ s, WinII E w a t c s := by
  obtain ⟨r,hr⟩ := relation H (WeakTheory.step v1 v0 : BinaryForm (Fin 1))
    (fun _ => t) k k (Step E) (fun _ _ => satStep ..)
  have pr := qs.1.1
  obtain ⟨f,hf,sel⟩ := chooseRel H k k r (by
    intro p hp
    obtain ⟨q,hq,st⟩ := pr.2 p hp
    exact ⟨q,hq,(hr p hp q hq).mpr st⟩)
  obtain ⟨s,hs⟩ := subsetWeak H (thin (u1 (0 : Fin 3)) (u1 1) (u1 2) v0)
    ![w,k,f] k (Thin E w k f)
    (by intro q; simp only [thin,satBall,satImp,satSecond,satStep,satIncl,satEval,Option.elim,Thin]; rfl)
  have sk : s ⊑ k := fun _ h => ((hs _).mp h).1
  have tk := pr.1.1
  have ts := subTree tk sk (fun x hx y hy xy =>
    (hs x).mpr ⟨hx,fun p hp n q hq st e => ((hs y).mp hy).2 p hp n q hq st (incTrans e xy)⟩)
  have add (p : M) (hp : E p s) (q : M) (hq : E q k) (st : Step E p q)
      (use : ¬First E w p → graphValue E f p q) : E q s := by
    obtain ⟨pk,l⟩ := (hs p).mp hp
    refine (hs q).mpr ⟨hq,?_⟩
    intro x hx n y hy xy yq
    obtain ⟨_,_,sq,_⟩ := tk _ hq
    rcases linearBelow H hw tk hy pk sq yq st.1 with e|e
    · exact l x hx n y hy xy e
    rcases betweenStep H hw tk pk hy hq st e yq with e|e
    · subst y; exact l x hx n p pk xy (incSelf E _)
    subst y
    have e := parentEq H hw tk hx pk hq xy st
    subst x; exact use n
  obtain ⟨z,hz,ez⟩ := pr.1.2
  have zs : E z s := by
    refine (hs z).mpr ⟨hz,?_⟩
    intro p hp _ y hy st yz
    exact (stepNe H st (incEq H st.1 (fun i hi => (ez i (yz _ hi)).elim))).elim
  refine ⟨s,⟨⟨⟨⟨⟨ts,z,zs,ez⟩,?_⟩,incTrans sk qs.1.2⟩,?_⟩,?_⟩,
    fun x hx => avoid x (playMono sk hx)⟩
  · intro p hp
    obtain ⟨q,g⟩ := (hf.1.1 p).mp (sk _ hp)
    obtain ⟨hq,e⟩ := sel p (sk _ hp) q g
    have st := (hr p (sk _ hp) q hq).mp e
    exact ⟨q,add p hp q hq st (fun _ => g),st⟩
  · intro p hp n q hq st
    exact add p hp q (qs.2 p (sk _ hp) n q hq st) st (fun h => (n h).elim)
  · rintro p hp n x hx y hy ⟨sx,sy⟩
    exact (hf.1.2 p (sk _ hp)).unique
      (((hs x).mp hx).2 p (sk _ hp) n x (sk _ hx) sx (incSelf E _))
      (((hs y).mp hy).2 p (sk _ hp) n y (sk _ hy) sy (incSelf E _))


theorem satWinII (w a t c : α) (v : α → M) :
    Sat E (WeakTheory.hasWin .II w a t (WeakTheory.payoff (u1 w) (u1 c) v0)) v ↔
      ∃ s, WinII E (v w) (v a) (v t) (v c) s := by
  have aux (u : Option (Option α) → M) :
      Sat E (Formula.relabel (Option.map some) (WeakTheory.payoff (u1 w) (u1 c) v0)) u ↔
      Pay E (u (u2 w)) (u (u2 c)) (u v0) := by
    let _ := Core.interpret E
    rw [Core.satisfies,Formula.realize_relabel]
    exact satPay (u1 w) (u1 c) v0 (u ∘ Option.map some)
  simp only [WeakTheory.hasWin,satEx,WeakTheory.winning,WeakTheory.strategy,satQuasi,
    satAnd,satBall,satImp,satSecond,satStep,satEq,satAll,satPlay,satNeg,aux,
    Option.elim,WinII]

theorem ofRows (rows : ∀ {M : Type} [Nonempty M] {E : M → M → Prop}, Weak E →
    ∀ w a b c, Omega E w → Pruned E w a b → Table E w b c → RowsGood E w a b c) :
    Expected.determinacy := by
  apply (SetProof.consequence.{0} _ _).mpr
  intro M ne E H
  simp only [WeakTheory.codedSentence,WeakTheory.game,WeakTheory.codedDetermined,
    WeakTheory.determined,satAll,satImp,satAnd,satOmega,satPruned,satTable,satOr,satHasWin,satWinII,
    Option.elim]
  rintro w a b c ⟨⟨hw,hb⟩,hc⟩
  apply or_iff_not_imp_left.mpr
  intro no
  obtain ⟨t,ft⟩ := fullExists H w a b c
  obtain ⟨⟨⟨pr,tb⟩,keep⟩,lose⟩ := fullResult H hw hb
    (fun u hu ub => pasteRule simultaneous H hw hb hc hu ub) no ft
  obtain ⟨k,qk,av⟩ := fusion H hw ⟨pr,lose⟩ hb tb hc (rows H w a b c hw hb hc)
  exact thinWin H hw
    ⟨⟨qk.1.1,incTrans qk.1.2 tb⟩,fun p hp n q hq st =>
      qk.2 p hp n q (keep p (qk.1.2 _ hp) n q hq st) st⟩ av

-- Turn a pruned tree permitting every second-player move into a strategy.
theorem thinFirst (H : Weak E) (hw : Omega E w)
    (pr : Pruned E w a k) (kt : k ⊑ t)
    (keep : ∀ p, E p k → ¬First E w p → ∀ q, E q t → Step E p q → E q k)
    (pay : ∀ x, Play E w a k x → Pay E w c x) : ∃ s, Win E w a t c s := by
  obtain ⟨z,hz,ez⟩ := pr.1.2
  obtain ⟨r,hr⟩ := separateRows H (Core.eq v0 v0 : BinaryForm (Fin 1)) (fun _ => k)
    k k (fun x y => y = y) (fun _ _ => satEq ..)
  obtain ⟨f,single,pick⟩ := pickReplies H k k r
  obtain ⟨s,hs⟩ := subsetWeak H (followsForm (u1 (0 : Fin 4)) (u1 1) (u1 2) (u1 3) v0)
    ![w,k,f,z] k (Follows E w k f z) (fun _ => satFollows ..)
  have sk : s ⊑ k := fun _ h => ((hs _).mp h).1
  have tk := pr.1.1
  have ts := subTree tk sk (fun x hx y hy xy =>
    (hs x).mpr ⟨hx,fun p hp n q hq st e => ((hs y).mp hy).2 p hp n q hq st (incTrans e xy)⟩)
  have zs : E z s := by
    refine (hs z).mpr ⟨hz,?_⟩
    intro p hp _ y hy st yz
    exact (stepNe H st (incEq H st.1 (fun i hi => (ez i (yz _ hi)).elim))).elim
  refine ⟨s,⟨⟨⟨⟨⟨ts,z,zs,ez⟩,?_⟩,incTrans sk kt⟩,?_⟩,?_⟩,fun x hx => pay x (playMono sk hx)⟩
  · intro p hp
    obtain ⟨pk,g⟩ := (hs p).mp hp
    obtain ⟨q,hq,st⟩ := pr.2 p pk
    obtain ⟨y,hy,e,_,ch⟩ := pick z hz p pk ⟨q,hq,st,(hr z q).mpr ⟨hz,hq,rfl⟩⟩
    exact ⟨y,(hs y).mpr ⟨hy,followsChild H hw tk pk hy e g (fun _ => ch)⟩,e⟩
  · intro p hp n q hq st
    obtain ⟨pk,g⟩ := (hs p).mp hp
    have qk := keep p pk n q hq st
    exact (hs q).mpr ⟨qk,followsChild H hw tk pk qk st g (fun h => (n h).elim)⟩
  · rintro p hp n x hx y hy ⟨sx,sy⟩
    exact single z p x y
      (((hs x).mp hx).2 p (sk _ hp) n x (sk _ hx) sx (incSelf E _))
      (((hs y).mp hy).2 p (sk _ hp) n y (sk _ hy) sy (incSelf E _))

/-- d consists of bad positions. Start a strategy at p when p advances
from every strictly earlier bad prefix. Follow it through the next advance
to a bad position, where the new strategy takes over. -/
def Active (E : M → M → Prop) (w r d p x : M) :=
  (setIncl E p x ∧ ∀ y, E y d → setIncl E y p → y = p ∨ Jump E w r y p) ∧
    ∀ y, E y d → setIncl E y x → ¬Jump E w r p y

def active (w r d p x : α) : Form α :=
  Core.subset p x ⊓ Core.ball d ((Core.subset v0 (u1 p)).imp
    (Core.eq v0 (u1 p) ⊔ jump (u1 w) (u1 r) v0 (u1 p))) ⊓
    Core.ball d ((Core.subset v0 (u1 x)).imp (jump (u1 w) (u1 r) (u1 p) v0).not)

theorem satActive (w r d p x : α) (v : α → M) :
    Sat E (active w r d p x) v ↔ Active E (v w) (v r) (v d) (v p) (v x) := by
  simp only [active,satAnd,satIncl,satBall,satImp,satOr,satEq,satJump,satNeg,Option.elim,Active]

def Comply (E : M → M → Prop) (w r d f t q : M) :=
  ∀ x, E x t → ∀ y, E y t → Step E x y → setIncl E y q →
    ∀ p, E p d → Active E w r d p x → graphValue E f p y

def comply (w r d f t q : α) : Form α :=
  Core.ball t (Core.ball (u1 t) ((WeakTheory.step v1 v0).imp ((Core.subset v0 (u2 q)).imp
    (Core.ball (u2 d) ((active (u3 w) (u3 r) (u3 d) v0 v2).imp (Core.eval (u3 f) v0 v1))))))

theorem satComply (w r d f t q : α) (v : α → M) :
    Sat E (comply w r d f t q) v ↔ Comply E (v w) (v r) (v d) (v f) (v t) (v q) := by
  simp only [comply,satBall,satImp,satStep,satIncl,satActive,satEval,Option.elim,Comply]


theorem predecessor (H : Weak E) (hw : Omega E w) (hi : E i w) :
    WeakRanks.Empty E i ∨ ∃ j, E j w ∧ Succ E j i :=
  inductionWeak H hw (Core.empty v0 ⊔ Core.bex (u1 (0 : Fin 1)) (Core.successor v0 v1))
    (fun _ => w) (fun n => WeakRanks.Empty E n ∨ ∃ j, E j w ∧ Succ E j n)
    (by intro n; simp only [satOr,satEmpty,satBex,satSucc,Option.elim])
    (fun _ e => .inl e) (fun n _ hn sk _ => .inr ⟨n,hn,sk⟩) i hi

theorem parent (H : Weak E) (hw : Omega E w) (ht : Tree E w a t)
    (hp : E p t) (hq : E q t) (pq : p ⊑ q) (ne : p ≠ q) :
    ∃ y, E y t ∧ p ⊑ y ∧ Step E y q := by
  obtain ⟨i,hi,sq,l⟩ := ht q hq
  rcases predecessor H hw hi with e|⟨j,hj,sk⟩
  · exact (ne (strictEmpty H (fun z hz => by
      obtain ⟨u,hu,_⟩ := sq.1 z hz
      exact e _ hu) pq)).elim
  obtain ⟨y,hy,ry⟩ := l j ((sk j).mpr (.inr rfl))
  have yq : y ⊑ q := fun z hz => ((ry z).mp hz).1
  have dy : Dom E y j := by
    intro z
    constructor
    · intro hz
      obtain ⟨v,_,b,hb,h⟩ := (sq.2 z ((sk z).mpr (.inl hz))).exists
      exact ⟨v,b,(ry b).mpr ⟨hb,z,hz,v,h⟩,h⟩
    · rintro ⟨v,b,hb,h⟩
      obtain ⟨_,u,hu,_,k⟩ := (ry b).mp hb
      exact (pairCoords k h).1 ▸ hu
  have st : Step E y q := ⟨yq,j,dy,i,seqDom sq,sk⟩
  refine ⟨y,hy,?_,st⟩
  rcases linearBelow H hw ht hp hy sq pq yq with h|h
  · exact h
  have e := (betweenStep H hw ht hy hp hq st h pq).resolve_right ne
  subst y; exact incSelf E _

theorem activeUnique (H : Weak E) (hw : Omega E w) (ht : Tree E w a t)
    (dt : d ⊑ t) (hx : E x t) (hp : E p d) (hq : E q d)
    (ap : Active E w r d p x) (aq : Active E w r d q x) : p = q := by
  obtain ⟨_,_,sx,_⟩ := ht x hx
  rcases linearBelow H hw ht (dt _ hp) (dt _ hq) sx ap.1.1 aq.1.1 with e|e
  · exact (aq.1.2 p hp e).resolve_right (ap.2 q hq aq.1.1)
  · exact ((ap.1.2 q hq e).resolve_right (aq.2 p hp ap.1.1)).symm

/-- On a play missing the row, the tree of its prefixes avoids that row.
Apply jumpMinimal to its bad prefixes, then minimize length among points
with no further advance. This gives a final active strategy. -/
theorem lastBad (H : Weak E) (hw : Omega E w) (ht : Tree E w a t) (dt : d ⊑ t)
    (hp : E p d) (px : p ⊑ x) (hx : Play E w a t x) (hb : Tree E w a b)
    (row : Core.graphOn E r w ∧ ∀ i, E i w → ∃ u, graphValue E r i u ∧ u ⊑ b)
    (miss : ¬∀ i, E i w → Hit E r i x) :
    ∃ q, E q d ∧ q ⊑ x ∧ Active E w r d q x := by
  obtain ⟨s,hs⟩ := subsetWeak H (Core.subset v0 (u1 (0 : Fin 1))) (fun _ => x) t
    (fun q => q ⊑ x) (fun _ => satIncl ..)
  have st : s ⊑ t := fun _ h => ((hs _).mp h).1
  have ts := subTree ht st (fun u hu v hv uv =>
    (hs u).mpr ⟨hu,incTrans uv ((hs v).mp hv).2⟩)
  have av : Avoid E w a r s := by
    intro y hy hits
    apply miss
    intro i hi
    obtain ⟨u,eu,q,hq,qy⟩ := hits i hi
    obtain ⟨v,ev,vb⟩ := row.2 i hi
    have e := (row.1.1.2 i hi).unique eu ev
    subst v
    exact ⟨u,eu,q,hq,((hs q).mp (onPlay H hb (vb _ hq) hy qy)).2⟩
  obtain ⟨f,hf⟩ := relation H (jump (u2 (0 : Fin 2)) (u2 1) v1 v0)
    ![w,r] s s (Jump E w r) (fun _ _ => satJump ..)
  obtain ⟨u,hu⟩ := subsetWeak H (Core.mem v0 (u1 (0 : Fin 1))) (fun _ => d) s
    (fun q => E q d) (fun _ => Iff.rfl)
  have us : u ⊑ s := fun _ h => ((hu _).mp h).1
  obtain ⟨z,hz,mn⟩ := jumpMinimal H hw ts av hf u us
    ⟨p,(hu p).mpr ⟨(hs p).mpr ⟨dt _ hp,px⟩,hp⟩⟩
  have stop : ∀ y, E y d → y ⊑ x → ¬Jump E w r z y := by
    intro y hy yx j
    have ys := (hs y).mpr ⟨dt _ hy,yx⟩
    exact mn y ((hu y).mpr ⟨ys,hy⟩) ((hf z (us _ hz) y ys).mpr j)
  obtain ⟨q,qt,⟨⟨qd,qx⟩,stopq⟩,least⟩ := minNode H hw ht
    (Core.mem v0 (u1 (0 : Fin 4)) ⊓ Core.subset v0 (u1 1) ⊓
      Core.ball (u1 0) ((Core.subset v0 (u2 1)).imp (jump (u2 2) (u2 3) v1 v0).not))
    ![d,x,w,r] (fun q => (E q d ∧ q ⊑ x) ∧ ∀ y, E y d → y ⊑ x → ¬Jump E w r q y)
    (by intro q; simp only [satAnd,satMem,satIncl,satBall,satImp,satNeg,satJump,Option.elim]; rfl)
    (st _ (us _ hz)) ⟨⟨((hu z).mp hz).2,((hs z).mp (us _ hz)).2⟩,stop⟩
  refine ⟨q,qd,qx,⟨qx,?_⟩,stopq⟩
  intro y hy yq
  apply or_iff_not_imp_right.mpr
  intro nj
  refine least y (dt _ hy) yq ⟨⟨hy,incTrans yq qx⟩,?_⟩
  intro l hl lx jl
  rcases linearBelow H hw ht (dt _ hl) qt hx.1 lx qx with lq|ql
  · apply nj
    exact ⟨⟨yq,fun e => jl.1.2 (incEq H jl.1.1 (e.symm ▸ lq))⟩,
      fun i hi pi => hitUp (jl.2 i hi pi) lq⟩
  · obtain ⟨i,hi,ei⟩ := hw.1.1
    rcases orderTrans H hw (natFacts H hw i hi).1 yq ql
        (.inr ⟨rfl,nj⟩) (.inr ⟨rfl,stopq l hl lx⟩) with e|e
    · exact ei _ e
    · exact e.2 jl

def Enlarged (E : M → M → Prop) (w c r d p l : M) :=
  ∀ x, Pay E w l x ↔ Pay E w c x ∨ ∃ y, E y d ∧ Jump E w r p y ∧ setIncl E y x

def Chosen (E : M → M → Prop) (w a t c r d f : M) :=
  ∀ p, E p d → ∃ l s, Enlarged E w c r d p l ∧ AtWin E w a t l p s ∧ Row E f p s

theorem switch (H : Weak E) (hw : Omega E w) (ht : Pruned E w a t)
    (dt : d ⊑ t) (hp : E p d) (hd : Cone E t p k)
    (minimal : ∀ q, E q d → q ⊑ p → q = p)
    (hb : Tree E w a b)
    (row : Core.graphOn E r w ∧ ∀ i, E i w → ∃ u, graphValue E r i u ∧ u ⊑ b)
    (incl : ∀ x, (∀ i, E i w → Hit E r i x) → Pay E w c x)
    (ch : Chosen E w a t c r d f) : Can E w a t c p := by
  have tr := ht.1.1
  have pk := conePruned H hw ht (dt _ hp) hd
  have kt : k ⊑ t := fun _ h => ((hd _).mp h).1
  obtain ⟨s,hs⟩ := subsetWeak H
    (comply (u1 (0 : Fin 5)) (u1 1) (u1 2) (u1 3) (u1 4) v0)
    ![w,r,d,f,t] k (Comply E w r d f t) (fun _ => satComply ..)
  have sk : s ⊑ k := fun _ h => ((hs _).mp h).1
  have ts := subTree pk.1.1 sk (fun x hx y hy xy =>
    (hs x).mpr ⟨hx,fun l hl m hm st e => ((hs y).mp hy).2 l hl m hm st (incTrans e xy)⟩)
  have member (q : M) (hq : E q d) (x : M) (hx : E x t)
      (ax : Comply E w r d f t x) (ac : Active E w r d q x) : graphValue E f q x := by
    by_cases e : q = x
    · subst x
      obtain ⟨l,v,_,win,rv⟩ := ch q hq
      exact (rv q).mp (reaches H hw tr (dt _ hq) win)
    obtain ⟨y,hy,qy,st⟩ := parent H hw tr (dt _ hq) hx ac.1.1 e
    exact ax y hy x hx st (incSelf E _) q hq
      ⟨⟨qy,ac.1.2⟩,fun l hl ly => ac.2 l hl (incTrans ly st.1)⟩
  have add (x : M) (hx : E x s) (y : M) (hy : E y k) (st : Step E x y)
      (ok : ∀ q, E q d → Active E w r d q x → graphValue E f q y) : E y s := by
    obtain ⟨xk,cx⟩ := (hs x).mp hx
    refine (hs y).mpr ⟨hy,?_⟩
    intro i hi j hj ij jy
    obtain ⟨_,_,sy,_⟩ := tr y (kt _ hy)
    rcases linearBelow H hw tr hj (kt _ xk) sy jy st.1 with e|e
    · exact cx i hi j hj ij e
    rcases betweenStep H hw tr (kt _ xk) hj (kt _ hy) st e jy with e|e
    · subst j; exact cx i hi x (kt _ xk) ij (incSelf E _)
    subst j
    have eq := parentEq H hw tr hi (kt _ xk) (kt _ hy) ij st
    subst i; exact ok

  obtain ⟨z,hz,ez⟩ := pk.1.2
  have zs : E z s := by
    refine (hs z).mpr ⟨hz,?_⟩
    intro i hi j hj st jz
    exact (stepNe H st (incEq H st.1 (fun l h => (ez l (jz _ h)).elim))).elim
  have grow (x : M) (hx : E x s) : ∃ y, E y s ∧ Step E x y := by
    obtain ⟨xk,cx⟩ := (hs x).mp hx
    by_cases act : ∃ q, E q d ∧ Active E w r d q x
    · obtain ⟨q,hq,ac⟩ := act
      obtain ⟨l,v,_,⟨m,hm,win⟩,rv⟩ := ch q hq
      have xv := (rv x).mpr (member q hq x (kt _ xk) cx ac)
      obtain ⟨y,hy,st⟩ := win.1.1.1.1.2 x xv
      have yt := ((hm y).mp (win.1.1.1.2 _ hy)).1
      have px : p ⊑ x := by
        rcases ((hd x).mp xk).2 with xp|px
        · have e := minimal q hq (incTrans ac.1.1 xp)
          exact e ▸ ac.1.1
        · exact px
      refine ⟨y,add x hx y ((hd y).mpr ⟨yt,.inr (incTrans px st.1)⟩) st ?_,st⟩
      intro j hj aj
      have e := activeUnique H hw tr dt (kt _ xk) hq hj ac aj
      subst j; exact (rv y).mp hy
    obtain ⟨y,hy,st⟩ := pk.2 x xk
    exact ⟨y,add x hx y hy st (fun q hq ac => (act ⟨q,hq,ac⟩).elim),st⟩
  have keep (x : M) (hx : E x s) (n : ¬First E w x) (y : M) (hy : E y k)
      (st : Step E x y) : E y s := by
    obtain ⟨xk,cx⟩ := (hs x).mp hx
    apply add x hx y hy st
    intro q hq ac
    obtain ⟨l,v,_,⟨m,hm,win⟩,rv⟩ := ch q hq
    have xv := (rv x).mpr (member q hq x (kt _ xk) cx ac)
    exact (rv y).mp (win.1.1.2 x xv n y
      ((hm y).mpr ⟨kt _ hy,.inr (incTrans ac.1.1 st.1)⟩) st)
  have pr : Pruned E w a s := ⟨⟨ts,z,zs,ez⟩,grow⟩
  suffices ∃ u, Win E w a k c u by
    obtain ⟨u,hu⟩ := this
    exact ⟨u,k,hd,hu⟩
  apply thinFirst H hw pr sk keep
  intro x hx
  by_contra loss
  have tx := playMono (incTrans sk kt) hx
  have px : p ⊑ x := by
    by_contra bad
    obtain ⟨i,hi,sp,_⟩ := tr p (dt _ hp)
    obtain ⟨q,hq,sq,qx⟩ := playPrefix H hw hx hi
    rcases ((hd q).mp (sk _ hq)).2 with e|e
    · exact bad (incTrans (seqInc H sp sq sp (incSelf E _) e (incSelf E _)) qx)
    · exact bad (incTrans e qx)
  obtain ⟨q,hq,qx,ac⟩ := lastBad H hw tr dt hp px tx hb row (fun hits => loss (incl _ hits))
  obtain ⟨l,v,en,⟨m,hm,win⟩,rv⟩ := ch q hq
  have qv := reaches H hw tr (dt _ hq) (show AtWin E w a t l q v from ⟨m,hm,win⟩)
  have vx : Play E w a v x := by
    refine ⟨hx.1,fun i hi => ?_⟩
    obtain ⟨y,hy,ry⟩ := hx.2 i hi
    have yt := kt _ (sk _ hy)
    have yx : y ⊑ x := fun z hz => ((ry z).mp hz).1
    refine ⟨y,?_,ry⟩
    rcases linearBelow H hw tr yt (dt _ hq) hx.1 yx qx with e|e
    · exact down H hw tr win.1.1.1.1.1.1 yt qv e
    · exact (rv y).mpr (member q hq y yt ((hs y).mp hy).2
        ⟨⟨e,ac.1.2⟩,fun j hj jy => ac.2 j hj (incTrans jy yx)⟩)
  obtain ⟨y,hy,j,yx⟩ := ((en x).mp (win.2 x vx)).resolve_left loss
  exact ac.2 y hy yx j

theorem graphEq (H : Weak E) (hf : Core.graphOn E f w) (hg : Core.graphOn E g w)
    (agree : ∀ i, E i w → ∀ x y, graphValue E f i x → graphValue E g i y → x = y) :
    f = g := by
  apply extWeak H
  intro z
  constructor
  · intro hz
    obtain ⟨i,hi,x,k⟩ := hf.2 z hz
    obtain ⟨y,e⟩ := (hg.1.1 i).mp hi
    have eq := agree i hi x y ⟨z,hz,k⟩ e
    subst y
    obtain ⟨m,hm,l⟩ := e
    exact (pairWeak H i x).unique l k ▸ hm
  · intro hz
    obtain ⟨i,hi,y,k⟩ := hg.2 z hz
    obtain ⟨x,e⟩ := (hf.1.1 i).mp hi
    have eq := agree i hi x y e ⟨z,hz,k⟩
    subst x
    obtain ⟨m,hm,l⟩ := e
    exact (pairWeak H i y).unique l k ▸ hm


/-- Insert a constant open-code row at zero. The old rows move to their
successor indices. Their values are bounded by the double union of c. -/
def Shift (E : M → M → Prop) (w c v i y : M) :=
  (WeakRanks.Empty E i ∧ y = v) ∨ ∃ j, E j w ∧ Succ E j i ∧ graphValue E c j y

def shift (w c v i y : α) : Form α :=
  (Core.empty i ⊓ Core.eq y v) ⊔ Core.bex w
    (Core.successor v0 (u1 i) ⊓ Core.eval (u1 c) v0 (u1 y))

theorem satShift (w c v i y : α) (env : α → M) :
    Sat E (shift w c v i y) env ↔ Shift E (env w) (env c) (env v) (env i) (env y) := by
  simp only [shift,satOr,satAnd,satEmpty,satEq,satBex,satSucc,satEval,Option.elim,Shift]

theorem shiftUnique (H : Weak E) (hc : Table E w b c)
    (hx : Shift E w c v i x) (hy : Shift E w c v i y) : x = y := by
  rcases hx with ⟨e,h⟩|⟨j,hj,sj,g⟩ <;> rcases hy with ⟨k,l⟩|⟨m,hm,sm,f⟩
  · exact h.trans l.symm
  · exact (succNotZero e sm).elim
  · exact (succNotZero k sj).elim
  · have e := predEq H sj sm
    subst m
    exact (hc.1.1.2 j hj).unique g f

def Expansion (E : M → M → Prop) (w c r d p l : M) :=
  ∃ u v, ((((∀ y, E y u ↔ E y d ∧ Jump E w r p y) ∧ Core.graphOn E v w) ∧
    ∀ i, E i w → graphValue E v i u) ∧ Core.graphOn E l w) ∧
    ∀ i, E i w → ∀ y, graphValue E l i y → Shift E w c v i y

def expansion (w c r d p l : α) : Form α :=
  Core.exist (Core.exist (
    Core.exactSet (Core.mem v0 (u3 d) ⊓ jump (u3 w) (u3 r) (u3 p) v0) v1 ⊓
    Core.functionGraph v0 (u2 w) ⊓ Core.ball (u2 w) (Core.eval v1 v0 v2) ⊓
    Core.functionGraph (u2 l) (u2 w) ⊓ Core.ball (u2 w) (Core.univ
      ((Core.eval (u4 l) v1 v0).imp (shift (u4 w) (u4 c) v2 v1 v0)))))

theorem satExpansion (w c r d p l : α) (env : α → M) :
    Sat E (expansion w c r d p l) env ↔
      Expansion E (env w) (env c) (env r) (env d) (env p) (env l) := by
  simp only [expansion,satEx,satAnd,satExact,satMem,satJump,satGraph,satBall,satEval,
    satAll,satImp,satShift,Option.elim,Expansion]

theorem expansionUnique (H : Weak E) (hc : Table E w b c)
    (hl : Expansion E w c r d p l) (hm : Expansion E w c r d p m) : l = m := by
  obtain ⟨u,v,⟨⟨⟨hu,hv⟩,ev⟩,gl⟩,el⟩ := hl
  obtain ⟨x,y,⟨⟨⟨hx,hy⟩,ey⟩,gm⟩,em⟩ := hm
  have e := extWeak H fun z => (hu z).trans (hx z).symm
  subst x
  have e := graphEq H hv hy (fun i hi a b ha hb =>
    ((hv.1.2 i hi).unique ha (ev i hi)).trans ((hy.1.2 i hi).unique (ey i hi) hb))
  subst y
  exact graphEq H gl gm (fun i hi a b ha hb =>
    shiftUnique H hc (el i hi a ha) (em i hi b hb))

theorem expansionExists (H : Weak E) (hw : Omega E w) (hc : Table E w b c)
    (r d p : M) : ∃ l, Expansion E w c r d p l := by
  obtain ⟨u,hu⟩ := subsetWeak H (jump (u1 (0 : Fin 3)) (u1 1) (u1 2) v0)
    ![w,r,p] d (Jump E w r p) (fun _ => satJump ..)
  have pair : ∀ x y, ∃ z, Core.twoSet E x y z :=
    (pairingSemantics E).mp (H _ (by simp [WeakTheory.base,SetTheory.weakTheory]))
  have unions : ∀ x, ∃ z, ∀ y, E y z ↔ ∃ i, E i x ∧ E y i :=
    (unionSemantics E).mp (H _ (by simp [WeakTheory.base,SetTheory.weakTheory]))
  obtain ⟨s,hs⟩ := pair u u
  obtain ⟨v,hv,ev⟩ := graphWeak H (Core.eq v0 (u2 (0 : Fin 1))) (fun _ => u)
    w s (fun _ y => y = u) (fun _ _ => satEq ..)
    (fun _ _ => ⟨u,⟨(hs u).mpr (.inl rfl),rfl⟩,fun _ h => h.2⟩)
  obtain ⟨m,hm⟩ := unions c
  obtain ⟨n,hn⟩ := unions m
  obtain ⟨g,hg⟩ := pair v v
  obtain ⟨k,hk⟩ := unionWeak H n g
  have total (i : M) (hi : E i w) : ∃! y, E y k ∧ Shift E w c v i y := by
    have ex : ∃ y, E y k ∧ Shift E w c v i y := by
      rcases predecessor H hw hi with e|⟨j,hj,sj⟩
      · exact ⟨v,(hk v).mpr (.inr ((hg v).mpr (.inl rfl))),.inl ⟨e,rfl⟩⟩
      obtain ⟨y,gy⟩ := (hc.1.1.1 j).mp hj
      refine ⟨y,(hk y).mpr (.inl ?_),.inr ⟨j,hj,sj,gy⟩⟩
      obtain ⟨z,hz,_,_,l,hl,kl⟩ := gy
      exact (hn y).mpr ⟨l,(hm l).mpr ⟨z,hz,(kl l).mpr (.inr rfl)⟩,(hl y).mpr (.inr rfl)⟩
    obtain ⟨y,hy⟩ := ex
    exact ⟨y,hy,fun _ h => shiftUnique H hc h.2 hy.2⟩
  obtain ⟨l,gl,el⟩ := graphWeak H (shift (u2 (0 : Fin 3)) (u2 1) (u2 2) v1 v0)
    ![w,c,v] w k (Shift E w c v) (fun _ _ => satShift ..) total
  refine ⟨l,u,v,⟨⟨⟨hu,hv⟩,?_⟩,gl⟩,?_⟩
  · intro i hi
    obtain ⟨y,_,e,rfl⟩ := ev i hi
    exact e
  · intro i hi y gy
    obtain ⟨x,_,gx,hx⟩ := el i hi
    exact (gl.1.2 i hi).unique gx gy ▸ hx

theorem expansionFacts (H : Weak E) (hw : Omega E w) (hc : Table E w b c)
    (db : d ⊑ b) (hl : Expansion E w c r d p l) :
    Table E w b l ∧ Enlarged E w c r d p l := by
  obtain ⟨u,v,⟨⟨⟨hu,hv⟩,ev⟩,gl⟩,el⟩ := hl
  have lookup (i : M) (hi : E i w) (y : M) (h : Shift E w c v i y) : graphValue E l i y := by
    obtain ⟨z,gz⟩ := (gl.1.1 i).mp hi
    exact shiftUnique H hc (el i hi z gz) h ▸ gz
  refine ⟨⟨gl,?_⟩,?_⟩
  · intro i hi
    obtain ⟨y,gy⟩ := (gl.1.1 i).mp hi
    refine ⟨y,gy,?_⟩
    rcases el i hi y gy with ⟨_,rfl⟩|⟨j,hj,_,g⟩
    · exact ⟨hv,fun m hm => ⟨u,ev m hm,fun z hz => db _ ((hu z).mp hz).1⟩⟩
    obtain ⟨z,gz,k⟩ := hc.2 j hj
    exact (hc.1.1.2 j hj).unique gz g ▸ k
  intro x
  rw [pay_iff,pay_iff]
  obtain ⟨z,hz,ez⟩ := hw.1.1
  constructor
  · rintro ⟨i,hi,y,gy,hits⟩
    rcases el i hi y gy with ⟨_,rfl⟩|⟨j,hj,_,g⟩
    · obtain ⟨m,gm,q,hq,qx⟩ := hits z hz
      have e := (hv.1.2 z hz).unique gm (ev z hz)
      subst m
      obtain ⟨qd,j⟩ := (hu q).mp hq
      exact .inr ⟨q,qd,j,qx⟩
    · exact .inl ⟨j,hj,y,g,hits⟩
  · rintro (⟨i,hi,y,gy,hits⟩|⟨q,qd,j,qx⟩)
    · obtain ⟨m,hm,sm⟩ := hw.1.2 i hi
      exact ⟨m,hm,y,lookup m hm y (.inr ⟨i,hi,sm,gy⟩),hits⟩
    · exact ⟨z,hz,v,lookup z hz v (.inl ⟨ez,rfl⟩),
        fun i hi => ⟨u,ev i hi,q,(hu q).mpr ⟨qd,j⟩,qx⟩⟩


theorem chooseEnlarged (H : Weak E) (hw : Omega E w) (hb : Pruned E w a b)
    (hc : Table E w b c) (ht : Pruned E w a t) (tb : t ⊑ b) (dt : d ⊑ t)
    (wins : ∀ p, E p d → ∀ l, Table E w b l → Enlarged E w c r d p l → Can E w a t l p) :
    ∃ f, Chosen E w a t c r d f := by
  have h := (SetProof.consequence.{0} _ _).mp
    (simultaneous (Core.eq v0 (u2 (0 : Fin 5)))
      (expansion (u2 1) (u2 2) (u2 3) (u2 4) v1 v0) (Core.eq v0 v1)) M E H
  have hh := (closeInputSemantics E _).mp h d ![t,w,c,r,d]
  simp only [satAll,satImp,satAnd,satOmega,satPruned,satEx,satBall,satIncl,satTable,satMem,
    specifies,satApply,satEq,satExpansion,Function.comp_def,Option.elim,selected,satCan,satAt,
    satExact,satEval] at hh
  obtain ⟨f,hf⟩ := hh w a b ⟨hw,hb⟩
  refine ⟨f,?_⟩
  intro p hp
  obtain ⟨l,hl⟩ := expansionExists H hw hc r d p
  obtain ⟨tl,en⟩ := expansionFacts H hw hc (incTrans dt tb) hl
  obtain ⟨s,win,row⟩ := hf p hp t l p
    ⟨⟨⟨⟨⟨⟨⟨rfl,fun _ e => e⟩,⟨hl,fun _ e => expansionUnique H hc e hl⟩⟩,
      ⟨rfl,fun _ e => e⟩⟩,ht⟩,tb⟩,tl⟩,dt _ hp⟩ (wins p hp l tl en)
  exact ⟨l,s,en,win,row⟩

theorem conePlay (H : Weak E) (hw : Omega E w) (ht : Tree E w a t)
    (hp : E p t) (hd : Cone E t p d) (hx : Play E w a d x) : p ⊑ x := by
  obtain ⟨i,hi,sp,_⟩ := ht p hp
  obtain ⟨q,hq,sq,qx⟩ := playPrefix H hw hx hi
  rcases ((hd q).mp hq).2 with e|e
  · exact incTrans (seqInc H sp sq sp (incSelf E _) e (incSelf E _)) qx
  · exact incTrans e qx

theorem immediate (H : Weak E) (hw : Omega E w) (ht : Pruned E w a t)
    (hp : E p t) (pay : ∀ x, p ⊑ x → Pay E w c x) : Can E w a t c p := by
  obtain ⟨d,hd⟩ := makeCone H t p
  have pr := conePruned H hw ht hp hd
  obtain ⟨s,win⟩ := thinFirst H hw pr (incSelf E _) (fun _ _ _ _ h _ => h)
    (fun x hx => pay x (conePlay H hw ht.1.1 hp hd hx))
  exact ⟨s,d,hd,win⟩

theorem jumpUp (j : Jump E w r p q) (qy : q ⊑ y) (H : Weak E) : Jump E w r p y :=
  ⟨⟨incTrans j.1.1 qy,fun e => j.1.2 (incEq H j.1.1 (e.symm ▸ qy))⟩,
    fun i hi pi => hitUp (j.2 i hi pi) qy⟩

theorem playJump (H : Weak E) (hw : Omega E w) (ht : Tree E w a t)
    (hp : E p t) (hx : Play E w a t x) (px : p ⊑ x) (hb : Tree E w a b)
    (row : Core.graphOn E r w ∧ ∀ i, E i w → ∃ u, graphValue E r i u ∧ u ⊑ b)
    (hits : ∀ i, E i w → Hit E r i x) :
    ∃ q, E q t ∧ q ⊑ x ∧ Jump E w r p q := by
  by_cases pend : ∃ i, E i w ∧ Pending E r p i
  · obtain ⟨i,hi,pi⟩ := pend
    obtain ⟨u,gu,q,hq,qx⟩ := hits i hi
    obtain ⟨v,gv,vb⟩ := row.2 i hi
    have eq := (row.1.1.2 i hi).unique gu gv
    subst v
    have qt := onPlay H hb (vb _ hq) hx qx
    have nq : ¬q ⊑ p := fun qp => pi.1 ⟨u,gu,q,hq,qp⟩
    have pq := (linearBelow H hw ht qt hp hx.1 qx px).resolve_left nq
    refine ⟨q,qt,qx,⟨pq,fun e => nq (e ▸ incSelf E p)⟩,?_⟩
    intro j hj pj
    rcases ordCompare H (natFacts H hw i hi).1 (natFacts H hw j hj).1 with e|e|e
    · subst j; exact ⟨u,gu,q,hq,incSelf E _⟩
    · exact (pi.1 (pj.2 _ e)).elim
    · exact (pj.1 (pi.2 _ e)).elim
  obtain ⟨i,hi,sp,_⟩ := ht p hp
  obtain ⟨j,hj,sj⟩ := hw.1.2 i hi
  obtain ⟨q,hq,sq,qx⟩ := playPrefix H hw hx hj
  have nq : ¬q ⊑ p := by
    intro e
    have h := domInc (seqDom sq) (seqDom sp) e i ((sj i).mpr (.inr rfl))
    exact noCycle H i i h h
  exact ⟨q,hq,qx,⟨(linearBelow H hw ht hq hp hx.1 qx px).resolve_left nq,
    fun e => nq (e ▸ incSelf E p)⟩,fun i hi pi => (pend ⟨i,hi,pi⟩).elim⟩

def Front (E : M → M → Prop) (w r p u g : M) :=
  ∀ q, E q g ↔ E q u ∧ Jump E w r p q ∧
    ∀ y, E y u → setIncl E y q → Jump E w r p y → y = q

theorem makeFront (H : Weak E) (w r p u : M) : ∃ g, Front E w r p u g := by
  apply subsetWeak H (jump (u1 (0 : Fin 4)) (u1 1) (u1 2) v0 ⊓
    Core.ball (u1 3) ((Core.subset v0 v1).imp
      ((jump (u2 0) (u2 1) (u2 2) v0).imp (Core.eq v0 v1)))) ![w,r,p,u] u
    (fun q => Jump E w r p q ∧ ∀ y, E y u → y ⊑ q → Jump E w r p y → y = q)
  intro q
  simp only [satAnd,satJump,satBall,satImp,satIncl,satEq,Option.elim]
  rfl

def Grafts (E : M → M → Prop) (w a t c r g f : M) :=
  ∀ q, E q g → ∃ s m, Cone E t q m ∧ Quasi E w a m s ∧ Avoid E w a r s ∧
    (¬∃ v, Win E w a s c v) ∧ Row E f q s

theorem chooseGrafts (H : Weak E) (hw : Omega E w) (hb : Pruned E w a b)
    (hc : Table E w b c) (ht : Pruned E w a t) (tb : t ⊑ b)
    (hr : Core.graphOn E r w ∧ ∀ i, E i w → ∃ u, graphValue E r i u ∧ u ⊑ b)
    (gt : g ⊑ t) (hg : ∀ q, E q g → Good E w a t c r q) :
    ∃ f, Grafts E w a t c r g f := by
  obtain ⟨f,hf⟩ := separateRows H
    (route (u2 (0 : Fin 5)) (u2 1) (u2 2) (u2 3) (u2 4) v1 v0)
    ![w,a,t,c,r] g t (Route E w a t c r) (fun _ _ => satRoute H ..)
  -- The relation also needs the cone condition.
  obtain ⟨l,hl⟩ := separateRows H
    ((Core.subset v0 v1 ⊔ Core.subset v1 v0) ⊓ Core.eval (u2 (0 : Fin 1)) v1 v0)
    (fun _ => f) g t (fun x y => (y ⊑ x ∨ x ⊑ y) ∧ graphValue E f x y)
    (by intro x y; simp only [satAnd,satOr,satIncl,satEval,Option.elim])
  refine ⟨l,?_⟩
  intro q hq
  have qt := gt _ hq
  obtain ⟨v,⟨⟨m,hm,qs⟩,av⟩,no⟩ := hg q hq
  obtain ⟨i,hi⟩ := startLow H hw hb hc ht.1.1 tb qt hm qs av no
  obtain ⟨s,hs⟩ := subsetWeak H
    (route (u1 (0 : Fin 6)) (u1 1) (u1 2) (u1 3) (u1 4) (u1 5) v0)
    ![w,a,t,c,r,q] m (Route E w a t c r q) (fun _ => satRoute H ..)
  have qk := builtQuasi H hw ht.1.1 qt hm hi hs ht.1.2
  refine ⟨s,m,hm,qk,builtAvoid H hw hb.1.1 hr ht.1.1 qt hm hs qk,
    builtNoWin H hw ht.1.1 qt hm hs qk,?_⟩
  intro y
  rw [hs y,hm y,hl q y,hf q y]
  exact ⟨fun h => ⟨hq,h.1.1,h.1.2,hq,h.1.1,h.2⟩,fun h => ⟨⟨h.2.1,h.2.2.1⟩,h.2.2.2.2.2⟩⟩


def Splice (E : M → M → Prop) (w r p u g f k : M) :=
  ∀ y, E y k ↔ (E y u ∧ ¬Jump E w r p y) ∨
    ∃ q, E q g ∧ setIncl E q y ∧ graphValue E f q y

theorem makeSplice (H : Weak E) (hw : Omega E w) (ht : Tree E w a t)
    (hp : E p t) (hd : Cone E t p d) (qu : Quasi E w a d u)
    (fg : Front E w r p u g) (gf : Grafts E w a t c r g f) :
    ∃ k, Splice E w r p u g f k ∧ Quasi E w a d k ∧
      (∀ x, E x u → ¬Jump E w r p x → ∀ y, E y u → Step E x y → E y k) := by
  have ud := qu.1.2
  have ut : u ⊑ t := fun _ h => ((hd _).mp (ud _ h)).1
  have td := coneTree H hw ht hp hd
  let P := fun y => (E y u ∧ ¬Jump E w r p y) ∨
    ∃ q, E q g ∧ q ⊑ y ∧ graphValue E f q y
  obtain ⟨k,hk⟩ := subsetWeak H
    ((Core.mem v0 (u1 (0 : Fin 6)) ⊓ (jump (u1 1) (u1 2) (u1 3) v0).not) ⊔
      Core.bex (u1 4) (Core.subset v0 v1 ⊓ Core.eval (u2 5) v0 v1))
    ![u,w,r,p,g,f] d P
    (by intro y; simp only [satOr,satAnd,satMem,satNeg,satJump,satBex,satIncl,satEval,Option.elim,P]; rfl)
  have kd : k ⊑ d := fun _ h => ((hk _).mp h).1
  have sp : Splice E w r p u g f k := by
    intro y
    refine (hk y).trans ⟨And.right,fun h => ⟨?_,h⟩⟩
    rcases h with ⟨yu,_⟩|⟨q,hq,qy,e⟩
    · exact ud _ yu
    obtain ⟨s,m,hm,qs,_,_,row⟩ := gf q hq
    exact (hd y).mpr ⟨((hm y).mp (qs.1.2 _ ((row y).mpr e))).1,
      .inr (incTrans ((fg q).mp hq).2.1.1.1 qy)⟩
  have tk := subTree td kd (by
    intro x xd y yk xy
    apply (sp x).mpr
    rcases (sp y).mp yk with ⟨yu,nj⟩|⟨q,hq,qy,e⟩
    · exact .inl ⟨down H hw td qu.1.1.1.1 xd yu xy,fun j => nj (jumpUp j xy H)⟩
    obtain ⟨s,m,hm,qs,_,_,row⟩ := gf q hq
    obtain ⟨qu',_,mn⟩ := (fg q).mp hq
    have xt := ((hd x).mp xd).1
    by_cases qx : q ⊑ x
    · exact .inr ⟨q,hq,qx,(row x).mp (down H hw ht qs.1.1.1.1 xt ((row y).mpr e) xy)⟩
    obtain ⟨_,_,sy,_⟩ := td y (kd _ yk)
    have xq := (linearBelow H hw td (ud _ qu') xd sy qy xy).resolve_left qx
    have xu := down H hw td qu.1.1.1.1 xd qu' xq
    exact .inl ⟨xu,fun j => qx (mn x xu xq j ▸ incSelf E x)⟩)
  have enter (x : M) (xu : E x u) (nj : ¬Jump E w r p x)
      (y : M) (yu : E y u) (st : Step E x y) : E y k := by
    apply (sp y).mpr
    by_cases j : Jump E w r p y
    · have yg : E y g := by
        refine (fg y).mpr ⟨yu,j,?_⟩
        intro z zu zy jz
        obtain ⟨_,_,sy,_⟩ := qu.1.1.1.1 y yu
        rcases linearBelow H hw qu.1.1.1.1 zu xu sy zy st.1 with e|e
        · exact (nj (jumpUp jz e H)).elim
        exact (betweenStep H hw qu.1.1.1.1 xu zu yu st e zy).resolve_left (fun h => nj (h.symm ▸ jz))
      obtain ⟨s,m,hm,qs,_,_,row⟩ := gf y yg
      exact .inr ⟨y,yg,incSelf E _,(row y).mp (through H hw ht (ut _ yu) hm qs.1.1 qs.1.2)⟩
    exact .inl ⟨yu,j⟩
  have children (x : M) (xk : E x k) :
      (∃ y, E y k ∧ Step E x y) ∧ (¬¬First E w x → ∀ y, E y d → Step E x y → E y k) := by
    rcases (sp x).mp xk with ⟨xu,nj⟩|⟨q,hq,qx,e⟩
    · obtain ⟨y,yu,st⟩ := qu.1.1.2 x xu
      exact ⟨⟨y,enter x xu nj y yu st,st⟩,fun n z zd sz =>
        enter x xu nj z (qu.2 x xu n z zd sz) sz⟩
    obtain ⟨s,m,hm,qs,_,_,row⟩ := gf q hq
    have xs := (row x).mpr e
    have add (y : M) (ys : E y s) (st : Step E x y) : E y k :=
      (sp y).mpr (.inr ⟨q,hq,incTrans qx st.1,(row y).mp ys⟩)
    obtain ⟨y,ys,st⟩ := qs.1.1.2 x xs
    exact ⟨⟨y,add y ys st,st⟩,fun n z zd sz => add z (qs.2 x xs n z
      ((hm z).mpr ⟨((hd z).mp zd).1,.inr (incTrans qx sz.1)⟩) sz) sz⟩
  obtain ⟨z,zu,ez⟩ := qu.1.1.1.2
  have zk := (sp z).mpr (.inl ⟨zu,fun j => j.1.2 (strictEmpty H ez j.1.1)⟩)
  exact ⟨k,sp,⟨⟨⟨⟨tk,z,zk,ez⟩,fun x h => (children x h).1⟩,kd⟩,
    fun x h => (children x h).2⟩,enter⟩

theorem spliceCone (H : Weak E) (hw : Omega E w) (ht : Tree E w a t)
    (tu : Tree E w a u) (ut : u ⊑ t) (kt : k ⊑ t) (fg : Front E w r p u g) (sp : Splice E w r p u g f k)
    (hq : E q g) (hm : Cone E t q m) (qs : Quasi E w a m s)
    (row : Row E f q s) : Cone E k q s := by
  obtain ⟨qu,jq,mn⟩ := (fg q).mp hq
  intro y
  constructor
  · intro ys
    obtain ⟨yt,e⟩ := (hm y).mp (qs.1.2 _ ys)
    refine ⟨(sp y).mpr ?_,e⟩
    by_cases qy : q ⊑ y
    · exact .inr ⟨q,hq,qy,(row y).mp ys⟩
    have yq := e.resolve_right qy
    have yu := down H hw ht tu yt qu yq
    exact .inl ⟨yu,fun j => qy (mn y yu yq j ▸ incSelf E y)⟩
  · rintro ⟨yk,e⟩
    have qt := ut _ qu
    rcases e with yq|qy
    · exact down H hw ht qs.1.1.1.1 (kt _ yk) (through H hw ht qt hm qs.1.1 qs.1.2) yq
    rcases (sp y).mp yk with ⟨_,nj⟩|⟨l,lg,ly,ev⟩
    · exact (nj (jumpUp jq qy H)).elim
    obtain ⟨lu,jl,mnl⟩ := (fg l).mp lg
    obtain ⟨_,_,sy,_⟩ := ht y (kt _ yk)
    have e : l = q := by
      rcases linearBelow H hw ht (ut _ lu) qt sy ly qy with h|h
      · exact mn l lu h jl
      · exact (mnl q qu h jq).symm
    subst l; exact (row y).mpr ev


theorem restrictWin (H : Weak E) (hw : Omega E w) (hv : Win E w a k c v)
    (qv : E q v) (hs : Cone E k q s) : ∃ y, Win E w a s c y := by
  obtain ⟨m,hm⟩ := makeCone H v q
  have pr := conePruned H hw hv.1.1.1.1 qv hm
  have mv : m ⊑ v := fun _ h => ((hm _).mp h).1
  refine ⟨m,⟨⟨⟨pr,?_⟩,?_⟩,?_⟩,fun x h => hv.2 x (playMono mv h)⟩
  · intro x h
    obtain ⟨xv,e⟩ := (hm x).mp h
    exact (hs x).mpr ⟨hv.1.1.1.2 _ xv,e⟩
  · intro x xm n y ys st
    obtain ⟨yk,e⟩ := (hs y).mp ys
    exact (hm y).mpr ⟨hv.1.1.2 x (mv _ xm) n y yk st,e⟩
  · exact fun x xm n y ym z zm => hv.1.2 x (mv _ xm) n y (mv _ ym) z (mv _ zm)

theorem graftGood (H : Weak E) (hw : Omega E w) (hb : Pruned E w a b)
    (hc : Table E w b c) (ht : Pruned E w a t) (tb : t ⊑ b) (hp : E p t)
    (hr : Core.graphOn E r w ∧ ∀ i, E i w → ∃ u, graphValue E r i u ∧ u ⊑ b)
    (hd : Cone E t p d) (qu : Quasi E w a d u)
    (goodJump : ∀ q, E q u → Jump E w r p q → Good E w a t c r q)
    (no : ¬∃ v, Win E w a u c v) : Good E w a t c r p := by
  have tr := ht.1.1
  have ut : u ⊑ t := fun _ h => ((hd _).mp (qu.1.2 _ h)).1
  obtain ⟨g,fg⟩ := makeFront H w r p u
  obtain ⟨f,gf⟩ := chooseGrafts H hw hb hc ht tb hr (g := g)
    (fun _ h => ut _ ((fg _).mp h).1)
    (fun q h => goodJump q ((fg q).mp h).1 ((fg q).mp h).2.1)
  obtain ⟨k,sp,qk,enter⟩ := makeSplice H hw tr hp hd qu fg gf
  have kt : k ⊑ t := fun _ h => ((hd _).mp (qk.1.2 _ h)).1
  have tk := qk.1.1.1.1
  have atMark (q : M) (hq : E q g) :
      ∃ s, Cone E k q s ∧ Avoid E w a r s ∧ ¬∃ v, Win E w a s c v := by
    obtain ⟨s,m,hm,qs,av,n,rs⟩ := gf q hq
    exact ⟨s,spliceCone H hw tr qu.1.1.1.1 ut kt fg sp hq hm qs rs,av,n⟩
  refine ⟨k,⟨⟨d,hd,qk⟩,?_⟩,?_⟩
  · intro x hx hits
    have px := conePlay H hw tr hp hd (playMono qk.1.2 hx)
    obtain ⟨y,yt,yx,j⟩ := playJump H hw tr hp (playMono kt hx) px hb.1.1 hr hits
    rcases (sp y).mp (onPlay H tr yt hx yx) with ⟨_,nj⟩|⟨q,hq,qy,_⟩
    · exact nj j
    obtain ⟨s,hs,av,_⟩ := atMark q hq
    apply av x _ hits
    refine ⟨hx.1,fun i hi => ?_⟩
    obtain ⟨l,lk,e⟩ := hx.2 i hi
    have qt := ut _ ((fg q).mp hq).1
    exact ⟨l,(hs l).mpr ⟨lk,linearBelow H hw tr (kt _ lk) qt hx.1
      (fun z hz => ((e z).mp hz).1) (incTrans qy yx)⟩,e⟩
  · rintro ⟨v,win⟩
    have clean (x : M) (xv : E x v) : E x u ∧ ¬Jump E w r p x := by
      rcases (sp x).mp (win.1.1.1.2 _ xv) with h|⟨q,hq,qx,_⟩
      · exact h
      obtain ⟨s,hs,_,n⟩ := atMark q hq
      have qv := down H hw tr win.1.1.1.1.1.1 (ut _ ((fg q).mp hq).1) xv qx
      exact (n (restrictWin H hw win qv hs)).elim
    apply no
    refine ⟨v,⟨⟨⟨win.1.1.1.1,fun x h => (clean x h).1⟩,?_⟩,win.1.2⟩,win.2⟩
    intro x xv n y yu st
    exact win.1.1.2 x xv n y (enter x (clean x xv).1 (clean x xv).2 y yu st) st

/-- Failure to win the enlargement would make every first advance
in the full nonlosing tree good. Grafting at those advances contradicts
badness of the starting position. -/
theorem badWins (H : Weak E) (hw : Omega E w) (hb : Pruned E w a b)
    (hc : Table E w b c) (ht : Pruned E w a t) (tb : t ⊑ b)
    (hr : Core.graphOn E r w ∧ ∀ i, E i w → ∃ u, graphValue E r i u ∧ u ⊑ b)
    (bad : ∀ x, E x d ↔ E x t ∧ ¬Good E w a t c r x)
    (hp : E p d) (hl : Table E w b l) (en : Enlarged E w c r d p l) :
    Can E w a t l p := by
  obtain ⟨pt,ng⟩ := (bad p).mp hp
  obtain ⟨m,hm⟩ := makeCone H t p
  have pr := conePruned H hw ht pt hm
  have mt : m ⊑ t := fun _ h => ((hm _).mp h).1
  by_contra fail
  obtain ⟨u,fu⟩ := fullExists H w a m l
  obtain ⟨qu,lose⟩ := fullResult H hw pr
    (fun v hv vm => pasteRule simultaneous H hw hb hl hv (incTrans vm (incTrans mt tb)))
    (by rintro ⟨v,win⟩; exact fail ⟨v,m,hm,win⟩) fu
  apply ng
  apply graftGood H hw hb hc ht tb pt hr hm qu
  · intro q qu' j
    by_contra nq
    have qm := qu.1.2 _ qu'
    have qd := (bad q).mpr ⟨mt _ qm,nq⟩
    exact ((fu q).mp qu').2 q qm (incSelf E _)
      (immediate H hw pr qm (fun x qx => (en x).mpr (.inr ⟨q,qd,j,qx⟩)))
  · rintro ⟨v,win⟩
    obtain ⟨z,hz,ez⟩ := qu.1.1.1.2
    exact lose z hz ⟨v,u,(fun x => ⟨fun h => ⟨h,.inr (fun y hy => (ez y hy).elim)⟩,And.left⟩),
      win.1,fun x hx => (en x).mpr (.inl (win.2 x hx))⟩

theorem determinacy : Expected.determinacy := by
  apply ofRows
  intro M ne E H w a b c hw hb hc t safeT tb p hp i hi r er
  obtain ⟨y,ey,hr⟩ := hc.2 i hi
  have e := (hc.1.1.2 i hi).unique ey er
  subst y
  obtain ⟨d,bad⟩ := subsetWeak H
    (good (u1 (0 : Fin 5)) (u1 1) (u1 2) (u1 3) (u1 4) v0).not
    ![w,a,t,c,r] t (fun x => ¬Good E w a t c r x)
    (by intro x; simp only [satNeg,satGood,Option.elim]; rfl)
  have dt : setIncl E d t := fun _ h => ((bad _).mp h).1
  by_contra ng
  obtain ⟨q,qt,qd,mn⟩ := minNode H hw safeT.1.1.1
    (Core.mem v0 (u1 (0 : Fin 1))) (fun _ => d) (fun x => E x d)
    (fun _ => Iff.rfl) hp ((bad p).mpr ⟨hp,ng⟩)
  obtain ⟨f,ch⟩ := chooseEnlarged H hw hb hc safeT.1 tb dt
    (r := r) (fun _ h _ tl en => badWins H hw hb hc safeT.1 tb hr bad h tl en)
  obtain ⟨k,hk⟩ := makeCone H t q
  exact safeT.2 q qt (switch H hw safeT.1 dt qd hk
    (fun x xd xq => mn x (dt _ xd) xq xd) hb.1.1 hr
    (fun x hits => pay_iff.mpr ⟨i,hi,r,er,hits⟩) ch)

end PC2D1.FND06.C06_04a

