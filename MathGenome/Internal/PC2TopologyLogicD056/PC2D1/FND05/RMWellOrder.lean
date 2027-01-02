import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMWellOrder
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMGraphs
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMTables

namespace PC2D1.FND05.RMWellOrder
open PC2D1.FND04 TwoSort RM RMRecords Henkin RMGraphs Function
open RMTrees (descending wellOrder linearOrder totalGraph)
open Arithmetic (zero succ)
local notation "D" => Derives RCA0
noncomputable section
set_option maxHeartbeats 1000000

variable (w : World)
local notation "N" => World.Num w

def M (u : Nat) (x : N) := w.holds (.mem (rep w x) u)
theorem sm (ρ : Env w) (t : Tm) (u : Nat) :
    S w ρ (.mem t u) ↔ M w u (E w ρ t) := by
  let a := Formula.mem (v 0) u
  have h := changeOne w a 0 v (t.subst (rep w ∘ ρ)) (rep w (E w ρ t)) (vr ..).symm
  have k := changeOne w a 0 v (rep w (E w ρ t)) (t.subst (rep w ∘ ρ)) (vr ..)
  unfold a at h k
  simp only [World.Sat,Formula.subst,show ∀ σ : Nat → Tm, (v 0).subst σ = σ 0 from fun _ => rfl, update_self] at h k
  exact ⟨h,k⟩

def R (x y : N) := M w 1 (pairN w x y)
def G (u : Nat) (x y : N) := M w u (pairN w x y)
def Seq (u : Nat) :=
  (∀ x : N, ∃ y, G w u x y ∧ ∀ z, G w u x z → z = y) ∧
  ∀ x y, G w u x y → M w 0 y ∧ ∀ z, G w u (x+1) z → R w z y

theorem seqIff (ρ : Env w) (u : Nat) :
    S w ρ (descending 0 1 u) ↔ Seq w u := by
  simp [descending,totalGraph,functionOn,graphAt,pairMem,sAnd,sAll,sEx,sImp,sEq,sm,ep,Seq,G,R,← show v = (FirstOrder.Language.Term.var : Nat → Tm) from rfl]

def Bad := (∀ x, M w 3 x → M w 0 x) ∧ (∃ x, M w 3 x) ∧
  ∀ x, M w 3 x → ∃ y, M w 3 y ∧ R w y x

theorem badIff (ρ : Env w) : S w ρ (leastProperty 0 1 3).neg ↔ Bad w := by
  simp [leastProperty,sNeg,sImp,sAnd,sEx,sAll,sm,pairMem,ep,Bad,R]

open private tid from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.FOSub
theorem instD (u : Nat) : D (.imp (.allSet 2 (descending 0 1 2).neg) (descending 0 1 u).neg) := by
  refine ⟨.instSet 2 _ u _ ?_⟩
  simp [Formula.Alpha,Formula.instSet,descending,totalGraph,functionOn,graphAt,pairMem,Formula.ex,Formula.conj,Formula.subst,Formula.binder,tid]

theorem posInd (ρ : Env w) (i : Nat) {a} (h : Pos a) (P : N → Prop)
    (r : ∀ n, S w (update ρ i n) a ↔ P n)
    (b : P 0) (s : ∀ n, P n → P (n+1)) (n : N) : P n := by
  obtain ⟨p,hp,e⟩ := normal _ h
  exact inductionS w ρ i p hp P (fun j => (normS w _ e).trans (r j)) b s n

theorem ltS (x : N) : x < x+1 := (w.discrete ..).mp le_rfl

theorem records (f : N → N) (hf : ∀ i y, G w 2 i y ↔ y = f i) (n : N) :
    ∃ b d, ∀ i, i < n → entry w b d i = f i := by
  let a := Formula.ex 1 (.ex 2 (boundedAll true 3 (v 0)
    (.ex 4 (.conj (read (v 1) (v 2) (v 3) (v 4)) (graphAt 2 (v 3) (v 4))))))
  have ha : Pos a := .ex 1 (.ex 2 (.loop 3 0 (by decide)
    (.ex 4 (.both (.basic (readD ..)) (.basic (.mem ..))))))
  refine posInd w (fun _ => 0) 0 ha (fun m => ∃ b d, ∀ i, i < m → entry w b d i = f i)
    ?_ ⟨0,0,fun i h => ((w.nn i).not_gt h).elim⟩ ?_ n
  · intro m
    unfold G at hf
    simp [a,sEx,sLoop _ _ 3 0 _ (by decide),sAnd,sRead,graphAt,pairMem,sm,ep,hf]
  · rintro m ⟨b,d,h⟩
    obtain ⟨u,t,k,l⟩ := push w b d m (f m)
    refine ⟨u,t,fun i hi => ?_⟩
    rcases below w hi with z|rfl
    · exact (k i z).trans (h i z)
    · exact l

/-- If all later values fell below their indices, a bound on the first n+1
values would give an injection of [k+1] into [k] for some k. -/
theorem late (f : N → N) (hf : ∀ i y, G w 2 i y ↔ y = f i)
    (inj : ∀ i j, i < j → f i ≠ f j) (n : N) :
    ∃ j, n < j ∧ j ≤ f j := by
  obtain ⟨b,d,e⟩ := records w f hf (n+1)
  let k := b+1
  obtain ⟨u,t,r⟩ := records w f hf (k+1)
  by_contra h
  apply (ltS w k).not_ge
  apply RMTables.bound (b := u) (d := t)
  intro i hi
  change entry w u t i < k ∧ _
  constructor
  · rw [r i hi]
    by_cases z : n < i
    · exact (lt_of_not_ge fun p => h ⟨i,z,p⟩).trans_le (RMTables.ltNext.mp hi)
    · rw [← e i (RMTables.ltNext.mpr (le_of_not_gt z))]
      exact (World.Rem.le (remEntry w b d i)).trans_lt (ltS w b)
  · rintro ⟨j,hj,q⟩
    exact inj j i hj ((r j (hj.trans hi)).symm.trans (q.trans (r i hi)))

/-- Keep values reached by their own numerical deadline. This bounded test
avoids forming the unrestricted range of a coded injection. -/
def selected := boundedEx false 1 (v 0) (graphAt 2 (v 1) (v 0))
def definesSet (u i : Nat) (p : Formula) :=
  Formula.all i (.iff (.mem (v i) u) p)

theorem selectBad : D (.imp (linearOrder 0 1) (.imp (descending 0 1 2)
    (.imp (definesSet 3 0 selected) (leastProperty 0 1 3).neg))) := by
  apply prove
  intro W ρ
  rw [sImp,sImp,sImp,seqIff,badIff]
  intro l s hs
  simp only [linearOrder,sAnd] at l
  have irr := l.2.1
  have tr := l.2.2.1
  simp [sAll,sNeg,sImp,sAnd,pairMem,sm,ep] at irr tr
  simp [definesSet,selected,sAll,sIff,sBound _ _ 1 0 _ (by decide),graphAt,pairMem,sm,ep] at hs
  choose f g u using s.1
  have hf (i y) : G W 2 i y ↔ y = f i := ⟨u i y,fun e => e.symm ▸ g i⟩
  have down (i) : R W (f (i+1)) (f i) := (s.2 _ _ (g i)).2 _ (g _)
  have strict (i j) : i < j → R W (f j) (f i) := by
    let a := Formula.ex 1 (.conj (graphAt 2 (v 0) (v 1))
      (.imp (lt (v 2) (v 0)) (pairMem 1 (v 1) (v 3))))
    have ha : Pos a := .ex 1 (.basic (dc (.mem ..) (.imp (.cmp true ..) (.mem ..))))
    refine posInd W (update (update ρ 2 i) 3 (f i)) 0 ha (fun m => i < m → R W (f m) (f i))
      ?_ (fun z => ((W.nn _).not_gt z).elim) ?_ j
    · intro m
      unfold G at hf
      simp [a,sEx,sAnd,sImp,sLt,graphAt,pairMem,sm,ep,hf,R]
    · intro m ih z
      rcases below W z with h|rfl
      · exact tr _ _ _ (down m) (ih h)
      · exact down _
  have inj (i j) (h : i < j) (e : f i = f j) : False := by
    have z := strict i j h
    rw [e] at z
    exact irr _ z
  refine ⟨fun x hx => ?_,⟨f 0,(hs _).mpr ⟨0,W.nn _,g 0⟩⟩,fun x hx => ?_⟩
  · obtain ⟨i,_,k⟩ := (hs x).mp hx
    exact (s.2 i x k).1
  · obtain ⟨i,_,k⟩ := (hs x).mp hx
    obtain ⟨j,hj,q⟩ := late W f hf inj i
    rw [(hf i x).mp k]
    exact ⟨f j,(hs _).mpr ⟨j,q,g j⟩,strict i j hj⟩

def MinP (P : N → Prop) (x : N) := P x ∧ ∀ y, y < x → ¬ P y

theorem minimumP (ρ : Env w) (a : Formula) (da : Delta0 a) (P : N → Prop)
    (r : ∀ x, S w (update ρ 8 x) a ↔ P x) (idle0 : 0 ∉ a.fv)
    (h : ∃ x, P x) : Tot w (MinP w P) := by
  constructor
  · by_contra no
    obtain ⟨x,hx⟩ := h
    have hn := inductionS w ρ 0 (boundedAll true 8 (v 0) a.neg)
      (sd (dl (by decide) (.neg da))) (fun n => ∀ y, y < n → ¬ P y)
      (by
        intro n
        simp [sLoop _ _ 8 0 _ (by decide),sNeg,update_comm (show (0:Nat) ≠ 8 by decide),
          sIdle _ _ idle0,r])
      (fun i hi => ((w.nn i).not_gt hi).elim)
      (by
        intro n ih y hy
        rcases below w hy with l|rfl
        · exact ih _ l
        · exact fun p => no ⟨_,p,ih⟩) (x+1)
    exact hn x (ltS w x) hx
  · intro x hx y hy
    exact le_antisymm (le_of_not_gt fun l => hy.2 _ l hx.1)
      (le_of_not_gt fun l => hx.2 _ l hy.1)

/-- Off the subset, restart with its numerically least member. This makes
the step total even at unreachable states. -/
def test (i : Nat) := Formula.conj (.mem (v i) 3)
  (.imp (.mem (v 2) 3) (pairMem 1 (v i) (v 2)))
def initial := Formula.conj (.mem (v 3) 3)
  (boundedAll true 8 (v 3) (Formula.mem (v 8) 3).neg)
def advance := Formula.conj (test 3) (boundedAll true 8 (v 3) (test 8).neg)
theorem testD (i) : Delta0 (test i) := dc (.mem ..) (.imp (.mem ..) (.mem ..))
theorem ip : Pos initial := .basic (dc (.mem ..) (dl (by decide) (.neg (.mem ..))))
theorem ap : Pos advance := .basic (dc (testD _) (dl (by decide) (.neg (testD _))))
theorem compat : compatible initial advance := by
  unfold compatible omits
  constructor
  · intro i hi
    simp at hi
    rcases hi with (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> decide
  · intro i hi
    simp at hi
    rcases hi with (rfl|rfl|rfl|rfl|rfl) <;> decide

def A := MinP w (M w 3)
def B (_i x : N) := MinP w (fun y => M w 3 y ∧ (M w 3 x → R w y x))
theorem initEq (ρ : Env w) : Init w ρ initial = A w := by
  funext y
  apply propext
  simp [Init,initial,sAnd,sm,sLoop _ _ 8 3 _ (by decide),sNeg,A,MinP]
theorem stepEq (ρ : Env w) : Step w ρ advance = B w := by
  funext i x y
  apply propext
  simp [Step,advance,test,sAnd,sm,sLoop _ _ 8 3 _ (by decide),sNeg,sImp,pairMem,ep,B,R,MinP]

theorem runTotal (h : Bad w) (n : N) : Tot w (Run w (A w) (B w) n) := by
  let ρ : Env w := fun _ => 0
  rw [← initEq w ρ,← stepEq w ρ]
  apply runTot w ρ ip ap compat
  · rw [initEq]
    exact minimumP w ρ _ (.mem (v 8) 3) _ (by simp [sm]) (by decide) h.2.1
  · rw [stepEq]
    intro i x
    apply minimumP w (update ρ 2 x) _ (testD 8) _ (by simp [test,sAnd,sImp,sm,pairMem,ep,R]) (by decide)
    by_cases hx : M w 3 x
    · obtain ⟨y,p,q⟩ := h.2.2 x hx
      exact ⟨y,p,fun _ => q⟩
    · obtain ⟨y,p⟩ := h.2.1
      exact ⟨y,p,fun e => (hx e).elim⟩

def iter := Formula.ex 7 (.conj (.equal (v 7) (v 0)) (history initial advance))
theorem iterP : Pos iter := .ex 7 (.both (.basic (.equal ..)) (historyP ip ap))
theorem iterFresh : omits iter [4,9] := by
  intro i hi
  have hi' : i = 4 ∨ i = 9 := by simpa using hi
  have f := histFresh compat i hi'
  rcases hi' with rfl|rfl <;>
    simp [iter,Formula.ex,Formula.conj,Formula.fv,v,FirstOrder.Language.Term.varFinset,f]

theorem iterIff (ρ : Env w) (x y : N) :
    S w (update (update ρ 0 x) 3 y) iter ↔ Run w (A w) (B w) x y := by
  simp [iter,sEx,sAnd,sEq,update_comm (show (3:Nat) ≠ 7 by decide),sHistory _ _ compat,
    initEq,stepEq]

theorem runMem {x y : N} (r : Run w (A w) (B w) x y) : M w 3 y := by
  obtain ⟨b,d,⟨p,q⟩,rfl⟩ := r
  rcases (w.nn x).eq_or_lt with e|e
  · rw [← e]
    exact p.1
  · obtain ⟨i,hi⟩ := w.diff (w.oneLe e)
    rw [add_comm] at hi
    subst x
    exact (q i (ltS w i)).1.1

theorem runDown (h : Bad w) {x y z : N} (r : Run w (A w) (B w) x y)
    (s : Run w (A w) (B w) (x+1) z) : R w z y := by
  obtain ⟨b,d,⟨p,q⟩,rfl⟩ := s
  have r' : Run w (A w) (B w) x (entry w b d x) :=
    ⟨b,d,⟨p,fun i hi => q i (hi.trans (ltS w x))⟩,rfl⟩
  rw [(runTotal w h x).2 _ r' _ r]
  exact (q x (ltS w x)).1.2 (runMem w r')

local notation "L" => leastProperty 0 1 3
local notation "F" => function false iter
theorem funD : D (.imp (L).neg F) := by
  apply prove
  intro W ρ
  simp [sImp,badIff,function,inputs,sAll,sTotal _ _ 3 _ (by decide) (iterFresh 4 (by simp)),iterIff]
  exact runTotal W

theorem descendD (u : Nat) {p : Formula} (hp : D (.iff (code false iter) p)) :
    D (.imp (L).neg (.imp (definesSet u 9 p) (descending 0 1 u))) := by
  apply prove
  intro W ρ
  rw [sImp,badIff,sImp,seqIff]
  intro h g
  simp [definesSet,sAll,sIff,sm,normS _ _ hp,code,sEx,sAnd,sEq,ep,iterIff] at g
  have e (x y) : G W u x y ↔ Run W (A W) (B W) x y := by
    rw [G,g]
    constructor
    · rintro ⟨i,j,k,r⟩
      obtain ⟨rfl,rfl⟩ := pInj W k
      exact r
    · exact fun r => ⟨x,y,rfl,r⟩
  constructor
  · intro x
    obtain ⟨⟨y,r⟩,k⟩ := runTotal W h x
    exact ⟨y,(e ..).mpr r,fun z hz => k y r z ((e ..).mp hz)⟩
  · intro x y hy
    have r := (e ..).mp hy
    exact ⟨h.1 y (runMem W r),fun z hz => runDown W h r ((e ..).mp hz)⟩

theorem genImp {a b : Formula} (u : Nat) (hu : u ∉ a.fs) (d : D (.imp a b)) :
    D (.imp a (.allSet u b)) :=
  ⟨.mp (.distSet u _ _ hu) (.genSet u d.some)⟩

theorem useSet {a b p : Formula} (u : Nat) (ha : u ∉ a.fs) (hb : u ∉ b.fs)
    (ex : D (.imp a (.exSet u p))) (d : D (.imp a (.imp p b))) : D (.imp a b) := by
  have r : D (.imp (.conj a b.neg) (.allSet u p.neg)) := by
    apply genImp u (by simp [Formula.conj,Formula.fs,ha,hb])
    apply prove
    intro W ρ
    have h := sound W ρ d
    simp only [sImp,sAnd,sNeg] at h ⊢
    exact fun e f => e.2 (h e.1 f)
  apply prove
  intro W ρ
  have h := sound W ρ r
  have k := sound W ρ ex
  simp only [Formula.exSet,sImp,sAnd,sNeg] at h k ⊢
  exact fun e => Classical.byContradiction fun f => k e (h ⟨e,f⟩)

local notation "NoD" => Formula.allSet 2 (Formula.neg (descending 0 1 2))
local notation "AllL" => Formula.allSet 3 L
local notation "Lin" => linearOrder 0 1

theorem fromBad : D (.imp (L).neg (NoD).neg) := by
  obtain ⟨_,_,p,q,_,hp,hq,_,_,_,e,c,_⟩ := graphs false iter iterP iterFresh
  let l := p.fs ∪ q.fs ∪ (L).neg.fs ∪ (NoD).neg.fs
  let u := fresh l
  have hu : u ∉ p.fs ∪ q.fs ∪ (L).neg.fs ∪ (NoD).neg.fs :=
    fun f => lt_irrefl _ (freshGt l u f)
  simp only [Finset.mem_union,not_or] at hu
  have mem : deltaInstance 9 u p q ∈ RCA0 :=
    Or.inr ⟨9,u,p,q,hp,hq,hu.1.1.1,hu.1.1.2,rfl⟩
  have d : D (.imp (L).neg (.exSet u (definesSet u 9 p))) :=
    composeD (RMLogic.specializeClosure ⟨.premise _ mem⟩) (composeD c funD)
  apply useSet u hu.1.2 hu.2 d
  apply prove
  intro W ρ
  have h := sound W ρ (descendD u e)
  have k := sound W ρ (instD u)
  simp only [sImp,sNeg] at h k ⊢
  exact fun a b f => k f (h a b)

theorem selectedExists : D (.exSet 3 (definesSet 3 0 selected)) := by
  have ds : Delta0 selected := .ex false 1 (v 0) (by decide) (.mem ..)
  have mem : deltaInstance 0 3 selected selected.neg ∈ RCA0 :=
    Or.inr ⟨0,3,selected,selected.neg,sd ds,sd (.neg ds),by decide,by decide,rfl⟩
  apply mp (RMLogic.specializeClosure ⟨.premise _ mem⟩)
  apply prove
  intro W ρ
  simp [sAll,sIff,sNeg]

open private unchanged updateId from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMLogicDerivation
theorem leastInst : D (.imp AllL L) := by
  refine ⟨.instSet 3 _ 3 _ ?_⟩
  simp [Formula.instSet,updateId,unchanged,Formula.Alpha]

theorem fromSeq : D (.imp (.conj Lin (descending 0 1 2)) (AllL).neg) := by
  apply useSet 3 (by decide) (by decide) (liftD _ selectedExists)
  apply prove
  intro W ρ
  have h := sound W ρ selectBad
  have k := sound W ρ leastInst
  simp only [sImp,sNeg,sAnd] at h k ⊢
  exact fun a b c => h a.1 a.2 b (k c)

theorem equivalence : Expected.equivalence := by
  have m : D (.imp (NoD) AllL) := genImp 3 (by decide) (uncontraD fromBad)
  have n : D (.imp (.conj Lin AllL) NoD) := by
    apply genImp 2 (by decide)
    apply prove
    intro W ρ
    have h := sound W ρ fromSeq
    simp only [sImp,sNeg,sAnd] at h ⊢
    exact fun a b => h ⟨a.1,b⟩ a.2
  unfold Expected.equivalence
  apply prove
  intro W ρ
  have h := sound W ρ m
  have k := sound W ρ n
  change S W ρ (.imp Lin (.iff (.conj Lin (NoD).neg.neg) AllL))
  simp only [sImp,sAnd,sNeg,sIff,not_not] at h k ⊢
  exact fun l => ⟨fun a => h a.2,fun b => ⟨l,k ⟨l,b⟩⟩⟩

end
end PC2D1.FND05.RMWellOrder
