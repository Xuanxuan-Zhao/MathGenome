import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C06_06
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.WeakLimits
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.WeakReservoir
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.WeakComposites
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.WeakStageTests
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND06.C06_06
open JointFoundations.FND02 FirstOrder.Language WeakRanks WeakOpen WeakBounds WeakCodes
open JointFoundations.FND02.Core (graphOn graphValue setIncl)
open WeakGrafting (Code Accept satCoded)
open GameRules (Player)
open private satAnd satAll satEx satBall satBex satExact satMem satImp satNeg satOr
  from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.WeakRanks
variable {α M : Type} [Nonempty M] {E : M → M → Prop}
local notation "Sat" => Core.satisfies
local notation "Weak" => fun R => SetTheory.models R WeakTheory.base
variable {w a t b s p d f g u r A B : M}

def Outcome (P : Player) (q : Prop) := match P with
  | .I => q
  | .II => ¬ q

def Win (E : M → M → Prop) (P : Player) (w a t A : M) :=
  ∃ S, Strat E P w a t S ∧ ∀ x, Play E w a S x →
    Outcome P (∃ y, E y A ∧ Trace E t x y)

theorem satLift (q : Form (Option α)) (v : Option (Option α) → M) :
    Sat E (Formula.relabel (Option.map some) q) v ↔ Sat E q (v ∘ Option.map some) := by
  let _ := Core.interpret E
  simp only [Core.satisfies, Formula.realize_relabel]

theorem satWin (P : Player) (w a t A : α) (v : α → M) :
    Sat E (WeakTheory.hasWin P w a t (winsTest (some t) (some A) none)) v ↔
      Win E P (v w) (v a) (v t) (v A) := by
  cases P <;> simp only [WeakTheory.hasWin,WeakTheory.winning,satEx,satAnd,satStrat,
    satAll,satImp,satPlay,satNeg,satLift,winsTest,satBex,satTrace,Function.comp_apply,
    Option.map,Option.elim,Win,Outcome]

omit [Nonempty M] in
theorem playLarger {x : M} (sub : setIncl E s t) (h : Play E w a s x) :
    Play E w a t x := by
  refine ⟨h.1,fun i hi => ?_⟩
  obtain ⟨v,hv,rv⟩ := h.2 i hi
  exact ⟨v,sub v hv,rv⟩

theorem transferWin {P : Player} {S : M}
    (tr : Transfer E P w a t b s p d f)
    (st : Strat E P w b s S)
    (win : ∀ x, Branch E w b S x → Outcome P (Hits E u x))
    (pull : ∀ x y, Play E w b s x → Play E w a t y → Projects E s p x y →
      (Hits E u x ↔ ∃ z, E z A ∧ Trace E t y z)) :
    Win E P w a t A := by
  obtain ⟨⟨dom,gr,hdom⟩,run,_⟩ := tr
  obtain ⟨V,hV⟩ := (gr.1.2 S ((hdom S).mpr st)).exists
  obtain ⟨sv,_,lift⟩ := run S V hV
  refine ⟨V,sv,fun y hy => ?_⟩
  obtain ⟨x,hx,xy⟩ := lift y ((satPlay w a V y id).mpr hy)
  have eq := pull x y (playLarger (stratIff.mp st).2.1 ((satPlay w b S x id).mp hx))
    (playLarger (stratIff.mp sv).2.1 hy) xy
  rw [← eq]
  exact win x hx

/-- The tower must only decide the root on branches projecting to a legal play.
The fresh block at the end pays for the last open game. -/
def RootCover : Prop :=
  ∀ (M : Type) [Nonempty M] (E : M → M → Prop), SetTheory.models E WeakTheory.base →
    ∀ w a t D C L, Omega E w → Sat E (WeakTheory.pruned w a t) id →
    WeakGrafting.Supply E w t → Code E w t D C L →
    ∃ b s p d f g u q r, Cover E w a t b s p d f g ∧
      setIncl E u s ∧ Block E q r ∧ setIncl E s q ∧
      ∀ x y z, Play E w b s x → Play E w a t y → Projects E s p x y →
        Trace E t y z → (Hits E u x ↔ Accept E D C L z)

def Body (E : M → M → Prop) (w a t B : M) :=
  ∀ z, E z B ↔ ∃ y, Play E w a t y ∧ Trace E t y z

theorem satBody (w a t B : α) (v : α → M) :
    Sat E (body w a t B) v ↔ Body E (v w) (v a) (v t) (v B) := by
  simp only [Body,body,path,satExact,satEx,satAnd,satPlay,satTrace,Option.elim]

theorem satSettings (w a t : α) (v : α → M) :
    Sat E (settings w a t) v ↔ (Omega E (v w) ∧
      Sat E (WeakTheory.pruned (v w) (v a) (v t)) id) ∧ WeakGrafting.Supply E (v w) (v t) := by
  simp only [settings,satAnd,satOmega,WeakGrafting.satSupply,WeakTheory.pruned,
    satTree,satBex,Core.empty,satAll,satNeg,satMem,satBall,satStep,Option.elim,id]

theorem solveCode (build : RootCover) (H : Weak E) (hw : Omega E w)
    (pr' : Sat E (WeakTheory.pruned w a t) id) (supply : WeakGrafting.Supply E w t)
    (body' : Body E w a t B) (cd : WeakGrafting.Coded E w t B A) :
    Win E .I w a t A ∨ Win E .II w a t A := by
  obtain ⟨D,C,L,code',rep⟩ := cd
  obtain ⟨b,s,p,d,f,g,u,q,r,cov,us,block,sq,ok⟩ :=
    build M E H w a t D C L hw pr' supply code'
  have pull : ∀ x y, Play E w b s x → Play E w a t y → Projects E s p x y →
      (Hits E u x ↔ ∃ z, E z A ∧ Trace E t y z) := by
    intro x y hx hy proj
    constructor
    · intro hit
      obtain ⟨z,hz⟩ := traceExists H t y
      exact ⟨z,(rep z).mpr ⟨(body' z).mpr ⟨y,hy,hz⟩,(ok x y z hx hy proj hz).mp hit⟩,hz⟩
    rintro ⟨z,za,hz⟩
    exact (ok x y z hx hy proj hz).mpr ((rep z).mp za).2
  obtain ⟨P,S,_,st,win⟩ := clopen M E H w b s u q r block sq
    ((satOmega w id).mpr hw) cov.1 us
  cases P with
  | I => exact .inl (transferWin cov.2.2.2.2.1 st win pull)
  | II => exact .inr (transferWin cov.2.2.2.2.2 st win pull)

theorem fromRoot (build : RootCover) : Expected.result := by
  apply (SetProof.consequence.{0} _ _).mpr
  intro M ne E H
  have paths' := (SetProof.consequence.{0} _ _).mp paths M E H
  have codes := (SetProof.consequence.{0} _ _).mp borelCodes M E H
  simp only [pathsSentence,codesSentence,sentence,satAll,satImp,satAnd,satEx,
    satSettings,satBody,satCoded,WeakTheory.determined,satOr,satWin,Option.elim] at paths' codes ⊢
  intro w a t game
  refine ⟨(paths' w a t game).1,fun B hb A bor => ?_⟩
  exact solveCode build H game.1.1 game.1.2 game.2 hb ((codes w a t B ⟨game,hb⟩).2 A bor)


open private satEval satEq satIff from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.WeakRanks
open WeakDictionary (Earlier satEarlier)
open WeakLimits (Schedule)
local notation "G" => graphValue

/-- Clean the dictionary relation so that even its raw pairs are on the domain.
The edge direction is from parent to child. -/
theorem scheduleCode (H : Weak E) (hw : Omega E w) {D C L : M}
    (hc : Code E w t D C L) :
    ∃ l K m e, WO E D l ∧ Schedule E w D K m ∧
      Sat E (WeakTheory.evenLevels w e) id ∧ (∀ i n, G E m i n → E n e) ∧
      ∀ i, E i D → ∀ j, E j D → Step E i j → G E l i j := by
  have dic := (SetProof.consequence.{0} _ _).mp dictionaryOrder M E H
  simp only [dictionarySentence,syntaxTree,dictionary,WeakCodes.wellOrder,Core.empty,
    satAll,satImp,satAnd,satOmega,satTree,satBex,satEx,satNeg,satPlay,satBall,
    satIff,satEval,WeakDictionary.satEarlier,satOr,satEq,satMem,satSub,Option.elim] at dic
  obtain ⟨cnt,r,hr,lin,minim⟩ := dic w D ⟨hw,hc.1.1.1⟩
  have cnt' : Sat E (countable w D) id := by
    simp only [countable,satEx,WeakGrafting.satInj,Option.elim,id] at cnt ⊢
    exact cnt
  obtain ⟨K,hK⟩ := WeakLimits.assign M E w D cnt'
  obtain ⟨g,m,gr,val,sch,ag⟩ := WeakLimits.twiceSchedule H hw hK
  obtain ⟨e,ev,he⟩ := WeakLimits.evenRange H hw gr val
  obtain ⟨l,rel,eq⟩ := Simulation.table H (Core.eval (some (some (0 : Fin 1))) (some none) none)
    ![r] D D (G E r) (fun _ _ => satEval ..)
  have ends {i j} (ij : G E l i j) : E i D ∧ E j D := by
    obtain ⟨z,hz,pair⟩ := ij
    obtain ⟨x,hx,y,hy,q⟩ := rel z hz
    obtain ⟨rfl,rfl⟩ := pairCoords pair q
    exact ⟨hx,hy⟩
  refine ⟨l,K,m,e,⟨rel,?_,?_,?_,?_⟩,sch,ev,?_,?_⟩
  · intro i hi ii
    rcases (hr i hi i hi).mp ((eq i hi i hi).mp ii) with bad|lt
    · exact bad.2 rfl
    obtain ⟨j,_,x,_,y,_,ix,iy,xy,_⟩ := lt
    obtain ⟨n,_,seq,_⟩ := hc.1.1.1.1.1 i hi
    obtain rfl := WeakDictionary.uniqueVal seq ix iy
    exact noCycle H x x xy xy
  · intro i hi j hj
    rw [eq i hi j hj,eq j hj i hi,← or_assoc]
    exact (lin i hi j hj).1
  · intro i j k ij jk
    obtain ⟨hi,hj⟩ := ends ij
    have hk := (ends jk).2
    exact (eq i hi k hk).mpr ((lin i hi j hj).2 k hk
      ⟨(eq i hi j hj).mp ij,(eq j hj k hk).mp jk⟩)
  · rintro s sub ⟨x,xs⟩
    obtain ⟨i,hi,least⟩ := minim s ⟨sub,fun empty => empty x xs⟩
    exact ⟨i,hi,fun j hj ij => least j hj ((eq i (sub i hi) j (sub j hj)).mp ij)⟩
  · intro i n im
    obtain ⟨k,_,ik⟩ := hK.2.1 i ((sch.2.1.1.1 i).mpr ⟨n,im⟩)
    exact he k n (ag i k n ik im)
  · rintro i hi j hj ⟨sub,n,dn,k,dk,succ⟩
    refine (eq i hi j hj).mpr ((hr i hi j hj).mpr (.inl ⟨sub,?_⟩))
    rintro rfl
    obtain rfl := Token.domEq H dn dk
    have nn := (succ n).mpr (.inr rfl)
    exact noCycle H n n nn nn

/-- The remaining construction, with a prepared schedule. The open test
must read the empty node of every evaluation carried by a projection. -/
def ScheduledCover : Prop :=
  ∀ (M : Type) [Nonempty M] (E : M → M → Prop), SetTheory.models E WeakTheory.base →
    ∀ w a t D C L l K m e z, Omega E w → Sat E (WeakTheory.pruned w a t) id →
    WeakGrafting.Supply E w t → Code E w t D C L →
    WO E D l → Schedule E w D K m → Sat E (WeakTheory.evenLevels w e) id →
    (∀ i n, G E m i n → E n e) →
    (∀ i, E i D → ∀ j, E j D → Step E i j → G E l i j) →
    E z D → WeakRanks.Empty E z →
    ∃ b s p d f g u q r, Cover E w a t b s p d f g ∧
      setIncl E u s ∧ Block E q r ∧ setIncl E s q ∧
      ∀ x y v h, Play E w b s x → Play E w a t y → Projects E s p x y →
        Trace E t y v → WeakGrafting.Eval E D C L v h → (Hits E u x ↔ E z h)

theorem finish (tower : ScheduledCover) : Expected.result := by
  apply fromRoot
  intro M ne E H w a t D C L hw pr supply hc
  obtain ⟨l,K,m,e,ord,sch,ev,even,edges⟩ := scheduleCode H hw hc
  obtain ⟨z,zd,ez⟩ := hc.1.1.1.1.2
  obtain ⟨b,s,p,d,f,g,u,q,r,cov,us,bl,sq,readout⟩ :=
    tower M E H w a t D C L l K m e z hw pr supply hc ord sch ev even edges zd ez
  refine ⟨b,s,p,d,f,g,u,q,r,cov,us,bl,sq,?_⟩
  intro x y v hx hy proj tr
  have law : WeakGrafting.Law E := (WeakGrafting.satLaw default).mp
    ((SetProof.consequence.{0} _ _).mp evaluation M E H)
  obtain ⟨h,evh,uniq⟩ := law w t D C L v ⟨hw,hc⟩
  rw [readout x y v h hx hy proj tr evh]
  refine ⟨fun zh => ⟨h,evh,z,zh,ez⟩,?_⟩
  rintro ⟨k,evk,j,jk,ej⟩
  exact WeakGrafting.emptyEq H ej ez ▸ uniq k evk ▸ jk

section ChoiceRecursion
variable {n : ℕ}
local notation "Q" k:max => Form (Option (Option (Option (Fin k))))
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "u1" x:max => some x
local notation "u3" x:max => some (some (some x))
local notation "u4" x:max => some (some (some (some x)))

def leastRule (q : Q n) : Q (n+2) :=
  ruleForm q (fun j => u3 j.succ.succ) v2 v1 v0 ⊓
    Core.ball (u3 0) ((ruleForm q (fun j => u4 j.succ.succ) v3 v2 v0).imp
      (Core.eval (u4 1) v1 v0).not)

def params (b o : M) (v : Fin n → M) : Fin (n+2) → M := Fin.cons b (Fin.cons o v)

theorem leastIff (q : Q n) (v : Fin n → M) (b o i g y : M) :
    Rule E (leastRule q) (params b o v) i g y ↔
      Rule E q v i g y ∧ ∀ x, E x b → Rule E q v i g x → ¬ G E o y x := by
  change Sat E (leastRule q) (fun z => z.elim y (fun a => a.elim g
    (fun j => j.elim i (params b o v)))) ↔ _
  simp only [leastRule,satAnd,satRule,satBall,satImp,satNeg,satEval,
    Function.comp_def,Option.elim,params,Fin.cons_succ,Fin.cons_zero]
  rfl

/-- For a nondeterministic step, require only existence over valid pasts.
The parameter ordering the reservoir need not belong to the reservoir. -/
theorem chooseRun (H : Weak E) {h l o : M} (order : WO E h l) (wo : WO E b o)
    (q : Q n) (v : Fin n → M)
    (locality : ∀ i, E i h → ∀ c g, Initial E h l b c g → ∀ c' g', Initial E h l b c' g' →
      Past E l i g g' → ∀ y, Rule E q v i g y ↔ Rule E q v i g' y)
    (step : ∀ i, E i h → ∀ c g, Initial E h l b c g → Valid E (Rule E q v) g →
      (∀ j, E j c ↔ G E l i j) → ∃ y, E y b ∧ Rule E q v i g y) :
    ∃ g, Initial E h l b h g ∧ Valid E (Rule E q v) g := by
  have forget (g) (ok : Valid E (Rule E (leastRule q) (params b o v)) g) :
      Valid E (Rule E q v) g := fun i y iy => ((leastIff ..).mp (ok i y iy)).1
  suffices RecHyp E h l b (leastRule q) (params b o v) by
    obtain ⟨g,hg,ok⟩ := recursion M E H h l b order (leastRule q) (params b o v)
      this.same this.step
    exact ⟨g,hg,forget g ok⟩
  refine ⟨H,order,?_,?_⟩
  · intro i ih c g ig d f jf past y
    simp only [leastIff,locality i ih c g ig d f jf past]
  intro i ih c g ig valid pred
  obtain ⟨y,yb,hy⟩ := step i ih c g ig (forget g valid) pred
  obtain ⟨s,hs⟩ := subsetWeak H
    (ruleForm q (fun j => u1 j.succ.succ) (u1 0) (u1 1) v0) (params i g v) b
    (Rule E q v i g) (by
      intro x
      simp only [satRule,Function.comp_def,Option.elim,params,Fin.cons_succ,Fin.cons_zero]
      rfl)
  obtain ⟨x,xs,minimal⟩ := wo.2.2.2.2 s (fun z hz => ((hs z).mp hz).1)
    ⟨y,(hs y).mpr ⟨yb,hy⟩⟩
  obtain ⟨xb,hx⟩ := (hs x).mp xs
  refine ⟨x,⟨xb,(leastIff ..).mpr ⟨hx,fun z zb hz => minimal z ((hs z).mpr ⟨zb,hz⟩)⟩⟩,?_⟩
  rintro z ⟨zb,hz⟩
  obtain ⟨rz,mz⟩ := (leastIff ..).mp hz
  rcases wo.2.2.1 z zb x xb with eq|zx|xz
  · exact eq
  · exact (mz x xb hx zx).elim
  · exact (minimal z ((hs z).mpr ⟨zb,rz⟩) xz).elim
end ChoiceRecursion

open WeakLimits (Quiet Commutes Fixed same)
open WeakStageTests (Correct)
open WeakComposites (Composite)
open JointFoundations.FND02.Core (kuratowski)
open private satGraph satK from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.WeakRanks
set_option linter.unusedSectionVars false
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "v5" => some (some (some (some (some none))))
local notation "u1" x:max => some x
local notation "u2" x:max => some (some x)
local notation "u3" x:max => some (some (some x))
local notation "u4" x:max => some (some (some (some x)))
local notation "u5" x:max => some (some (some (some (some x))))
local notation "u6" x:max => some (some (some (some (some (some x)))))

/-- Parameters of the internal recursion. B is the graph of block endpoints.
V bounds the individual fields of a stored record. -/
structure Env (α : Type) where
  w : α
  a : α
  t : α
  D : α
  C : α
  L : α
  l : α
  m : α
  z : α
  B : α
  V : α

/-- The tree before treating a syntax node, its projection to the original
tree, and the three rows of maps to strictly earlier stages. -/
structure Frame (α : Type) where
  a : α
  t : α
  p : α
  P : α
  F : α
  U : α

def Env.map {β : Type} (X : Env α) (v : α → β) : Env β :=
  ⟨v X.w,v X.a,v X.t,v X.D,v X.C,v X.L,v X.l,v X.m,v X.z,v X.B,v X.V⟩
def Frame.map {β : Type} (x : Frame α) (v : α → β) : Frame β :=
  ⟨v x.a,v x.t,v x.p,v x.P,v x.F,v x.U⟩

variable {X : Env M} {x y : Frame M} {i j k l c h z Y V q R K S : M}

def Packed (E : M → M → Prop) (x : Frame M) (y : M) :=
  ∃ m n o p, kuratowski E x.a x.t m ∧ kuratowski E x.p x.P n ∧
    kuratowski E x.F x.U o ∧ kuratowski E m n p ∧ kuratowski E p o y

def Fits (E : M → M → Prop) (x : Frame M) (V : M) :=
  E x.a V ∧ E x.t V ∧ E x.p V ∧ E x.P V ∧ E x.F V ∧ E x.U V

theorem packedUnique (px : Packed E x Y) (py : Packed E y Y) : x = y := by
  obtain ⟨m,n,o,p,am,pn,fo,mn,po⟩ := px
  obtain ⟨m',n',o',p',am',pn',fo',mn',po'⟩ := py
  obtain ⟨rfl,rfl⟩ := pairCoords po po'
  obtain ⟨rfl,rfl⟩ := pairCoords mn mn'
  have e := pairCoords am am'
  have f := pairCoords pn pn'
  have g := pairCoords fo fo'
  cases x; cases y
  simp only [Frame.mk.injEq]
  exact ⟨e.1,e.2,f.1,f.2,g.1,g.2⟩

theorem pack (H : Weak E) (bl : Block E V R) (fits : Fits E x V) :
    ∃ Y, E Y R ∧ Packed E x Y := by
  obtain ⟨m,am,_⟩ := pairWeak H x.a x.t
  obtain ⟨n,pn,_⟩ := pairWeak H x.p x.P
  obtain ⟨o,fo,_⟩ := pairWeak H x.F x.U
  obtain ⟨p,mn,_⟩ := pairWeak H m n
  obtain ⟨y,po,_⟩ := pairWeak H p o
  obtain ⟨a,A,B⟩ := advance H bl
  obtain ⟨b,C,D⟩ := advance H B
  obtain ⟨c,F,G'⟩ := advance H D
  obtain ⟨d,J,K'⟩ := advance H G'
  obtain ⟨e,L,N⟩ := advance H K'
  obtain ⟨f,O,P⟩ := advance H N
  obtain ⟨ha,ht,hp,hP,hF,hU⟩ := fits
  exact ⟨y,baseIncl P _ (L.pair O (F.pair J (A.pair C ha ht am) (A.pair C hp hP pn) mn)
    (J.up _ (F.up _ (A.pair C hF hU fo))) po),m,n,o,p,am,pn,fo,mn,po⟩

def Ready (E : M → M → Prop) (X : Env M) (x : Frame M) (j : M) (pos : Bool) :=
  ∃ u, setIncl E u x.t ∧ Correct E pos X.w X.a X.t X.D X.C X.L x.a x.t x.p j u

def Base (E : M → M → Prop) (X : Env M) (i : M) (x : Frame M) :=
  Fits E x X.V ∧
  (∃ r, G E X.B i r ∧ setIncl E x.a r ∧ setIncl E x.t r) ∧
  (∃ f g, Cover E X.w X.a X.t x.a x.t x.p X.z f g) ∧
  (∃ h, (∀ j, E j h ↔ G E X.l i j) ∧ graphOn E x.P h ∧ graphOn E x.F h ∧ graphOn E x.U h) ∧
  ∀ j, G E X.l i j → Ready E X x j true ∧ Ready E X x j false

def Tri (E : M → M → Prop) (l j A B p : M) :=
  ∀ k, G E l j k → ∀ u v, G E A k u → G E B k v → Commutes E p u v

def Maps (E : M → M → Prop) (x : Frame M) (j p f g : M) :=
  G E x.P j p ∧ G E x.F j f ∧ G E x.U j g

def Edge (E : M → M → Prop) (X : Env M) (i j : M) (x y : Frame M) (p f g : M) :=
  Cover E X.w y.a y.t x.a x.t p X.z f g ∧
  (∀ n, E n X.w → Quiet E X.l X.m n j i → Fixed E n x.t y.t p f g) ∧
  Commutes E p y.p x.p ∧ Tri E X.l j y.P x.P p ∧ Tri E X.l j y.F x.F f ∧ Tri E X.l j y.U x.U g

def Link (E : M → M → Prop) (X : Env M) (i j : M) (x y : Frame M) :=
  ∃ p f g, Maps E x j p f g ∧ Edge E X i j x y p f g

def AtFrame (E : M → M → Prop) (g j : M) (y : Frame M) :=
  ∃ Y, G E g j Y ∧ Packed E y Y

def Good (E : M → M → Prop) (X : Env M) (i g : M) (x : Frame M) :=
  Base E X i x ∧ ∀ j, G E X.l i j → ∀ y, AtFrame E g j y → Link E X i j x y

def StepOK (E : M → M → Prop) (X : Env M) (i g Y : M) :=
  ∃ x, Packed E x Y ∧ Good E X i g x


section Syntax
def packedForm (x : Frame α) (y : α) : Form α :=
  Core.exist (Core.exist (Core.exist (Core.exist
    (Core.pair (u4 x.a) (u4 x.t) v3 ⊓ Core.pair (u4 x.p) (u4 x.P) v2 ⊓
    Core.pair (u4 x.F) (u4 x.U) v1 ⊓ Core.pair v3 v2 v0 ⊓ Core.pair v0 v1 (u4 y)))))

def fitsForm (x : Frame α) (V : α) : Form α :=
  Core.mem x.a V ⊓ Core.mem x.t V ⊓ Core.mem x.p V ⊓
    Core.mem x.P V ⊓ Core.mem x.F V ⊓ Core.mem x.U V

def readyForm (X : Env α) (x : Frame α) (j : α) (pos : Bool) : Form α :=
  Core.exist (Core.subset v0 (u1 x.t) ⊓ WeakStageTests.correctForm pos
    (u1 X.w) (u1 X.a) (u1 X.t) (u1 X.D) (u1 X.C) (u1 X.L)
    (u1 x.a) (u1 x.t) (u1 x.p) (u1 j) v0)

def baseForm (X : Env α) (i : α) (x : Frame α) : Form α :=
  fitsForm x X.V ⊓
  Core.exist (Core.eval (u1 X.B) (u1 i) v0 ⊓ Core.subset (u1 x.a) v0 ⊓ Core.subset (u1 x.t) v0) ⊓
  Core.exist (Core.exist (WeakComposites.coverForm (u2 X.w) (u2 X.a) (u2 X.t)
    (u2 x.a) (u2 x.t) (u2 x.p) (u2 X.z) v1 v0)) ⊓
  Core.exist (Core.univ ((Core.mem v0 v1).iff (Core.eval (u2 X.l) (u2 i) v0)) ⊓
    Core.functionGraph (u1 x.P) v0 ⊓ Core.functionGraph (u1 x.F) v0 ⊓ Core.functionGraph (u1 x.U) v0) ⊓
  Core.univ ((Core.eval (u1 X.l) (u1 i) v0).imp
    (readyForm (X.map some) (x.map some) v0 true ⊓ readyForm (X.map some) (x.map some) v0 false))

def triForm (l j A B p : α) : Form α :=
  Core.univ ((Core.eval (u1 l) (u1 j) v0).imp (Core.univ (Core.univ
    ((Core.eval (u3 A) v2 v1).imp ((Core.eval (u3 B) v2 v0).imp
      (WeakComposites.commutesForm (u3 p) v1 v0))))))

def quietForm (l D n j i : α) : Form α :=
  Core.univ (Core.univ ((Core.eval (u2 D) v1 v0).imp ((Core.mem v0 (u2 n)).imp
    ((Core.eq v1 (u2 j) ⊔ Core.eval (u2 l) v1 (u2 j)).imp (Core.eval (u2 l) (u2 i) v1).not))))

def edgeForm (X : Env α) (i j : α) (x y : Frame α) (p f g : α) : Form α :=
  WeakComposites.coverForm X.w y.a y.t x.a x.t p X.z f g ⊓
  Core.ball X.w ((quietForm (u1 X.l) (u1 X.m) v0 (u1 j) (u1 i)).imp
    (WeakComposites.fixedForm v0 (u1 x.t) (u1 y.t) (u1 p) (u1 f) (u1 g))) ⊓
  WeakComposites.commutesForm p y.p x.p ⊓ triForm X.l j y.P x.P p ⊓
  triForm X.l j y.F x.F f ⊓ triForm X.l j y.U x.U g

def linkForm (X : Env α) (i j : α) (x y : Frame α) : Form α :=
  Core.exist (Core.exist (Core.exist (
    (Core.eval (u3 x.P) (u3 j) v2 ⊓ Core.eval (u3 x.F) (u3 j) v1 ⊓ Core.eval (u3 x.U) (u3 j) v0) ⊓
    edgeForm (X.map (fun a => u3 a)) (u3 i) (u3 j) (x.map (fun a => u3 a))
      (y.map (fun a => u3 a)) v2 v1 v0)))

theorem coverSat (w a t b s p d f g : α) (v : α → M) :
    Sat E (WeakComposites.coverForm w a t b s p d f g) v ↔
    Cover E (v w) (v a) (v t) (v b) (v s) (v p) (v d) (v f) (v g) :=
  WeakComposites.satCover .. 
theorem fixedSat (m s t p f g : α) (v : α → M) :
    Sat E (WeakComposites.fixedForm m s t p f g) v ↔
    Fixed E (v m) (v s) (v t) (v p) (v f) (v g) :=
  WeakComposites.satFixed ..

theorem satPacked (x : Frame α) (y : α) (v : α → M) :
    Sat E (packedForm x y) v ↔ Packed E (x.map v) (v y) := by
  simp only [packedForm,Packed,and_assoc,satEx,satAnd,satK,Option.elim,Frame.map]

theorem satReady (X : Env α) (x : Frame α) (j : α) (pos : Bool) (v : α → M) :
    Sat E (readyForm X x j pos) v ↔ Ready E (X.map v) (x.map v) (v j) pos := by
  simp only [readyForm,Ready,satEx,satAnd,satSub,WeakStageTests.satCorrect,Option.elim,Env.map,Frame.map]

theorem satBase (X : Env α) (i : α) (x : Frame α) (v : α → M) :
    Sat E (baseForm X i x) v ↔ Base E (X.map v) (v i) (x.map v) := by
  simp only [baseForm,Base,and_assoc,fitsForm,Fits,satAnd,satEx,satAll,satIff,satGraph,satImp,satEval,
    satSub,satMem,coverSat,satReady,Option.elim,Env.map,Frame.map]

theorem satTri (l j A B p : α) (v : α → M) :
    Sat E (triForm l j A B p) v ↔ Tri E (v l) (v j) (v A) (v B) (v p) := by
  simp only [triForm,Tri,satAll,satImp,satEval,WeakComposites.satCommutes,Option.elim]

theorem satQuiet (l D n j i : α) (v : α → M) :
    Sat E (quietForm l D n j i) v ↔ Quiet E (v l) (v D) (v n) (v j) (v i) := by
  simp only [quietForm,Quiet,satAll,satImp,satEval,satMem,satEq,satOr,satNeg,Option.elim]

theorem satEdge (X : Env α) (i j : α) (x y : Frame α) (p f g : α) (v : α → M) :
    Sat E (edgeForm X i j x y p f g) v ↔
    Edge E (X.map v) (v i) (v j) (x.map v) (y.map v) (v p) (v f) (v g) := by
  simp only [edgeForm,Edge,and_assoc,satAnd,satBall,satImp,satQuiet,coverSat,
    fixedSat,WeakComposites.satCommutes,satTri,Env.map,Frame.map,Option.elim]

theorem satLink (X : Env α) (i j : α) (x y : Frame α) (v : α → M) :
    Sat E (linkForm X i j x y) v ↔ Link E (X.map v) (v i) (v j) (x.map v) (y.map v) := by
  simp only [linkForm,Link,and_assoc,Maps,satEx,satAnd,satEval,satEdge,Option.elim,Env.map,Frame.map]


abbrev Six (α : Type) := Option (Option (Option (Option (Option (Option α)))))
def vars : Frame (Six α) := ⟨v5,v4,v3,v2,v1,v0⟩
def allSix (p : Form (Six α)) := Core.univ (Core.univ (Core.univ (Core.univ (Core.univ (Core.univ p)))))
def exSix (p : Form (Six α)) := Core.exist (Core.exist (Core.exist (Core.exist (Core.exist (Core.exist p)))))

def atForm (g j : α) (y : Frame α) :=
  Core.exist (Core.eval (u1 g) (u1 j) v0 ⊓ packedForm (y.map some) v0)

def earlierForm (X : Env α) (i g j : α) (x : Frame α) :=
  allSix ((atForm (u6 g) (u6 j) vars).imp
    (linkForm (X.map (fun a => u6 a)) (u6 i) (u6 j) (x.map (fun a => u6 a)) vars))

def goodForm (X : Env α) (i g : α) (x : Frame α) :=
  baseForm X i x ⊓ Core.univ ((Core.eval (u1 X.l) (u1 i) v0).imp
    (earlierForm (X.map some) (u1 i) (u1 g) v0 (x.map some)))

def stepForm (X : Env α) (i g Y : α) :=
  exSix (packedForm vars (u6 Y) ⊓ goodForm (X.map (fun a => u6 a)) (u6 i) (u6 g) vars)

theorem allFrame (P : Frame M → Prop) :
    (∀ x, P x) ↔ ∀ a t p f g u, P ⟨a,t,p,f,g,u⟩ :=
  ⟨fun h _ _ _ _ _ _ => h _,by rintro h ⟨a,t,p,f,g,u⟩; exact h a t p f g u⟩

theorem exFrame (P : Frame M → Prop) :
    (∃ x, P x) ↔ ∃ a t p f g u, P ⟨a,t,p,f,g,u⟩ := by
  constructor
  · rintro ⟨⟨a,t,p,f,g,u⟩,h⟩
    exact ⟨a,t,p,f,g,u,h⟩
  rintro ⟨a,t,p,f,g,u,h⟩
  exact ⟨_,h⟩

theorem satAt (g j : α) (y : Frame α) (v : α → M) :
    Sat E (atForm g j y) v ↔ AtFrame E (v g) (v j) (y.map v) := by
  simp only [atForm,AtFrame,satEx,satAnd,satEval,satPacked,Option.elim,Frame.map]

theorem satEarlierFrame (X : Env α) (i g j : α) (x : Frame α) (v : α → M) :
    Sat E (earlierForm X i g j x) v ↔
      ∀ y, AtFrame E (v g) (v j) y → Link E (X.map v) (v i) (v j) (x.map v) y := by
  rw [allFrame]
  simp only [earlierForm,allSix,satAll,satImp,satAt,satLink,vars,Option.elim,Frame.map,Env.map]

theorem satGood (X : Env α) (i g : α) (x : Frame α) (v : α → M) :
    Sat E (goodForm X i g x) v ↔ Good E (X.map v) (v i) (v g) (x.map v) := by
  simp only [goodForm,Good,satBase,satAnd,satAll,satEval,satImp,satEarlierFrame,
    Option.elim,Frame.map,Env.map]

theorem satStepOK (X : Env α) (i g Y : α) (v : α → M) :
    Sat E (stepForm X i g Y) v ↔ StepOK E (X.map v) (v i) (v g) (v Y) := by
  rw [StepOK,exFrame]
  simp only [stepForm,exSix,satEx,satAnd,satPacked,satGood,vars,Option.elim,Frame.map,Env.map]

def rule : Form (Option (Option (Option (Fin 11)))) :=
  stepForm ⟨u3 0,u3 1,u3 2,u3 3,u3 4,u3 5,u3 6,u3 7,u3 8,u3 9,u3 10⟩ v2 v1 v0

def args (X : Env M) := ![X.w,X.a,X.t,X.D,X.C,X.L,X.l,X.m,X.z,X.B,X.V]

theorem ruleIff (X : Env M) (i g Y : M) :
    Rule E rule (args X) i g Y ↔ StepOK E X i g Y := by
  unfold Rule rule
  rw [satStepOK]
  rfl
end Syntax


/-- q contains the alphabets and nodes, b contains individual maps,
V contains rows, R contains packed records. -/
structure World (E : M → M → Prop) (X : Env M) (K A q b R S : M) : Prop where
  model : Weak E
  nat : Omega E X.w
  pr : Sat E (WeakTheory.pruned X.w X.a X.t) id
  code : Code E X.w X.t X.D X.C X.L
  ord : WO E X.D X.l
  schedule : Schedule E X.w X.D K X.m
  even : ∃ e, Sat E (WeakTheory.evenLevels X.w e) id ∧ ∀ i n, G E X.m i n → E n e
  child : ∀ i, E i X.D → ∀ j, E j X.D → Step E i j → G E X.l i j
  root : E X.z X.D
  empty : WeakRanks.Empty E X.z
  res : WeakReservoir.Reservoir E X.w X.t X.D X.l A X.B q b R S
  bv : setIncl E b X.V
  rows : ∀ h f, setIncl E h X.D → Rel E h b f → E f X.V
  vr : Block E X.V R

structure History (E : M → M → Prop) (X : Env M) (i c g : M) : Prop where
  index : E i X.D
  gr : graphOn E g c
  dom : ∀ j, E j c ↔ G E X.l i j
  valid : Valid E (StepOK E X) g

theorem History.get (hist : History E X i c g) (ij : G E X.l i j) :
    ∃ y, AtFrame E g j y ∧ Good E X j g y := by
  obtain ⟨Y,jY⟩ := (hist.gr.1.1 j).mp ((hist.dom j).mpr ij)
  obtain ⟨y,py,gy⟩ := hist.valid j Y jY
  exact ⟨y,⟨Y,jY,py⟩,gy⟩

theorem History.good (hist : History E X i c g) (hy : AtFrame E g j y) :
    Good E X j g y := by
  obtain ⟨Y,jY,py⟩ := hy
  obtain ⟨y',py',gy'⟩ := hist.valid j Y jY
  exact packedUnique py' py ▸ gy'

theorem atUnique (gr : graphOn E g c) (hx : AtFrame E g j x) (hy : AtFrame E g j y) :
    x = y := by
  obtain ⟨Y,jY,py⟩ := hx
  obtain ⟨Z,jZ,pz⟩ := hy
  obtain rfl := same gr jY jZ
  exact packedUnique py pz

theorem mapsUnique {p' f' g' : M} (gp : graphOn E x.P c) (gf : graphOn E x.F c)
    (gu : graphOn E x.U c) (m : Maps E x j p f g) (m' : Maps E x j p' f' g') :
    p = p' ∧ f = f' ∧ g = g' :=
  ⟨same gp m.1 m'.1,same gf m.2.1 m'.2.1,same gu m.2.2 m'.2.2⟩

theorem Good.edge {p f u : M} (good : Good E X i g x) (ij : G E X.l i j)
    (atY : AtFrame E g j y) (m : Maps E x j p f u) : Edge E X i j x y p f u := by
  obtain ⟨_,_,gp,gf,gu⟩ := good.1.2.2.2.1
  obtain ⟨_,_,_,m',edge⟩ := good.2 j ij y atY
  obtain ⟨rfl,rfl,rfl⟩ := mapsUnique gp gf gu m m'
  exact edge

theorem stepLocal (past : Past E X.l i g f) :
    StepOK E X i g Y ↔ StepOK E X i f Y := by
  have eq (j) (ij : G E X.l i j) (y) : AtFrame E g j y ↔ AtFrame E f j y :=
    exists_congr fun Z => and_congr (past j ij Z) Iff.rfl
  exact exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => forall_congr' fun j => forall_congr' fun ij =>
      forall_congr' fun y => imp_congr_left (eq j ij y)

theorem mapBound (H : Weak E) (bl : Block E q b) (td : setIncl E t q)
    (sd : setIncl E s q) (cv : Cover E w a t d s p z f g) :
    E p b ∧ E f b ∧ E g b := by
  refine ⟨smallRel bl sd td ?_,transferBound H bl td sd cv.2.2.2.2.1,
    transferBound H bl td sd cv.2.2.2.2.2⟩
  intro v vp
  obtain ⟨x,xs,y,xy⟩ := cv.2.2.1.2 v vp
  exact ⟨x,xs,y,(cv.2.2.2.1 x y ⟨v,vp,xy⟩).1,xy⟩

theorem relOf {r : M} (gr : graphOn E f c)
    (val : ∀ j, E j c → ∃ u, G E f j u ∧ E u r) : Rel E c r f := by
  intro z hz
  obtain ⟨j,hj,u,k⟩ := gr.2 z hz
  obtain ⟨v,jv,vr⟩ := val j hj
  obtain rfl := same gr (show G E f j u from ⟨z,hz,k⟩) jv
  exact ⟨j,hj,u,vr,k⟩

namespace World
variable (W : World E X K A q b R S)
include W

theorem levels (hi : E i X.D) :
    ∃ d r, G E A i d ∧ G E X.B i r ∧ setIncl E X.t d ∧ setIncl E X.w d ∧
      setIncl E X.D d ∧ Block E d r ∧ setIncl E r q ∧
      ∀ j s, G E X.l i j → G E X.B j s → setIncl E s d := by
  obtain ⟨d,id'⟩ := (W.res.starts.1.1 i).mp hi
  obtain ⟨r,ir⟩ := (W.res.ends.1.1 i).mp hi
  exact ⟨d,r,id',ir,W.res.levels i d r id' ir⟩

theorem global : setIncl E X.t q ∧ setIncl E X.w q ∧ setIncl E X.D q := by
  obtain ⟨_,_,_,_,td,wd,Dd,bl,rq,_⟩ := W.levels W.root
  have dq := subTrans (baseIncl bl) rq
  exact ⟨subTrans td dq,subTrans wd dq,subTrans Dd dq⟩

theorem small (hi : E i X.D) (ok : Base E X i x) : setIncl E x.a q ∧ setIncl E x.t q := by
  obtain ⟨d,id'⟩ := (W.res.starts.1.1 i).mp hi
  obtain ⟨r,ir,ar,tr⟩ := ok.2.1
  have rq := (W.res.levels i d r id' ir).2.2.2.2.1
  exact ⟨subTrans ar rq,subTrans tr rq⟩


theorem assemble (hist : History E X i c g) (ir : G E X.B i r)
    (ar : setIncl E x.a r) (tr : setIncl E x.t r)
    (cv : ∃ f u, Cover E X.w X.a X.t x.a x.t x.p X.z f u)
    (gp : graphOn E x.P c) (gf : graphOn E x.F c) (gu : graphOn E x.U c)
    (tests : ∀ j, G E X.l i j → Ready E X x j true ∧ Ready E X x j false)
    (links : ∀ j, G E X.l i j → ∀ y, AtFrame E g j y → Link E X i j x y) :
    Good E X i g x := by
  obtain ⟨d,id'⟩ := (W.res.starts.1.1 i).mp hist.index
  have rq := (W.res.levels i d r id' ir).2.2.2.2.1
  have bl := W.res.spare.1
  have tq := subTrans tr rq
  have cd : setIncl E c X.D := fun j jc => (endpoints W.ord ((hist.dom j).mp jc)).2
  have vals (j) (jc : E j c) :
      ∃ p f u, Maps E x j p f u ∧ E p b ∧ E f b ∧ E u b := by
    have ij := (hist.dom j).mp jc
    obtain ⟨y,ay,gy⟩ := hist.get ij
    obtain ⟨p,f,u,m,e⟩ := links j ij y ay
    exact ⟨p,f,u,m,mapBound W.model bl (W.small (cd j jc) gy.1).2 tq e.1⟩
  refine ⟨⟨⟨W.bv _ (smallSubset bl (subTrans ar rq)),W.bv _ (smallSubset bl tq),?_,
    W.rows c _ cd (relOf gp ?_),W.rows c _ cd (relOf gf ?_),W.rows c _ cd (relOf gu ?_)⟩,
    ⟨r,ir,ar,tr⟩,cv,⟨c,hist.dom,gp,gf,gu⟩,tests⟩,links⟩
  · obtain ⟨_,_,cover⟩ := cv
    exact W.bv _ (mapBound W.model bl W.global.1 tq cover).1
  · intro j jc
    obtain ⟨p,_,_,m,hp,_⟩ := vals j jc
    exact ⟨p,m.1,hp⟩
  · intro j jc
    obtain ⟨_,f,_,m,_,hf,_⟩ := vals j jc
    exact ⟨f,m.2.1,hf⟩
  · intro j jc
    obtain ⟨_,_,u,m,_,_,hu⟩ := vals j jc
    exact ⟨u,m.2.2,hu⟩

theorem gather (hi : E i X.D) (ok : Base E X i x) {J : M}
    (kids : ∀ j, E j J ↔ E j X.D ∧ Child E i j) (pos : Bool) :
    ∃ Y, WeakStageTests.Tests E pos X.w X.a X.t X.D X.C X.L x.a x.t x.p J Y := by
  let R' := fun j u => setIncl E u x.t ∧ Correct E pos X.w X.a X.t X.D X.C X.L x.a x.t x.p j u
  obtain ⟨Y,gr,sel⟩ := selectRows W.model
    (Core.subset v0 (u2 (8 : Fin 9)) ⊓ WeakStageTests.correctForm pos
      (u2 0) (u2 1) (u2 2) (u2 3) (u2 4) (u2 5) (u2 6) (u2 8) (u2 7) v1 v0)
    ![X.w,X.a,X.t,X.D,X.C,X.L,x.a,x.p,x.t] J b R'
    (by intro j u; rw [satAnd,satSub,WeakStageTests.satCorrect]; rfl) (by
      intro j jJ
      obtain ⟨jd,ij⟩ := (kids j).mp jJ
      have ready := ok.2.2.2.2 j (W.child i hi j jd ((satStep i j id).mp ij))
      have get : Ready E X x j pos := by cases pos; exact ready.2; exact ready.1
      obtain ⟨u,ut,cu⟩ := get
      exact ⟨u,smallSubset W.res.spare.1 (subTrans ut (W.small hi ok).2),ut,cu⟩)
  refine ⟨Y,gr,?_⟩
  intro j u ju
  obtain ⟨v,_,jv,rv⟩ := sel j ((gr.1.1 j).mpr ⟨u,ju⟩)
  exact same gr jv ju ▸ rv

theorem test (hi : E i X.D) (ok : Base E X i x) : Ready E X x i true := by
  obtain ⟨J,hJ⟩ := subsetWeak W.model (WeakTheory.step (u1 (0 : Fin 1)) v0)
    ![i] X.D (Child E i) (fun _ => satChild ..)
  obtain ⟨Y,yes⟩ := W.gather hi ok hJ true
  obtain ⟨N,no⟩ := W.gather hi ok hJ false
  obtain ⟨f,g,cv⟩ := ok.2.2.1
  exact WeakStageTests.stage M E W.model X.w X.a X.t X.D X.C X.L i x.a x.t x.p X.z f g J Y N
    ((satOmega X.w id).mpr W.nat) W.pr ((WeakGrafting.satCode X.w X.t X.D X.C X.L id).mpr W.code)
    hi cv hJ yes no

theorem pull {pos : Bool} (old : Base E X j y)
    (cv : Cover E X.w X.a X.t x.a x.t x.p X.z f g)
    {m f' g' : M} (edge : Cover E X.w y.a y.t x.a x.t p m f' g')
    (co : Commutes E p y.p x.p) (ready : Ready E X y k pos) :
    Ready E X x k pos := by
  obtain ⟨u,ut,cu⟩ := ready
  obtain ⟨v,pv⟩ := WeakStageTests.makePull W.model x.t p u
  refine ⟨v,fun i iv => ((pv i).mp iv).1,?_⟩
  intro X' Y' V' h bx hy pr tr ev
  obtain ⟨f₀,g₀,base⟩ := old.2.2.1
  have hw := (satOmega X.w id).mpr W.nat
  obtain ⟨w',bw,pw⟩ := (WeakComposites.project M E W.model _ _ _ _ _ _ _ _ _ hw base.1 edge X' bx).exists
  obtain ⟨y',by',py⟩ := (WeakComposites.project M E W.model _ _ _ _ _ _ _ _ _ hw W.pr base w' bw).exists
  obtain rfl := (WeakComposites.project M E W.model _ _ _ _ _ _ _ _ _ hw W.pr cv X' bx).unique
    ⟨hy,pr⟩ ⟨by',WeakComposites.projectsTrans edge co pw py⟩
  exact (WeakStageTests.pullHits W.model W.nat ((satPruned ..).mp base.1).1 edge ut pv bx bw pw).trans
    (cu w' Y' V' h bw hy py tr ev)
end World


theorem reduceTransfer {m n : M} {P : Player} (tfr : Transfer E P w a t b s p m f)
    (nm : setIncl E n m) : Transfer E P w a t b s p n f := by
  refine ⟨tfr.1,?_,tfr.2.2⟩
  intro x y xy
  obtain ⟨st,ag,pr⟩ := tfr.2.1 x y xy
  exact ⟨st,WeakLimits.agreeDown ag nm,pr⟩

theorem reduceCover {m n : M} (cv : Cover E w a t b s p m f g)
    (nm : setIncl E n m) : Cover E w a t b s p n f g := by
  refine ⟨cv.1,WeakLimits.agreeDown cv.2.1 nm,cv.2.2.1,?_,
    reduceTransfer cv.2.2.2.2.1 nm,reduceTransfer cv.2.2.2.2.2 nm⟩
  intro x y xy
  obtain ⟨yt,fix,dom,pre⟩ := cv.2.2.2.1 x y xy
  exact ⟨yt,fun dep => fix (Simulation.lower dep nm),dom,pre⟩

theorem fixedOf {m : M} (cv : Cover E w a t b s p m f g) : Fixed E m s t p f g :=
  ⟨cv.2.1,fun x y xy => (cv.2.2.2.1 x y xy).2.1,
    fun x y xy => (cv.2.2.2.2.1.2.1 x y xy).2.1,
    fun x y xy => (cv.2.2.2.2.2.2.1 x y xy).2.1⟩

theorem compUnique {m n : M} (H : Weak E) (c : Composite E p f m) (d : Composite E p f n) :
    m = n := subEq H (WeakComposites.compositeSub H c d) (WeakComposites.compositeSub H d c)

/-- Extend one row by the last map and its composites with the old row. -/
def After (E : M → M → Prop) (l j c p P Q : M) :=
  graphOn E Q c ∧ G E Q j p ∧ ∀ k, G E l j k → ∀ u, G E P k u →
    ∃ v, G E Q k v ∧ Composite E p u v

theorem afterRow {P : M} (H : Weak E) (jc : E j c) (jj : ¬ G E l j j)
    (split : ∀ k, E k c → k = j ∨ G E l j k) (prev : ∀ k, G E l j k → E k c)
    (old : graphOn E P h) (pb : E p b)
    (total : ∀ k, G E l j k → ∃ u v, G E P k u ∧ E v b ∧ Composite E p u v) :
    ∃ Q, After E l j c p P Q := by
  let T := fun k v => (k = j ∧ v = p) ∨
    G E l j k ∧ ∃ u, G E P k u ∧ Composite E p u v
  obtain ⟨Q,gr,sel⟩ := selectRows H
    ((Core.eq v1 (u2 (0 : Fin 4)) ⊓ Core.eq v0 (u2 1)) ⊔
      (Core.eval (u2 2) (u2 0) v1 ⊓ Core.exist (Core.eval (u3 3) v2 v0 ⊓
        WeakComposites.compositeForm (u3 1) v0 v1)))
    ![j,p,l,P] c b T (by
      intro k v
      simp only [satOr,satAnd,satEx,satEq,satEval,WeakComposites.satComposite,Option.elim]
      rfl) (by
      intro k kc
      rcases split k kc with rfl|jk
      · exact ⟨p,pb,.inl ⟨rfl,rfl⟩⟩
      obtain ⟨u,v,ku,vb,cp⟩ := total k jk
      exact ⟨v,vb,.inr ⟨jk,u,ku,cp⟩⟩)
  refine ⟨Q,gr,?_,?_⟩
  · obtain ⟨v,_,jv,tv⟩ := sel j jc
    rcases tv with ⟨_,rfl⟩|bad
    · exact jv
    exact (jj bad.1).elim
  intro k jk u ku
  obtain ⟨v,_,kv,tv⟩ := sel k (prev k jk)
  rcases tv with ⟨rfl,_⟩|⟨_,u',ku',cv⟩
  · exact (jj jk).elim
  obtain rfl := same old ku ku'
  exact ⟨v,kv,cv⟩

theorem After.tri {P Q : M} (a : After E l j c p P Q) : Tri E l j P Q p := by
  intro k jk u v ku kv
  obtain ⟨v',kv',cv⟩ := a.2.2 k jk u ku
  obtain rfl := same a.1 kv kv'
  exact cv.2.1

theorem After.inheritTri {P Q T u v : M} (a : After E l j c p P Q)
    (trans : ∀ x y z, G E l x y → G E l y z → G E l x z)
    (jk : G E l j k) (gr : graphOn E P h) (dom : ∀ n, G E l j n → E n h)
    (old : Tri E l k T P u) (cp : Composite E p u v) : Tri E l k T Q v := by
  intro n kn r s nr ns x y z xy yz
  have jn := trans _ _ _ jk kn
  obtain ⟨t,nt⟩ := (gr.1.1 n).mp (dom n jn)
  obtain ⟨w,xw,wy⟩ := cp.2.2 x y xy
  exact a.tri n jn t s nt ns x w z xw (old n kn r t nr nt w y z wy yz)

theorem directTrans {p' p₀ p₁ p₂ : M}
    (co : Commutes E p p₀ p₁) (co' : Commutes E u p₁ p₂)
    (cp : Composite E u p p') : Commutes E p' p₀ p₂ := by
  intro x y z xy yz
  obtain ⟨v,xv,vy⟩ := cp.2.2 x y xy
  exact co' x v z xv (co v y z vy yz)


namespace World
variable (W : World E X K A q b R S)
include W

theorem first (hist : History E X i c g) (noneBefore : ∀ j, ¬ E j c) :
    ∃ x, Good E X i g x := by
  obtain ⟨d,r,_,ir,td,wd,_,bl,_,_⟩ := W.levels hist.index
  obtain ⟨s,p,f,u,_,cov,_⟩ := tokens M E W.model X.w X.a X.t X.t d r X.z bl td wd
    ((satOmega X.w id).mpr W.nat) W.pr (subRefl _) W.empty
  obtain ⟨e,be,_,seq⟩ := stringsBound W.model bl wd td
  have sr : setIncl E s r := by
    intro v vs
    obtain ⟨n,nw,fv,_⟩ := ((satPruned ..).mp cov.1).1 v vs
    exact baseIncl be _ (seq n (natFacts W.model W.nat n nw).2 v fv)
  refine ⟨⟨X.t,s,p,g,g,g⟩,W.assemble hist ir (subTrans td (baseIncl bl)) sr
    ⟨f,u,cov⟩ hist.gr hist.gr hist.gr ?_ ?_⟩
  · exact fun j ij => (noneBefore j ((hist.dom j).mpr ij)).elim
  · exact fun j ij => (noneBefore j ((hist.dom j).mpr ij)).elim

theorem depthFixed {m n f u : M} (ij : G E X.l i j) (jm : G E X.m j m)
    (cov : Cover E X.w a t d s p m f u) (nw : E n X.w) (quiet : Quiet E X.l X.m n j i) :
    Fixed E n s t p f u := by
  obtain ⟨k,_,jk⟩ := W.schedule.1.2.1 j (endpoints W.ord ij).2
  have mw := (W.schedule.2.2 j k m jk jm).1
  have nf := natFacts W.model W.nat
  apply fixedOf (reduceCover cov (n := n) ?_)
  rcases ordCompare W.model (nf n nw).1 (nf m mw).1 with rfl|nm|mn
  · exact subRefl _
  · exact (nf m mw).1.1 n nm
  exact (quiet j m jm mn (.inl rfl) ij).elim

theorem extendRows {m f u P₀ : M} (hist : History E X i c g)
    (jc : E j c) (last : ∀ k, E k c → k = j ∨ G E X.l j k)
    (ay : AtFrame E g j y) (jm : G E X.m j m)
    (sq : setIncl E s q) (cv : Cover E X.w y.a y.t a s p m f u)
    (co : Commutes E p y.p P₀) :
    ∃ P F U, graphOn E P c ∧ graphOn E F c ∧ graphOn E U c ∧
      ∀ k, G E X.l i k → ∀ v, AtFrame E g k v → Link E X i k ⟨a,s,P₀,P,F,U⟩ v := by
  have ij := (hist.dom j).mp jc
  have gy := hist.good ay
  have yt := (W.small (endpoints W.ord ij).2 gy.1).2
  have tr := W.ord.2.2.2.1
  have jj := W.ord.2.1 j (endpoints W.ord ij).2
  have prev (k) (jk : G E X.l j k) := (hist.dom k).mpr (tr _ _ _ ij jk)
  obtain ⟨h,dom,gP,gF,gU⟩ := gy.1.2.2.2.1
  have bl := W.res.spare.1
  obtain ⟨pb,fb,ub⟩ := mapBound W.model bl yt sq cv
  have all (k) (jk : G E X.l j k) :
      ∃ v w z P F U, Maps E y k v w z ∧ E P b ∧ E F b ∧ E U b ∧
        Composite E p v P ∧ Composite E f w F ∧ Composite E u z U := by
    obtain ⟨t,atT,gt⟩ := hist.get (tr _ _ _ ij jk)
    obtain ⟨v,w,z,ms,edge⟩ := gy.2 k jk t atT
    obtain ⟨P,F,U,cp,cf,cu,cov,_⟩ :=
      WeakComposites.compose M E W.model _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cv edge.1 W.empty
    obtain ⟨hp,hf,hu⟩ := mapBound W.model bl (W.small (endpoints W.ord jk).2 gt.1).2 sq cov
    exact ⟨v,w,z,P,F,U,ms,hp,hf,hu,cp,cf,cu⟩
  obtain ⟨P,hP⟩ := afterRow W.model jc jj last prev gP pb (by
    intro k jk
    obtain ⟨v,_,_,l,_,_,ms,lm,_,_,cp,_⟩ := all k jk
    exact ⟨v,l,ms.1,lm,cp⟩)
  obtain ⟨F,hF⟩ := afterRow W.model jc jj last prev gF fb (by
    intro k jk
    obtain ⟨_,v,_,_,l,_,ms,_,lm,_,_,cf,_⟩ := all k jk
    exact ⟨v,l,ms.2.1,lm,cf⟩)
  obtain ⟨U,hU⟩ := afterRow W.model jc jj last prev gU ub (by
    intro k jk
    obtain ⟨_,_,v,_,_,l,ms,_,_,lm,_,_,cu⟩ := all k jk
    exact ⟨v,l,ms.2.2,lm,cu⟩)
  refine ⟨P,F,U,hP.1,hF.1,hU.1,?_⟩
  intro k ik v av
  rcases last k ((hist.dom k).mpr ik) with rfl|jk
  · obtain rfl := atUnique hist.gr ay av
    exact ⟨p,f,u,⟨hP.2.1,hF.2.1,hU.2.1⟩,reduceCover cv (WeakComposites.zeroSub W.empty _),
      fun _ nw quiet => W.depthFixed ij jm cv nw quiet,co,hP.tri,hF.tri,hU.tri⟩
  obtain ⟨p',f',u',⟨kp,kf,ku⟩,old,fix,co',tp,tf,tu⟩ := gy.2 k jk v av
  obtain ⟨P',kP,cp⟩ := hP.2.2 k jk p' kp
  obtain ⟨F',kF,cf⟩ := hF.2.2 k jk f' kf
  obtain ⟨U',kU,cu⟩ := hU.2.2 k jk u' ku
  obtain ⟨P'',F'',U'',cp',cf',cu',cov,fx,_⟩ :=
    WeakComposites.compose M E W.model _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cv old W.empty
  obtain rfl := compUnique W.model cp cp'
  obtain rfl := compUnique W.model cf cf'
  obtain rfl := compUnique W.model cu cu'
  have dh (n) (jn : G E X.l j n) := (dom n).mpr jn
  refine ⟨P',F',U',⟨kP,kF,kU⟩,cov,?_,directTrans co' co cp,
    hP.inheritTri tr jk gP dh tp cp,hF.inheritTri tr jk gF dh tf cf,hU.inheritTri tr jk gU dh tu cu⟩
  intro n nw quiet
  apply fx n nw (W.depthFixed ij jm cv nw ?_) (fix n nw ?_)
  · intro r d rd dn rj ir
    apply quiet r d rd dn (.inr ?_) ir
    rcases rj with rfl|rj
    · exact jk
    exact tr _ _ _ rj jk
  · exact fun r d rd dn rk jr => quiet r d rd dn rk (tr _ _ _ ij jr)
end World


namespace World
variable (W : World E X K A q b R S)
include W

theorem next (hist : History E X i c g)
    (jc : E j c) (last : ∀ k, E k c → k = j ∨ G E X.l j k) :
    ∃ x, Good E X i g x := by
  obtain ⟨d,r,_,ir,_,wd,_,bl,rq,lower⟩ := W.levels hist.index
  have ij := (hist.dom j).mp jc
  obtain ⟨y,ay,gy⟩ := hist.get ij
  obtain ⟨r',jr,ar,tr⟩ := gy.1.2.1
  have rd := lower j r' ij jr
  have hj := (endpoints W.ord ij).2
  obtain ⟨o,ot,ok⟩ := W.test hj gy.1
  obtain ⟨f₀,g₀,base⟩ := gy.1.2.2.1
  obtain ⟨m,jm⟩ := (W.schedule.2.1.1.1 j).mp hj
  obtain ⟨e,ev,even⟩ := W.even
  have hw := (satOmega X.w id).mpr W.nat
  obtain ⟨a,s,p,f,u,yes,no,cv,dec,_,_,_,_,_,_,_,ar',sr,_⟩ :=
    successor M E W.model X.w y.a y.t o d r m e bl (subTrans ar rd) wd
      (subTrans tr rd) hw base.1 ot ev (even j m jm)
  obtain ⟨P₀,F₀,U₀,cp,_,_,cov,_,project,_⟩ :=
    WeakComposites.compose M E W.model _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cv base W.empty
  obtain ⟨P,F,U,gP,gF,gU,links⟩ := W.extendRows hist jc last ay jm (subTrans sr rq) cv cp.2.1
  let x : Frame M := ⟨a,s,P₀,P,F,U⟩
  refine ⟨x,W.assemble hist ir ar' sr ⟨F₀,U₀,cov⟩ gP gF gU ?_ links⟩
  intro k ik
  rcases last k ((hist.dom k).mpr ik) with rfl|jk
  · have read (v w t h) (bv : Branch E X.w a s v) (bw : Branch E X.w X.a X.t w)
        (pr : Projects E s P₀ v w) (tv : Sat E (traceOf X.t w t) id)
        (evh : Sat E (truth X.D X.C X.L t h) id) :
        (Hits E yes v ↔ E k h) ∧ (Hits E no v ↔ ¬ E k h) := by
      obtain ⟨y',by',pr',py⟩ := (project hw W.pr v w bv bw).mp pr
      obtain ⟨pos,neg⟩ := (dec.2.2 v bv).2 y' by' pr'
      have e : Hits E o y' ↔ E k h := ok y' w t h by' bw py tv evh
      exact ⟨pos.trans e,neg.trans (not_congr e)⟩
    exact ⟨⟨yes,dec.1,fun _ _ _ _ bx by' pr tv th => (read _ _ _ _ bx by' pr tv th).1⟩,
      ⟨no,dec.2.1,fun _ _ _ _ bx by' pr tv th => (read _ _ _ _ bx by' pr tv th).2⟩⟩
  obtain ⟨pos,neg⟩ := gy.1.2.2.2.2 k jk
  exact ⟨W.pull gy.1 cov cv cp.2.1 pos,W.pull gy.1 cov cv cp.2.1 neg⟩
end World


section Restrict
variable {D K' m : M}

theorem cutGraph (H : Weak E) (gr : graphOn E f D) (sub : setIncl E c D)
    (ran : ∀ i v, G E f i v → E v w) :
    ∃ g, graphOn E g c ∧ ∀ i v, G E g i v ↔ E i c ∧ G E f i v := by
  obtain ⟨g,gg,sel⟩ := graphWeak H
    (Core.eval (u2 (0 : Fin 1)) v1 v0) ![f] c w (G E f) (fun _ _ => satEval ..)
    (by
      intro i ic
      obtain ⟨v,iv⟩ := (gr.1.1 i).mp (sub i ic)
      exact ⟨v,⟨ran i v iv,iv⟩,fun _ hu => same gr hu.2 iv⟩)
  refine ⟨g,gg,fun i v => ⟨?_,?_⟩⟩
  · intro iv
    have ic := (gg.1.1 i).mpr ⟨v,iv⟩
    obtain ⟨u,_,iu,fu⟩ := sel i ic
    exact ⟨ic,same gg iu iv ▸ fu⟩
  rintro ⟨ic,fv⟩
  obtain ⟨u,_,iu,fu⟩ := sel i ic
  exact same gr fu fv ▸ iu

theorem cutSchedule (H : Weak E) (sch : Schedule E w D K m) (sub : setIncl E c D) :
    ∃ K' m', Schedule E w c K' m' ∧ ∀ j n, G E m' j n ↔ E j c ∧ G E m j n := by
  obtain ⟨K',gk,kval⟩ := cutGraph H sch.1.1 sub (w := w) (by
    intro i v iv
    obtain ⟨u,uw,iu⟩ := sch.1.2.1 i ((sch.1.1.1.1 i).mpr ⟨v,iv⟩)
    exact same sch.1.1 iu iv ▸ uw)
  obtain ⟨m',gm,mval⟩ := cutGraph H sch.2.1 sub (w := w) (by
    intro i v iv
    obtain ⟨u,_,iu⟩ := sch.1.2.1 i ((sch.2.1.1.1 i).mpr ⟨v,iv⟩)
    exact (sch.2.2 i u v iu iv).1)
  refine ⟨K',m',⟨⟨gk,?_,?_⟩,gm,?_⟩,mval⟩
  · intro i ic
    obtain ⟨k,kw,ik⟩ := sch.1.2.1 i (sub i ic)
    exact ⟨k,kw,(kval i k).mpr ⟨ic,ik⟩⟩
  · exact fun i j k ik jk => sch.1.2.2 i j k ((kval i k).mp ik).2 ((kval j k).mp jk).2
  · exact fun i k d ik im => sch.2.2 i k d ((kval i k).mp ik).2 ((mval i d).mp im).2

theorem cutOrder (H : Weak E) (ord : WO E D l) (sub : setIncl E c D) :
    ∃ o, WO E c o ∧ ∀ i j, G E o i j ↔ E i c ∧ E j c ∧ G E l i j := by
  obtain ⟨o,rel,val⟩ := Simulation.table H (Core.eval (u2 (0 : Fin 1)) v1 v0)
    ![l] c c (G E l) (fun _ _ => satEval ..)
  have iff (i j) : G E o i j ↔ E i c ∧ E j c ∧ G E l i j := by
    constructor
    · intro ij
      obtain ⟨v,vo,p⟩ := ij
      obtain ⟨x,hx,y,hy,p'⟩ := rel v vo
      obtain ⟨rfl,rfl⟩ := pairCoords p p'
      exact ⟨hx,hy,(val _ hx _ hy).mp ⟨v,vo,p⟩⟩
    · exact fun h => (val _ h.1 _ h.2.1).mpr h.2.2
  refine ⟨o,⟨rel,?_,?_,?_,?_⟩,iff⟩
  · exact fun i ic ii => ord.2.1 i (sub i ic) ((iff i i).mp ii).2.2
  · intro i ic j jc
    rw [val i ic j jc,val j jc i ic]
    exact ord.2.2.1 i (sub i ic) j (sub j jc)
  · intro i j k ij jk
    obtain ⟨ic,_,ij⟩ := (iff i j).mp ij
    obtain ⟨_,kc,jk⟩ := (iff j k).mp jk
    exact (iff i k).mpr ⟨ic,kc,ord.2.2.2.1 _ _ _ ij jk⟩
  intro s sc ne
  obtain ⟨i,is',lo⟩ := ord.2.2.2.2 s (subTrans sc sub) ne
  exact ⟨i,is',fun j js ij => lo j js ((iff i j).mp ij).2.2⟩
end Restrict


/-- Extract the internal graphs needed by the limit construction. -/
inductive Column where
  | letters | nodes | projection | first | second

def field (k : Column) (x : Frame α) : α :=
  match k with
  | .letters => x.a
  | .nodes => x.t
  | .projection => x.P
  | .first => x.F
  | .second => x.U

def columnForm (k : Column) (g j v : α) :=
  exSix (atForm (u6 g) (u6 j) vars ⊓ Core.eq (u6 v) (field k vars))

def InColumn (E : M → M → Prop) (k : Column) (g j v : M) :=
  ∃ x, AtFrame E g j x ∧ v = field k x

theorem satColumn (k : Column) (g j u : α) (v : α → M) :
    Sat E (columnForm k g j u) v ↔ InColumn E k (v g) (v j) (v u) := by
  rw [InColumn,exFrame]
  cases k <;> simp only [columnForm,exSix,satEx,satAnd,satAt,satEq,field,vars,Frame.map,Option.elim]

def ColumnOf (E : M → M → Prop) (k : Column) (c g f : M) :=
  graphOn E f c ∧ ∀ j, E j c → ∀ x, AtFrame E g j x → G E f j (field k x)

theorem column (H : Weak E) (hist : History E X i c g) (k : Column) :
    ∃ f, ColumnOf E k c g f := by
  obtain ⟨f,gr,sel⟩ := selectRows H (columnForm k (u2 (0 : Fin 1)) v1 v0)
    ![g] c X.V (InColumn E k g) (fun _ _ => satColumn ..) (by
      intro j jc
      obtain ⟨x,atX,gx⟩ := hist.get ((hist.dom j).mp jc)
      refine ⟨field k x,?_,x,atX,rfl⟩
      obtain ⟨ha,ht,_,hp,hf,hu⟩ := gx.1.1
      cases k <;> assumption)
  refine ⟨f,gr,?_⟩
  intro j jc x atX
  obtain ⟨v,_,jv,y,atY,rfl⟩ := sel j jc
  obtain rfl := atUnique hist.gr atX atY
  exact jv

theorem ColumnOf.eq {col : Column} {j v : M} (colF : ColumnOf E col c g f)
    (jc : E j c) (ay : AtFrame E g j y) (jv : G E f j v) : v = field col y :=
  same colF.1 jv (colF.2 j jc y ay)

theorem ColumnOf.row {col : Column} {j k v : M} (colF : ColumnOf E col c g f)
    (jc : E j c) (ay : AtFrame E g j y) :
    WeakLimits.Row E f j k v ↔ G E (field col y) k v := by
  refine ⟨?_,fun kv => ⟨_,colF.2 j jc y ay,kv⟩⟩
  rintro ⟨z,jz,kz⟩
  exact colF.eq jc ay jz ▸ kz


variable {o m K' T P F U : M}

structure Columns (E : M → M → Prop) (c g A T P F U : M) : Prop where
  alph : ColumnOf E .letters c g A
  trees : ColumnOf E .nodes c g T
  proj : ColumnOf E .projection c g P
  fst : ColumnOf E .first c g F
  snd : ColumnOf E .second c g U

theorem getColumns (H : Weak E) (hist : History E X i c g) :
    ∃ A T P F U, Columns E c g A T P F U := by
  obtain ⟨A,a⟩ := column H hist .letters
  obtain ⟨T,t⟩ := column H hist .nodes
  obtain ⟨P,p⟩ := column H hist .projection
  obtain ⟨F,f⟩ := column H hist .first
  obtain ⟨U,u⟩ := column H hist .second
  exact ⟨A,T,P,F,U,a,t,p,f,u⟩

theorem uniqRow (iff : ∀ u, WeakLimits.Row E V j k u ↔ G E f k u)
    (gr : graphOn E f h) (kh : E k h) : ∃! u, WeakLimits.Row E V j k u := by
  simp only [iff]
  exact gr.1.2 k kh

def Cut (E : M → M → Prop) (X : Env M) (c o m : M) :=
  (∀ i j, G E o i j ↔ E i c ∧ E j c ∧ G E X.l i j) ∧
  ∀ i n, G E m i n ↔ E i c ∧ G E X.m i n

theorem makeTower {A' : M} (ord : WO E X.D X.l) (empty : WeakRanks.Empty E X.z) (hist : History E X i c g)
    (lim : WeakLimits.LimitOrder E c o) (sch : Schedule E X.w c K' m)
    (cut : Cut E X c o m) (cols : Columns E c g A' T P F U)
    (lower : ∀ j r, G E X.l i j → G E X.B j r → setIncl E r d) :
    WeakLimits.Tower E X.w c o K' m d A' T P F U := by
  refine ⟨lim,sch,cols.alph.1,cols.trees.1,?_,?_,?_,?_,?_,?_⟩
  · intro j a t ja jt
    have jc := (cols.alph.1.1.1 j).mpr ⟨a,ja⟩
    have ij := (hist.dom j).mp jc
    obtain ⟨y,ay,gy⟩ := hist.get ij
    obtain ⟨r,jr,ar,tr⟩ := gy.1.2.1
    obtain ⟨f,u,cv⟩ := gy.1.2.2.1
    rw [cols.alph.eq jc ay ja,cols.trees.eq jc ay jt]
    exact ⟨subTrans ar (lower j r ij jr),subTrans tr (lower j r ij jr),cv.1⟩
  · intro k j jk
    obtain ⟨jc,_,jk⟩ := (cut.1 j k).mp jk
    obtain ⟨y,ay,gy⟩ := hist.get ((hist.dom j).mp jc)
    obtain ⟨_,dom,gp,_⟩ := gy.1.2.2.2.1
    exact uniqRow (fun _ => cols.proj.row jc ay) gp ((dom k).mpr jk)
  · intro k j jk
    obtain ⟨jc,_,jk⟩ := (cut.1 j k).mp jk
    obtain ⟨y,ay,gy⟩ := hist.get ((hist.dom j).mp jc)
    obtain ⟨_,dom,_,gf,_⟩ := gy.1.2.2.2.1
    exact uniqRow (fun _ => cols.fst.row jc ay) gf ((dom k).mpr jk)
  · intro k j jk
    obtain ⟨jc,_,jk⟩ := (cut.1 j k).mp jk
    obtain ⟨y,ay,gy⟩ := hist.get ((hist.dom j).mp jc)
    obtain ⟨_,dom,_,_,gu⟩ := gy.1.2.2.2.1
    exact uniqRow (fun _ => cols.snd.row jc ay) gu ((dom k).mpr jk)
  · intro k j a t b s p f u hjk ka kt jb js rp rf ru
    obtain ⟨jc,kc,jk⟩ := (cut.1 j k).mp hjk
    obtain ⟨y,ay,gy⟩ := hist.get ((hist.dom j).mp jc)
    obtain ⟨x,ax,_⟩ := hist.get ((hist.dom k).mp kc)
    have e := gy.edge jk ax (p := p) (f := f) (u := u)
      ⟨(cols.proj.row jc ay).mp rp,(cols.fst.row jc ay).mp rf,(cols.snd.row jc ay).mp ru⟩
    rw [cols.alph.eq kc ax ka,cols.trees.eq kc ax kt,cols.alph.eq jc ay jb,cols.trees.eq jc ay js]
    refine ⟨⟨X.z,empty,e.1⟩,?_⟩
    intro n nw quiet
    apply e.2.1 n nw
    intro v d vd dn vk jv
    have vc := (hist.dom v).mpr (ord.2.2.2.1 _ _ _ ((hist.dom j).mp jc) jv)
    apply quiet v d ((cut.2 v d).mpr ⟨vc,vd⟩) dn _ ((cut.1 j v).mpr ⟨jc,vc,jv⟩)
    exact vk.imp_right fun vk => (cut.1 v k).mpr ⟨vc,kc,vk⟩
  · intro V hv k j n u v f nj jk nu jv nf
    obtain ⟨nc,jc,nj⟩ := (cut.1 n j).mp nj
    have jk := ((cut.1 j k).mp jk).2.2
    obtain ⟨x,ax,gx⟩ := hist.get ((hist.dom n).mp nc)
    obtain ⟨y,ay,_⟩ := hist.get ((hist.dom j).mp jc)
    obtain ⟨p,q,r,ms,_,_,_,tp,tf,tu⟩ := gx.2 j nj y ay
    obtain ⟨_,_,gp,gf,gu⟩ := gx.1.2.2.2.1
    rcases hv with rfl|rfl|rfl
    · obtain rfl := same gp ((cols.proj.row nc ax).mp nu) ms.1
      exact tp k jk v f ((cols.proj.row jc ay).mp jv) ((cols.proj.row nc ax).mp nf)
    · obtain rfl := same gf ((cols.fst.row nc ax).mp nu) ms.2.1
      exact tf k jk v f ((cols.fst.row jc ay).mp jv) ((cols.fst.row nc ax).mp nf)
    · obtain rfl := same gu ((cols.snd.row nc ax).mp nu) ms.2.2
      exact tu k jk v f ((cols.snd.row jc ay).mp jv) ((cols.snd.row nc ax).mp nf)


/-- The limit maps before composing the projection to the original game. -/
def LimitMaps (E : M → M → Prop) (X : Env M) (i c g d s P F U : M) :=
  graphOn E P c ∧ graphOn E F c ∧ graphOn E U c ∧
  ∀ j, G E X.l i j → ∀ y, AtFrame E g j y →
    ∃ p f u, G E P j p ∧ G E F j f ∧ G E U j u ∧
      Cover E X.w y.a y.t d s p X.z f u ∧
      (∀ n, E n X.w → Quiet E X.l X.m n j i → Fixed E n s y.t p f u) ∧
      Tri E X.l j y.P P p ∧ Tri E X.l j y.F F f ∧ Tri E X.l j y.U U u

theorem limitMaps {A' P' F' U' : M} (H : Weak E) (ord : WO E X.D X.l)
    (empty : WeakRanks.Empty E X.z) (hist : History E X i c g)
    (cut : Cut E X c o m) (cols : Columns E c g A' T P' F' U')
    (ext : WeakLimits.Extension E X.w c o m d r A' T P' F' U' s P F U) :
    LimitMaps E X i c g d s P F U := by
  obtain ⟨_,_,gp,gf,gu,covers,comm⟩ := ext
  refine ⟨gp.1,gf.1,gu.1,?_⟩
  intro j ij y ay
  have jc := (hist.dom j).mpr ij
  obtain ⟨p,jp⟩ := (gp.1.1.1 j).mp jc
  obtain ⟨f,jf⟩ := (gf.1.1.1 j).mp jc
  obtain ⟨u,ju⟩ := (gu.1.1.1 j).mp jc
  obtain ⟨⟨z,ez,cv⟩,stable⟩ := covers j _ _ p f u
    (cols.alph.2 j jc y ay) (cols.trees.2 j jc y ay) jp jf ju
  have jk' (k) (jk : G E X.l j k) : G E o j k :=
    (cut.1 j k).mpr ⟨jc,(hist.dom k).mpr (ord.2.2.2.1 _ _ _ ij jk),jk⟩
  refine ⟨p,f,u,jp,jf,ju,WeakGrafting.emptyEq H ez empty ▸ cv,?_,?_,?_,?_⟩
  · intro n nw quiet
    apply stable n nw
    intro k v kv vn
    obtain ⟨kc,kv⟩ := (cut.2 k v).mp kv
    have ik := (hist.dom k).mp kc
    rcases ord.2.2.1 j (endpoints ord ij).2 k (endpoints ord ik).2 with eq|jk|kj
    · exact (quiet k v kv vn (.inl eq.symm) ik).elim
    · exact jk' k jk
    exact (quiet k v kv vn (.inr kj) ik).elim
  · intro k jk v w kv kw
    exact comm P' P (.inl ⟨rfl,rfl⟩) k j p v w (jk' k jk) jp ((cols.proj.row jc ay).mpr kv) kw
  · intro k jk v w kv kw
    exact comm F' F (.inr (.inl ⟨rfl,rfl⟩)) k j f v w (jk' k jk) jf ((cols.fst.row jc ay).mpr kv) kw
  · intro k jk v w kv kw
    exact comm U' U (.inr (.inr ⟨rfl,rfl⟩)) k j u v w (jk' k jk) ju ((cols.snd.row jc ay).mpr kv) kw

/-- A triangle to an earlier tree determines commutation to the bottom
whenever the bottom projection has already been fixed through that tree. -/
theorem viaEarlier {a₁ t₁ p₁ f₁ u₁ p₀ P₀ : M}
    (cv : Cover E w a t d s p z f g)
    (earlier : Cover E w a₁ t₁ a t p₁ z f₁ u₁)
    (base : graphOn E r t) (bottom : graphOn E q t₁)
    (comm : Commutes E p₁ q r) (triangle : Commutes E p p₁ p₀)
    (least : Commutes E p₀ q P₀) : Commutes E p r P₀ := by
  intro x y v xy yv
  obtain ⟨a',ya⟩ := (earlier.2.2.1.1.1 y).mp (cv.2.2.2.1 x y xy).1
  obtain ⟨v',av⟩ := (bottom.1.1 a').mp (earlier.2.2.2.1 y a' ya).1
  obtain rfl := same base yv (comm y a' v' ya av)
  exact least x a' v (triangle x y a' xy ya) av

namespace World
variable (W : World E X K A q b R S)
include W

theorem fromLimitMaps (hist : History E X i c g)
    (ne : ∃ j, E j c) (more : ∀ j, E j c → ∃ k, E k c ∧ G E X.l k j)
    (ir : G E X.B i r) (dr : setIncl E d r) (sr : setIncl E s r)
    (lm : LimitMaps E X i c g d s P F U) : ∃ x, Good E X i g x := by
  have cd : setIncl E c X.D := fun j jc => (endpoints W.ord ((hist.dom j).mp jc)).2
  obtain ⟨j,jc,least⟩ := W.ord.2.2.2.2 c cd ne
  have ij := (hist.dom j).mp jc
  obtain ⟨y,ay,gy⟩ := hist.get ij
  obtain ⟨f₀,g₀,base⟩ := gy.1.2.2.1
  obtain ⟨p,f,u,jp,_,_,cv,_⟩ := lm.2.2.2 j ij y ay
  obtain ⟨P₀,F₀,U₀,cp,_,_,cov,_⟩ :=
    WeakComposites.compose M E W.model _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cv base W.empty
  let x : Frame M := ⟨d,s,P₀,P,F,U⟩
  have links (k) (ik : G E X.l i k) (v) (av : AtFrame E g k v) : Link E X i k x v := by
    obtain ⟨p',f',u',kp,kf,ku,cv',fix,tp,tf,tu⟩ := lm.2.2.2 k ik v av
    refine ⟨p',f',u',⟨kp,kf,ku⟩,cv',fix,?_,tp,tf,tu⟩
    have kc := (hist.dom k).mpr ik
    rcases W.ord.2.2.1 k (cd k kc) j (cd j jc) with rfl|kj|jk
    · obtain rfl := atUnique hist.gr ay av
      obtain rfl := same lm.1 jp kp
      exact cp.2.1
    · have gv := hist.good av
      obtain ⟨_,_,direct⟩ := gv.1.2.2.1
      obtain ⟨a',_,_,ma,ec,_,co,_⟩ := gv.2 j kj y ay
      exact viaEarlier cv' ec direct.2.2.1 base.2.2.1 co (tp j kj a' p ma.1 jp) cp.2.1
    exact (least k kc jk).elim
  refine ⟨x,W.assemble hist ir dr sr ⟨F₀,U₀,cov⟩ lm.1 lm.2.1 lm.2.2.1 ?_ links⟩
  intro k ik
  obtain ⟨v,vc,vk⟩ := more k ((hist.dom k).mpr ik)
  have iv := (hist.dom v).mp vc
  obtain ⟨t,atT,gt⟩ := hist.get iv
  obtain ⟨_,_,_,_,edge,_,co,_⟩ := links v iv t atT
  obtain ⟨pos,neg⟩ := gt.1.2.2.2.2 k vk
  exact ⟨W.pull gt.1 cov edge co pos,W.pull gt.1 cov edge co neg⟩

theorem atLimit (hist : History E X i c g)
    (ne : ∃ j, E j c) (more : ∀ j, E j c → ∃ k, E k c ∧ G E X.l k j) :
    ∃ x, Good E X i g x := by
  obtain ⟨d,r,_,ir,_,wd,Dd,bl,_,lower⟩ := W.levels hist.index
  have cd : setIncl E c X.D := fun j jc => (endpoints W.ord ((hist.dom j).mp jc)).2
  obtain ⟨o,ord,oh⟩ := cutOrder W.model W.ord cd
  obtain ⟨K',m',sch,mh⟩ := cutSchedule W.model W.schedule cd
  have lim : WeakLimits.LimitOrder E c o := by
    refine ⟨ord,ne,?_⟩
    intro j jc
    obtain ⟨k,kc,kj⟩ := more j jc
    exact ⟨k,(oh k j).mpr ⟨kc,jc,kj⟩⟩
  obtain ⟨A',T,P,F,U,cols⟩ := getColumns W.model hist
  have cut : Cut E X c o m' := ⟨oh,mh⟩
  have tower := makeTower W.ord W.empty hist lim sch cut cols lower
  obtain ⟨s,p,f,u,ext⟩ := WeakLimits.limit M E W.model X.w c o K' m' d r A' T P F U
    ((satOmega X.w id).mpr W.nat) bl wd (subTrans cd Dd) tower
  exact W.fromLimitMaps hist ne more ir (baseIncl bl) (subTrans ext.1 (baseIncl bl))
    (limitMaps W.model W.ord W.empty hist cut cols ext)

theorem step (hist : History E X i c g) : ∃ x, Good E X i g x := by
  by_cases ne : ∃ j, E j c
  · by_cases more : ∀ j, E j c → ∃ k, E k c ∧ G E X.l k j
    · exact W.atLimit hist ne more
    push Not at more
    obtain ⟨j,jc,last⟩ := more
    apply W.next hist jc
    intro k kc
    have cd : setIncl E c X.D := fun j jc => (endpoints W.ord ((hist.dom j).mp jc)).2
    rcases W.ord.2.2.1 k (cd k kc) j (cd j jc) with rfl|kj|jk
    · exact .inl rfl
    · exact (last k kc kj).elim
    exact .inr jk
  exact W.first hist fun j jc => ne ⟨j,jc⟩
end World


theorem World.rootFrame (W : World E X K A q b R S) :
    ∃ x, Base E X X.z x := by
  obtain ⟨_,_,o,_,wo,_⟩ := WeakBounds.wellOrder M E W.model R S W.res.spare.2.2
  have loc : ∀ i, E i X.D → ∀ c g, Initial E X.D X.l R c g →
      ∀ c' g', Initial E X.D X.l R c' g' → Past E X.l i g g' →
      ∀ y, Rule E rule (args X) i g y ↔ Rule E rule (args X) i g' y := by
    intro i _ c g _ c' g' _ past y
    rw [ruleIff,ruleIff]
    exact stepLocal past
  have step : ∀ i, E i X.D → ∀ c g, Initial E X.D X.l R c g →
      Valid E (Rule E rule (args X)) g →
      (∀ j, E j c ↔ G E X.l i j) → ∃ y, E y R ∧ Rule E rule (args X) i g y := by
    intro i hi c g ini valid dom
    have hist : History E X i c g :=
      ⟨hi,ini.1,dom,fun j y jy => (ruleIff X j g y).mp (valid j y jy)⟩
    obtain ⟨x,ok⟩ := W.step hist
    obtain ⟨Y,yr,py⟩ := pack W.model W.vr ok.1.1
    exact ⟨Y,yr,(ruleIff ..).mpr ⟨x,py,ok⟩⟩
  obtain ⟨g,ini,valid⟩ := chooseRun W.model W.ord wo rule (args X) loc step
  obtain ⟨Y,jY⟩ := (ini.1.1.1 X.z).mp W.root
  obtain ⟨x,_,good⟩ := (ruleIff ..).mp (valid X.z Y jY)
  exact ⟨x,good.1⟩

theorem truthIff {D C L v h : M} :
    Sat E (truth D C L v h) id ↔ WeakGrafting.Eval E D C L v h := by
  simp only [truth,satAnd,satSub,satBall,satIff,satMem,WeakGrafting.satTest,
    Option.elim,id,WeakGrafting.Eval]

/-- The root itself only needs to be open. The extra successor turning
it clopen is unnecessary for transferring a winning strategy. -/
theorem scheduled : ScheduledCover := by
  intro M ne E H w a t D C L l K m e z hw pr supply hc ord sch ev even child zd ez
  obtain ⟨A,B,q,b,R,S,res⟩ := WeakReservoir.build M E H w t D l K
    ((satOmega w id).mpr hw) ((WeakGrafting.satSupply w t id).mpr supply)
    ((satTree w w D id).mpr hc.1.1.1.1.1) ord sch.1
  obtain ⟨d,ad⟩ := (res.starts.1.1 z).mp zd
  obtain ⟨r,br⟩ := (res.ends.1.1 z).mp zd
  obtain ⟨_,_,Dd,bl,rq,_⟩ := res.levels z d r ad br
  have Db := subTrans Dd (subTrans (baseIncl bl) (subTrans rq (baseIncl res.spare.1)))
  obtain ⟨v₁,l₁,b₁⟩ := advance H res.spare.2.1
  obtain ⟨v₂,l₂,b₂⟩ := advance H b₁
  obtain ⟨V,l₃,vr⟩ := advance H b₂
  let X : Env M := ⟨w,a,t,D,C,L,l,m,z,B,V⟩
  have W : World E X K A q b R S :=
    ⟨H,hw,pr,hc,ord,sch,⟨e,ev,even⟩,child,zd,ez,res,
      subTrans l₁.up (subTrans l₂.up l₃.up),
      fun _ _ hD rel => l₃.pow (relBound l₁ l₂ rel (subTrans hD Db) (subRefl _)),vr⟩
  obtain ⟨x,ok⟩ := W.rootFrame
  obtain ⟨u,ut,correct⟩ := W.test W.root ok
  obtain ⟨f,g,cv⟩ := ok.2.2.1
  refine ⟨x.a,x.t,x.p,z,f,g,u,q,b,cv,ut,res.spare.1,(W.small W.root ok).2,?_⟩
  intro v y t' h bv by' proj tr eval
  exact correct v y t' h ((satPlay w x.a x.t v id).mpr bv) ((satPlay w a t y id).mpr by')
    proj ((satTrace t y t' id).mpr tr) (truthIff.mpr eval)

theorem result : Expected.result := finish scheduled

end PC2D1.FND06.C06_06

