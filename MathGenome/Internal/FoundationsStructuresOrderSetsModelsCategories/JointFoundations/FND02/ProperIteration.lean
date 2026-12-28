import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ProperIteration
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalDecisions
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Iterations
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AmbientSets
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MasterCriteria
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MasterLimit
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MasterSuccessor
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ProperLevels
universe w u
namespace JointFoundations.FND02.ProperIteration
open Core Core.Forcing Core.Names Core.Iterations Core.Omega Core.Atomic
open Specs.JointFoundations.FND02.ProperIteration
open HProof MasterProof
open private AtomicProof.regularity from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicForcing
open private NameProof.checkFacts from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private Mixing.Context.compose from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Mixing
open private TwoStep.Data.ctx from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TwoStep
open private voidEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

variable {A : Type w} [Nonempty A] {E : A → A → Prop} {C : Atomic.Codes}
  {L : Names.Codes} {P R o o' x y p a Q S T F N k θ i j : A}

lemma validOf (z : modelsZF E) (r : Specs.JointFoundations.FND02.Decisions.result E C L)
    (P R) (h : isPreorder E P R) : Core.Mixing.valid E C P R := by
  have c := r.2.1 P R
  have g := AtomicProof.regularity z h C c
  exact ⟨c,g.1,g.2.2⟩

lemma checkEntry (d : TwoStep.Data E C P R) (l : laws E L)
    {u v b : A} (hu : check E L o a u) (hv : check E L o b v) (h : E a b) :
    graphValue E v u o := by
  obtain ⟨z,k,_⟩ := pairExists E d.H u o
  exact ⟨z,((l.2.2.1 o).2 b v hv z).mpr ⟨a,h,u,hu,k⟩,k⟩

lemma checkMember (d : TwoStep.Data E C P R) (l : laws E L)
    (top : greatest E P R o) {u v b : A} (hp : E p P)
    (hu : check E L o a u) (hv : check E L o b v)
    (h : test E C.inclusion P R u v p) {t} (ht : E t a) :
    ∃ s x y r, E s b ∧ check E L o t x ∧ check E L o s y ∧ E r P ∧
      test E C.equal P R x y r := by
  obtain ⟨x,hx,_⟩ := (l.2.2.1 o).1 t
  have m := (d.V.1.2.1 ..).mp h x o (checkEntry d l hx hu ht) p hp (d.refl hp) (top.2 p hp)
  obtain ⟨r,hr,_,y,c,⟨z,hz,k⟩,_,e⟩ := (d.V.1.1 ..).mp m p hp (d.refl hp)
  obtain ⟨s,hs,w,hw,g⟩ := ((l.2.2.1 o).2 b v hv z).mp hz
  obtain ⟨rfl,_⟩ := TwoStep.Data.unique d.H k g
  exact ⟨s,x,y,r,hs,hx,hw,hr,e⟩

lemma checkReflect (wf : WellFounded E) (d : TwoStep.Data E C P R) (l : laws E L)
    (top : greatest E P R o) (a : A) :
    ∀ b u v p, E p P → check E L o a u → check E L o b v →
      test E C.equal P R u v p → a = b := by
  induction a using wf.induction with
  | h a ih =>
    intro b u v p hp hu hv e
    obtain ⟨f,g⟩ := (d.V.1.2.2 _ _ _ hp).mp e
    apply extSet d.H
    intro t
    constructor
    · intro ht
      obtain ⟨s,x,y,r,hs,hx,hy,hr,m⟩ := checkMember d l top hp hu hv f ht
      exact (ih t ht s x y r hr hx hy m).symm ▸ hs
    intro ht
    obtain ⟨s,x,y,r,hs,hx,hy,hr,m⟩ := checkMember d l top hp hv hu g ht
    exact (ih s hs t y x r hr hy hx (d.symEq hr m)) ▸ hs

open FirstOrder FirstOrder.Language
open private memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open Specs.JointFoundations.FND02.SmallNames (regularUncountable)

open JointFoundations.FND02.Codes JointFoundations.FND02.Codes.Grid
lemma regularReal {β : Type} (v : β → A) (i : β) :
    Core.satisfies E (regularUncountable i) v ↔
      (isInitial E (v i) ∧ ∃ o, leastInductive E o ∧ setIncl E o (v i)) ∧
      isCofinality E (v i) (v i) ∧ ∃ o, leastInductive E o ∧ E o (v i) := by
  rw [regularUncountable,sat_inf,(cofinalRealize E v i i).2.2,(sizeRealize E v i i).2.2.2,
    and_assoc,sat_ex]
  let _ := interpret E
  simp only [Core.satisfies,Core.omegaSet,Core.inductiveSet,Core.ball,Core.bex,Core.empty,
    Core.successor,Core.subset,univClause,existClause,Formula.realize_inf,Formula.realize_not,
    Formula.realize_sup,Formula.realize_imp,Formula.realize_iff,memReal,eqReal,Option.elim]
  rfl

/-- Equivalent greatest conditions can give different check names. Their forced equality lets the induction use either convention. -/
lemma changeTop (wf : WellFounded E) (d : TwoStep.Data E C P R) (l : laws E L)
    (t : greatest E P R o) (s : greatest E P R o') (a : A) :
    ∀ x y, check E L o a x → check E L o' a y →
    ∀ p, E p P → test E C.equal P R x y p := by
  induction a using wf.induction with
  | h a ih =>
    intro x y hx hy p hp
    apply (d.V.1.2.2 _ _ _ hp).mpr
    constructor
    · apply (d.V.1.2.1 _ _ _).mpr
      rintro b c ⟨z,hz,hbc⟩ q hq _ _
      obtain ⟨v,hv,w,hw,hwz⟩ := ((l.2.2.1 o).2 a x hx z).mp hz
      obtain ⟨rfl,_⟩ := TwoStep.Data.unique d.H hbc hwz
      obtain ⟨u,hu,_⟩ := (l.2.2.1 o').1 v
      exact (d.V.1.1 _ _ _).mpr fun r hr _ =>
        ⟨r,hr,d.refl hr,u,o',checkEntry d l hu hy hv,s.2 r hr,ih v hv _ _ hw hu r hr⟩
    apply (d.V.1.2.1 _ _ _).mpr
    rintro b c ⟨z,hz,hbc⟩ q hq _ _
    obtain ⟨v,hv,w,hw,hwz⟩ := ((l.2.2.1 o').2 a y hy z).mp hz
    obtain ⟨rfl,_⟩ := TwoStep.Data.unique d.H hbc hwz
    obtain ⟨u,hu,_⟩ := (l.2.2.1 o).1 v
    exact (d.V.1.1 _ _ _).mpr fun r hr _ =>
      ⟨r,hr,d.refl hr,u,o,checkEntry d l hu hx hv,t.2 r hr,d.symEq hr (ih v hv _ _ hu hw r hr)⟩

lemma switchDecision (wf : WellFounded E) (d : TwoStep.Data E C P R) (l : laws E L)
    (t : greatest E P R o) (s : greatest E P R o') (hp : E p P)
    (h : Core.MasterLimit.decides E C L P R o x y p) :
    Specs.JointFoundations.FND02.MasterSuccessor.decides E C L P R o' x p y := by
  obtain ⟨u,hu,e⟩ := h
  obtain ⟨v,hv,_⟩ := (l.2.2.1 o').1 y
  exact ⟨v,hv,Mixing.Context.compose (TwoStep.Data.ctx d) u x v p hp e
    (changeTop wf d l t s y u v hu hv p hp)⟩


open Specs.JointFoundations.FND02.MasterSuccessor
open JointFoundations.FND02.Codes JointFoundations.FND02.Codes.Grid

lemma earlierOf (wf : WellFounded E) (z : modelsZF E) (ac : satisfies E choiceAx default)
    (l : laws E L) (v : ∀ P R, isPreorder E P R → Core.Mixing.valid E C P R)
    (res : Results E C F Q S T) (h : assertion E C L F T N j) :
    Core.MasterLimit.assertion E C L F N j := by
  intro i ni ij P R B o U V D si top sj q x req
  obtain ⟨po,t,ht,rt⟩ := res.pre _ _ _ _ si
  have d : TwoStep.Data E C P R := ⟨z,ac,po,v _ _ po⟩
  have rq : request E C L N i P R t U q x := by
    refine ⟨req.1,req.2.1,?_⟩
    intro b hb bq
    obtain ⟨c,hc,cb,p,y,np,up,dec,r,s⟩ := req.2.2 b hb bq
    exact ⟨c,hc,cb,p,y,np,up,r,s,switchDecision wf d l top ht hc dec⟩
  obtain ⟨r,m,rq',den⟩ := h i P R B t U V D q x ni ij si sj ht rt rq
  refine ⟨r,m,rq',?_⟩
  intro b hb br
  obtain ⟨c,hc,cb,y,p,cy,np,up,s,dec⟩ := den b hb br
  obtain ⟨f,g,pr,_,rg,_⟩ := res.project _ _ _ _ _ _ _ _ si sj ij
  have hy := (pr.onto y).mpr ⟨c,(rg c y).mpr ⟨hc,cy⟩⟩
  exact ⟨c,hc,cb,p,y,np,up,cy,switchDecision wf d l ht top hy dec,s⟩

lemma diagonal (z : modelsZF E) (sys : System E C true a Q S T F)
    (empty : voidSet E j) : assertion E C L F T N j := by
  intro i P R B o U V D q t _ ij si sj _ _ req
  rcases ij with e|rfl
  · exact (empty _ e).elim
  obtain ⟨rfl,rfl,rfl⟩ := Iterations.stageUnique z sys si sj
  have self (x) (h : E x P) : isRestriction E x i x :=
    Iterations.Verification.restrictBy z ((sys.carrier _ _ _ _ si x).mp h).1
      ((sys.carrier _ _ _ _ si x).mp h).1 (fun _ e => e) (fun _ _ _ => Iff.rfl)
  refine ⟨q,req.1,self _ req.1.1,?_⟩
  intro b hb bq
  obtain ⟨c,hc,cb,x,y,nx,px,r,s,dec⟩ := req.2.2 b hb bq
  have e := (existsRestriction E z x i).unique r (self _ px)
  subst y
  exact ⟨c,hc,cb,c,x,self _ hc,nx,px,s,dec⟩

lemma modelFacts (wf : WellFounded E) (z : modelsZF E) (ac : satisfies E choiceAx default)
    {K : SyntaxPrograms.{w}} (h : Setup E C L K a Q S T F k θ N) :
    (∃ o, leastInductive E o ∧ E o θ ∧ satisfies E (regularCardinal (0 : Fin 1)) ![θ]) ∧
    (∀ x, voidSet E x → E x N) ∧ ∀ x y, E y N → nextSet E x y → E x N := by
  obtain ⟨⟨ini,_⟩,cf,o,ho,lt⟩ := (regularReal ![θ] 0).mp h.high
  have reg : satisfies E (regularCardinal (0 : Fin 1)) ![θ] := (sat_inf ..).mp h.high |>.1
  refine ⟨⟨o,ho,lt,reg⟩,?_⟩
  have D : HProof.Data E θ o := ⟨z,ac,ini,ho,lt,cf⟩
  obtain ⟨_,_,_,b,f,g,hh,nf,hg,el⟩ := h.model
  obtain ⟨u,lu⟩ := level D
  have e : b = u := (levelReal D lu ![θ,b] 0 1 rfl).mp hh
  subst b
  let _ : Nonempty (Part E u) := ⟨⟨o,omegaH D lu⟩⟩
  obtain ⟨up,rf⟩ := reflectModel z ho K f g nf hg el
  constructor
  · intro x hx
    obtain ⟨v,hv,ve⟩ := ho.1.1
    exact voidEq z ve hx ▸ (omegaIn D lu up rf).2 v hv
  intro x y yn xy
  have xu := tr D lu _ (up _ yn) _ ((xy x).mpr (.inr rfl))
  obtain ⟨b,bn,by'⟩ := witness up rf ![y] (Fin.cases yn (fun i => i.elim0))
    (Core.successor none (some 0)) (fun b => nextSet E b y)
    (fun b => (Compiler.sat_succ ..).trans (nextH D lu b _)) xu xy
  have eq : b = x := by
    by_contra ne
    have bx := ((xy b).mp ((by' b).mpr (.inr rfl))).resolve_right ne
    have xb := ((by' x).mp ((xy x).mpr (.inr rfl))).resolve_right (Ne.symm ne)
    exact wf.asymmetric _ _ bx xb
  exact eq ▸ bn

lemma inductionTheorem
    (lim : Specs.JointFoundations.FND02.MasterLimit.ground_type.{w})
    (wf : WellFounded E) (z : modelsZF E) (ac : satisfies E choiceAx default)
    (l : laws E L) (v : ∀ P R, isPreorder E P R → Core.Mixing.valid E C P R)
    (succ : step E C L) : strengthening E C L := by
  intro K a Q S T F k θ N h
  obtain ⟨⟨ω,hw,lt,reg⟩,_,pred⟩ := modelFacts wf z ac h
  obtain ⟨kn,an,sn,tn⟩ := h.params
  obtain ⟨fn,qn,rest⟩ := h.model
  have res := Iterations.verification E z ac C v true a Q S T F h.ord h.data h.sys h.fac
  intro δ
  induction δ using wf.induction with
  | h δ ih =>
    intro dn da
    have down : ∀ b, E b δ → E b a ∨ b = a := by
      intro b bd
      rcases da with e|rfl
      · exact .inl (h.ord.1 _ e _ bd)
      exact .inl bd
    by_cases em : voidSet E δ
    · exact diagonal z h.sys em
    by_cases sc : ∃ b, nextSet E b δ
    · obtain ⟨b,hb⟩ := sc
      have bd := (hb b).mpr (.inr rfl)
      exact succ K a Q S T F k θ N b δ h dn da hb (ih b bd (pred b δ dn hb) (down b bd))
    have ctx : Core.MasterLimit.Context E C a Q S T F N δ :=
      ⟨h.ord,h.data,h.sys,h.fac,⟨an,qn,sn,tn,fn⟩,⟨da,dn,em,sc⟩,
        K,ω,θ,hw,lt,reg,qn,sn,rest⟩
    have earlier : Core.MasterLimit.earlier E C L F N δ :=
      fun b bn bd => earlierOf wf z ac l v res (ih b bd bn (down b bd))
    have endStep := lim E z ac C v L l a Q S T F N δ ctx earlier
    intro i P R B o U V D q t ni ii si sj ht _ req
    have rqt : Core.MasterLimit.start E C L N i P R o U q t := by
      refine ⟨req.1,req.2.1,?_⟩
      intro b hb bq
      obtain ⟨c,hc,cb,x,y,nx,ux,r,s,dec⟩ := req.2.2 b hb bq
      exact ⟨c,hc,cb,x,y,nx,ux,dec,r,s⟩
    obtain ⟨r,m,pref,den⟩ := endStep i ni ii P R B o U V D si ht sj q t rqt
    refine ⟨r,m,pref,?_⟩
    intro b hb br
    obtain ⟨c,hc,cb,x,y,nx,ux,r',dec,s⟩ := den b hb br
    exact ⟨c,hc,cb,y,x,r',nx,ux,s,dec⟩

/-- Apply the exact-prefix assertion to a check name over the trivial first stage. A dense decision supplies a common strengthening. -/
lemma fromZero (wf : WellFounded E) (z : modelsZF E) (ac : satisfies E choiceAx default)
    (l : laws E L) (v : ∀ P R, isPreorder E P R → Core.Mixing.valid E C P R)
    (allStages : strengthening E C L) {K : SyntaxPrograms.{w}}
    (h : Setup E C L K a Q S T F k θ N)
    {U V D : A} (endStage : stage E F a U V D)
    (pu : E p U) (pn : E p N) : ∃ r, master E U V N r ∧ stronger E V r p := by
  obtain ⟨⟨ω,hw,_⟩,zero,_⟩ := modelFacts wf z ac h
  obtain ⟨i,_,hi⟩ := hw.1.1
  have ni := zero i hi
  have ia : E i a ∨ i = a := by
    have oi : isOrdSet E i :=
      ⟨fun x hx => (hi x hx).elim,fun b sub ex => by
        obtain ⟨x,hx⟩ := ex
        exact (hi x (sub x hx)).elim,fun x hx => (hi x hx).elim,
        fun x hx => (hi x hx).elim,fun x hx => (hi x hx).elim⟩
    rcases (ordinalComparison E z i a oi h.ord).1 with e|e|e
    all_goals first | exact .inl e | exact .inr e | exact (hi _ e).elim
  have res := Iterations.verification E z ac C v true a Q S T F h.ord h.data h.sys h.fac
  obtain ⟨P,R,B,si⟩ := h.sys.full i ia
  obtain ⟨po,o,top,ot⟩ := res.pre i P R B si
  have d : TwoStep.Data E C P R := ⟨z,ac,po,v P R po⟩
  have only := res.start i P R B si hi
  have om : master E P R N o := by
    refine ⟨top.1,?_⟩
    intro D _ den _
    have od : E o D := by
      obtain ⟨x,xd,_⟩ := den.2 o top.1
      exact ((only x).mp (den.1 x xd)).trans ((only o).mp top.1).symm ▸ xd
    have on : E o N := ((only o).mp top.1).symm ▸ ni
    obtain ⟨I,hI⟩ := MasterProof.inter z D N
    refine ⟨I,hI,(fun x hx => den.1 x ((hI x).mp hx).1),top.1,?_⟩
    exact fun x hx xo => ⟨o,(hI o).mpr ⟨od,on⟩,x,hx,d.refl hx,xo⟩
  obtain ⟨t,ct,_⟩ := (l.2.2.1 o).1 p
  have req : request E C L N i P R o U o t := by
    refine ⟨om,(l.1 P t).mp (NameProof.checkFacts z l P o P top.1 top.1 p t ct).1,?_⟩
    obtain ⟨f,g,pr,_,rg,_⟩ := res.project _ _ _ _ _ _ _ _ si endStage ia
    obtain ⟨b,hb,_⟩ := pr.res.1.2 p pu
    have bp := (pr.onto b).mpr ⟨p,hb⟩
    have bo := ((only b).mp bp).trans ((only o).mp top.1).symm
    subst b
    exact fun x hx xo => ⟨x,hx,d.refl hx,p,o,pn,pu,((rg p o).mp hb).2,xo,t,ct,d.selfEq hx t⟩
  have na := h.params.2.1
  obtain ⟨r,m,_,den⟩ := allStages K a Q S T F k θ N h a na (.inr rfl)
    i P R B o U V D o t ni ia si endStage top ot req
  have pre := (res.pre _ _ _ _ endStage).1
  obtain ⟨s,hs,sr,b,x,sb,_,_,sx,u,cu,eq⟩ := den r m.1 (pre.2.2.1 r m.1)
  obtain ⟨f,g,pr,_,rg,_⟩ := res.project _ _ _ _ _ _ _ _ si endStage ia
  have bp := (pr.onto b).mpr ⟨s,(rg s b).mpr ⟨hs,sb⟩⟩
  have px := checkReflect wf d l top p x t u b bp ct cu eq
  refine ⟨s,⟨hs,?_⟩,px.symm ▸ sx⟩
  intro D dn dd op
  obtain ⟨I,hI,sub,_,pd⟩ := m.2 D dn dd op
  exact ⟨I,hI,sub,hs,fun y hy ys => pd y hy (pre.2.2.2 y s r hy hs m.1 ys sr)⟩

theorem localTests_conditional : Specs.JointFoundations.FND02.ProperIteration.local_type.{u} :=
  Iterations.localTests

open FirstOrder FirstOrder.Language
open NameProof SyntaxProof DecisionProof ExtensionProof FormulaTruth
open private memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private pairReal nameCode from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private app from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
open private nameAt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingSyntax
open private posReal posF from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalDecisions
open private ambient from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_01
open private ambientChoice from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AmbientSets
open Specs.JointFoundations.FND02.LiftMaster (countableSet elementaryIn memGraph)
variable {α : Type}
set_option maxHeartbeats 400000

lemma countReal (v : α → A) (a : α) :
    Core.satisfies E (countableSet a) v → atMostCountable E (v a) := by
  rw [countableSet,sat_ex]
  rintro ⟨o,h⟩
  rw [sat_inf,sat_ex] at h
  obtain ⟨ho,b,hb⟩ := h
  rw [sat_inf] at hb
  obtain ⟨sub,e⟩ := hb
  obtain ⟨f,hf,ran,inj⟩ := (sizeRealize E _ _ _).1.mp e
  refine ⟨o,?_,f,hf,?_,inj⟩
  · let _ := interpret E
    simp only [Core.satisfies,Core.omegaSet,Core.inductiveSet,Core.ball,Core.bex,Core.empty,
      Core.successor,Core.subset,univClause,existClause,Formula.realize_inf,Formula.realize_not,
      Formula.realize_sup,Formula.realize_imp,Formula.realize_iff,memReal,eqReal,Option.elim] at ho
    exact ho
  intro x n g
  rw [Core.subset,Core.ball,sat_all] at sub
  exact (sat_imp ..).mp (sub n) ((ran n).mpr ⟨x,g⟩)

lemma graphReal (v : α → A) (a g : α) :
    Core.satisfies E (memGraph a g) v ↔ Core.Forcing.membershipGraph E (v a) (v g) := by
  let _ := interpret E
  simp only [Core.satisfies,memGraph,Core.bex,univClause,existClause,Formula.realize_iff,
    Formula.realize_inf,memReal,pairReal,Option.elim,Core.Forcing.membershipGraph,exists_and_left]

lemma modelReal (z : modelsZF E) (ho : leastInductive E o) (K : SyntaxPrograms.{w}) (v : α → A) (a h : α) :
    Core.satisfies E (elementaryIn K.val a h) v →
    ∃ f g, Core.Forcing.membershipGraph E (v a) f ∧
      Core.Forcing.membershipGraph E (v h) g ∧
      Core.satisfies E (Core.Truth.elementary K.val (0 : Fin 4) 1 2 3) ![v a,f,v h,g] := by
  rw [elementaryIn,sat_ex]
  rintro ⟨f,hf⟩
  rw [sat_inf,graphReal,sat_ex] at hf
  obtain ⟨nf,g,hg⟩ := hf
  rw [sat_inf,graphReal] at hg
  refine ⟨f,g,nf,hg.1,?_⟩
  obtain ⟨_,el⟩ := hg
  obtain ⟨M,l,r,_⟩ := K.property E z o ho
  have c : Core.Truth.Context M K.val := ⟨z,ho,l,r⟩
  unfold Core.Truth.elementary Core.Truth.inclusion at el ⊢
  rw [sat_inf,Core.Truth.subSpec,Core.Truth.withOmega c] at el ⊢
  refine ⟨el.1,?_⟩
  exact (Core.Truth.agreementSpec c false _ _ _ _ _ _ _ _ _ rfl rfl el.1).mpr
    ((Core.Truth.agreementSpec c false _ _ _ _ _ _ _ _ _ rfl rfl el.1).mp el.2)

lemma masterReal (v : α → A) (P R N q : α) (m : master E (v P) (v R) (v N) (v q)) :
    Core.satisfies E (masterF P R N q) v := by
  let _ := interpret E
  simp only [Core.satisfies,masterF,denseOpenF,predenseF,Core.subset,Core.ball,Core.bex,
    univClause,existClause,Formula.realize_imp,Formula.realize_inf,memReal,realEval,Option.elim]
  refine ⟨m.1,?_⟩
  rintro D dn ⟨⟨sub,den⟩,op⟩ b bp bq
  obtain ⟨I,hI,_,_,pd⟩ := m.2 D dn ⟨sub,den⟩ ⟨sub,fun x y hx hy => op x hx y hy⟩
  obtain ⟨r,hr,s,hs,sb,sr⟩ := pd b bp bq
  exact ⟨r,((hI r).mp hr).1,((hI r).mp hr).2,s,hs,sb,sr⟩

lemma localImp (form : Specs.JointFoundations.FND02.ProperLevels.formulas_type.{w})
    (K : SyntaxPrograms.{w}) (z : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (v : Fin 3 → A) (t : Core.satisfies E (Specs.JointFoundations.FND02.ProperLevels.testF K.val) v) :
    Core.satisfies E (localProper K.val) v := by
  obtain ⟨reg,_,_,lev⟩ := ((form E K).2 v).mp t
  obtain ⟨⟨ini,_⟩,cf,o,ho,lt⟩ := (regularReal _ _).mp reg
  have D : HProof.Data E (v 2) o := ⟨z,ac,ini,ho,lt,cf⟩
  obtain ⟨H,lh⟩ := level D
  rw [localProper,sat_ex]
  refine ⟨H,(sat_inf ..).mpr ⟨(levelReal D lh (fun i : Option (Fin 3) => i.elim H v) (some 2) none rfl).mpr rfl,?_⟩⟩
  rw [levelTest,sat_all]
  intro N
  rw [sat_imp,sat_inf,sat_inf,sat_inf]
  rintro ⟨⟨⟨ct,el⟩,pn⟩,rn⟩
  obtain ⟨f,g,nf,hg,e⟩ := modelReal z D.ho K _ _ _ el
  have modl : properModel E K (v 0) (v 1) (v 2) N :=
    ⟨pn,rn,countReal _ _ ct,H,f,g,(levelReal D lh ![v 2,H] 0 1 rfl).mpr rfl,nf,hg,e⟩
  rw [Core.ball,sat_all]
  intro p
  rw [sat_imp,sat_imp,lowerMaster,sat_bex]
  intro hp np
  obtain ⟨q,m,r⟩ := lev N modl p hp np
  exact ⟨q,m.1,(sat_inf ..).mpr ⟨masterReal _ _ _ _ _ m,(graphFormulas E _ _ _ _).2.1.mpr r⟩⟩

open Core.ForcingSyntax
open private DecisionProof.code atF atReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalDecisions
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "Inn" M:max => inner Vmem M

def implication (E : A → A → Prop) (C : Atomic.Codes) (φ ψ : TupleForm 3) :=
  ∀ P R o p f g h, isForcing E P R o → E p P →
    isName E P f → isName E P g → isName E P h →
    forces E C P R Set.univ ![f,g,h] (parse φ) Fin.elim0 p →
    forces E C P R Set.univ ![f,g,h] (parse ψ) Fin.elim0 p

lemma impCode (C : Atomic.Codes) (φ ψ : TupleForm 3) :
    ∃ t : TupleForm 7, ∀ {A : Type w} [Nonempty A] (E : A → A → Prop) (v : Fin 7 → A),
      Core.truth E t v ↔ (isForcing E (v 0) (v 1) (v 2) → E (v 3) (v 0) →
        isName E (v 0) (v 4) → isName E (v 0) (v 5) → isName E (v 0) (v 6) →
        Specs.JointFoundations.FND02.Decisions.forced E C φ (v 0) (v 1) (v 4) (v 5) (v 6) (v 3) →
        Specs.JointFoundations.FND02.Decisions.forced E C ψ (v 0) (v 1) (v 4) (v 5) (v 6) (v 3)) := by
  obtain ⟨b,hb⟩ := DecisionProof.code.{w} C φ
  obtain ⟨c,hc⟩ := DecisionProof.code.{w} C ψ
  refine ⟨(posF 0 1 2 ⊓ mem 3 0 ⊓ app nameCode Fin.elim0 0 4 ⊓
    app nameCode Fin.elim0 0 5 ⊓ app nameCode Fin.elim0 0 6 ⊓
    atF b 0 1 3 4 5 6).imp (atF c 0 1 3 4 5 6),?_⟩
  intro A _ E v
  let _ := interpret E
  simp only [Core.truth,Formula.realize_imp,Formula.realize_inf,posReal,memReal,nameAt,
    atReal hb,atReal hc,and_imp]

lemma supportImp (φ : TupleForm 3)
    (sem : ∀ {A : Type (u+1)} [Nonempty A] (E : A → A → Prop), modelsZF E →
      Core.satisfies E choiceAx default → ∀ v, Core.satisfies E φ v) :
    Supported.{u} fun M _ => Core.satisfies (Inn M) choiceAx default →
      ∀ v, Core.satisfies (Inn M) φ v := by
  let s := choiceAx.imp (closeInput (φ.relabel some))
  have real {A : Type (u+1)} [Nonempty A] (E : A → A → Prop) :
      Core.satisfies E s default ↔
      (Core.satisfies E choiceAx default → ∀ v, Core.satisfies E φ v) := by
    unfold s
    rw [sat_imp]
    refine imp_congr Iff.rfl ?_
    refine (closeInputSemantics E (φ.relabel some)).trans ?_
    let _ := interpret E
    simp only [Core.satisfies,Formula.realize_relabel,Function.comp_def,Option.elim]
    simp
  apply weaken (FormulaTruth.sentence s (fun E z => (real E).mpr (sem E z)))
  exact fun M _ _ h => (real _).mp h

/-- Transfer one fixed semantic implication using finite support for the extension axioms and the two forcing tests. -/
lemma forceImp (φ ψ : TupleForm 3)
    (sem : ∀ {A : Type (u+1)} [Nonempty A] (E : A → A → Prop), modelsZF E →
      Core.satisfies E choiceAx default → ∀ v, Core.satisfies E φ v → Core.satisfies E ψ v) :
    ∃ C, (∀ P R : ZFSet.{u}, clauses Vmem C P R) ∧
      implication (A := ZFSet.{u}) Vmem C φ ψ ∧
      ∀ (M : ZFSet.{u}) [Nonempty ↥M], Core.transSet Vmem M → modelsZF (Inn M) →
        Core.satisfies (Inn M) choiceAx default →
        (∀ P R, clauses (Inn M) C P R) ∧ implication (Inn M) C φ ψ := by
  classical
  obtain ⟨C,L,r,base,defs⟩ := ordinalDecisions.{u}
  obtain ⟨f,fc⟩ := defs φ
  obtain ⟨g,gc⟩ := defs ψ
  have ext := Preservation.liftSupport r.1 (supportImp.{u} (φ.imp ψ)
    fun E z ac v => (sat_imp ..).mpr (sem E z ac v))
  have ex : Supported.{u} fun M _ => Specs.JointFoundations.FND02.extensionFacts L M :=
    weaken fc fun _ _ _ h => h.1
  have pres := Preservation.finitePreserves r.1 ex ∅ (by simp)
  have localH : Supported.{u} fun M _ => Countable ↥M → Core.satisfies (Inn M) choiceAx default →
      (∀ P R, clauses (Inn M) C P R) ∧ implication (Inn M) C φ ψ := by
    apply weaken (FormulaTruth.join base (FormulaTruth.join fc
      (FormulaTruth.join gc (FormulaTruth.join ext pres))))
    rintro M _ tr ⟨⟨b,ab⟩,⟨_,s⟩,⟨_,t⟩,e,pr⟩ cnt ac
    refine ⟨b.2.1,?_⟩
    intro P R o p x y z po hp nx ny nz h
    have pos := (ExternalGround.groundPoset M tr P R o).mp po
    have nv : ∀ i, name Vmem L P.val ((![x,y,z] : Fin 3 → ↥M) i).val := by
      intro i
      apply (ab.1 P _).mp
      apply (b.1.1 P _).mpr
      fin_cases i
      · exact nx
      · exact ny
      · exact nz
    apply ((t P R o.val pos ![x,y,z] nv).2.2.2 cnt p hp).mpr
    intro G gen pg
    obtain ⟨W,hw,v,hv,real⟩ := ((s P R o.val pos ![x,y,z] nv).2.2.2 cnt p hp).mp h G gen pg
    let _ : Nonempty ↥W := ⟨v 0⟩
    have aw := (pr.2 P R o.val G pos gen W hw).2 ac
    exact ⟨W,hw,v,hv,(sat_imp ..).mp (e P R o.val G pos gen W hw aw v) real⟩
  obtain ⟨S,sz,s⟩ := localH
  obtain ⟨t,ht⟩ := impCode.{u+1} C φ ψ
  have g' := LocalTest.liftTest.{u} (insert choiceAx S) t (by
    intro M a v
    let _ := a.1
    have H := a.2.2.2.1
    exact (ht (Inn M) v).mpr ((s M a.2.1 (fun σ hs => H σ (Finset.mem_insert_of_mem hs))
      a.2.2.1 (H _ (Finset.mem_insert_self _ _))).2 _ _ _ _ _ _ _))
  have build {A : Type (u+1)} [Nonempty A] (E : A → A → Prop)
      (h : ∀ v, Core.truth E t v) : implication E C φ ψ :=
    fun P R o p x y z => (ht E ![P,R,o,p,x,y,z]).mp (h _)
  have supp {A : Type (u+1)} [Nonempty A] {E : A → A → Prop} (z : modelsZF E)
      (ac : Core.satisfies E choiceAx default) : ∀ σ ∈ insert choiceAx S, Core.truth E σ default := by
    intro σ hσ
    rcases Finset.mem_insert.mp hσ with rfl|hs
    · exact ac
    · exact z σ (sz hs)
  refine ⟨C,r.2.1,build Vmem (g'.2 (fun σ hs => by
    convert supp ambient ambientChoice σ hs using 1)),?_⟩
  intro M _ tr z ac
  obtain ⟨T,tz,b⟩ := base
  exact ⟨(b M tr fun σ h => z σ (tz h)).1.2.1,build (Inn M) (g'.1 M tr (supp z ac))⟩

variable {D : Atomic.Codes}
lemma incAgree (c : clauses E C P R) (d : clauses E D P R)
    (h : ∀ u v, subname E u x → subname E v y → ∀ r, E r P →
      (test E C.equal P R u v r ↔ test E D.equal P R u v r)) :
    test E C.inclusion P R x y p → test E D.inclusion P R x y p := by
  intro g
  apply (d.2.1 ..).mpr
  intro u s us q hq qp qs
  have m := (c.2.1 ..).mp g u s us q hq qp qs
  apply (d.1 ..).mpr
  intro r hr rq
  obtain ⟨b,hb,br,v,t,vt,bt,e⟩ := (c.1 ..).mp m r hr rq
  exact ⟨b,hb,br,v,t,vt,bt,(h u v ⟨s,us⟩ ⟨t,vt⟩ b hb).mp e⟩

omit [Nonempty A] in
lemma childLT (h : subname E x y) : Relation.TransGen E x y := by
  obtain ⟨_,z,hz,s,hs,_,_,g⟩ := h
  exact .tail (.tail (.single ((hs x).mpr (.inl rfl))) ((g s).mpr (.inl rfl))) hz

/-- Both inclusion clauses reduce to equality on subnames, possibly with the arguments reversed. -/
lemma eqAgree (wf : WellFounded E) (c : clauses E C P R) (d : clauses E D P R)
    (x y p : A) (hp : E p P) :
    test E C.equal P R x y p ↔ test E D.equal P R x y p := by
  induction x using wf.transGen.induction generalizing y p with
  | h x ih =>
    rw [c.2.2 x y p hp,d.2.2 x y p hp]
    have f (u v) (a : subname E u x) (_ : subname E v y) := ih u (childLT a) v
    have g (u v) (a : subname E u y) (b : subname E v x) (r) (hr : E r P) :
        test E C.equal P R u v r ↔ test E D.equal P R u v r := by
      have flip {J} (j : clauses E J P R) :
          test E J.equal P R u v r ↔ test E J.equal P R v u r := by
        rw [j.2.2 _ _ _ hr,j.2.2 _ _ _ hr]
        exact and_comm
      exact (flip c).trans ((ih v (childLT b) u r hr).trans (flip d).symm)
    exact ⟨fun e => ⟨incAgree c d f e.1,incAgree c d g e.2⟩,
      fun e => ⟨incAgree d c (fun u v a b r hr => (f u v a b r hr).symm) e.1,
        incAgree d c (fun u v a b r hr => (g u v a b r hr).symm) e.2⟩⟩

lemma memAgree (wf : WellFounded E) (c : clauses E C P R) (d : clauses E D P R)
    (x y p : A) : test E C.member P R x y p → test E D.member P R x y p := by
  rw [c.1,d.1]
  intro h q hq qp
  obtain ⟨r,hr,rq,t,s,g,l,e⟩ := h q hq qp
  exact ⟨r,hr,rq,t,s,g,l,(eqAgree wf c d x t r hr).mp e⟩

lemma treeAgree (wf : WellFounded E) (c : clauses E C P R) (d : clauses E D P R)
    {n} (t : Tree α n) (v : α → A) (b : Fin n → A) (p : A) (hp : E p P) :
    forces E C P R Set.univ v t b p ↔ forces E D P R Set.univ v t b p := by
  induction t generalizing p with
  | bot => simp only [forces]
  | equal x y => exact eqAgree wf c d _ _ _ hp
  | member x y => exact ⟨memAgree wf c d _ _ _,memAgree wf d c _ _ _⟩
  | neg t ih =>
    rw [forces,forces]
    exact forall_congr' fun q => forall_congr' fun hq =>
      forall_congr' fun _ => not_congr (ih b q hq)
  | conj t s i j =>
    rw [forces,forces]
    exact and_congr (i b p hp) (j b p hp)
  | ex t ih =>
    rw [forces,forces]
    unfold denseAt
    exact forall_congr' fun q => forall_congr' fun _ => forall_congr' fun _ =>
      exists_congr fun r => and_congr_right fun hr => and_congr_right' (exists_congr fun x =>
        and_congr_right' (and_congr_right' (ih (Fin.snoc b x) r hr)))

lemma factorMap (wf : WellFounded E) (c : clauses E C P R) (d : clauses E D P R)
    (f : Core.TwoStep.Factor E C P R Q S T) : Core.TwoStep.Factor E D P R Q S T := by
  have m := memAgree wf d c
  have l {p x y} (hp : E p P) :
      Core.TwoStep.below E C P R Q S x y p ↔ Core.TwoStep.below E D P R Q S x y p :=
    treeAgree wf c d _ _ _ p hp
  refine ⟨f.carrier,f.order,f.top,fun p hp => memAgree wf c d _ _ _ (f.mem p hp),
    fun p x hp nx hx => (l hp).mp (f.greatest p x hp nx (m _ _ _ hx)),
    fun p x hp nx hx => (l hp).mp (f.refl p x hp nx (m _ _ _ hx)),?_⟩
  intro p x y z hp nx ny nz hx hy hz xy yz
  exact (l hp).mp (f.trans p x y z hp nx ny nz (m _ _ _ hx) (m _ _ _ hy) (m _ _ _ hz)
    ((l hp).mpr xy) ((l hp).mpr yz))

open Specs.JointFoundations.FND02.ProperLevels
variable {U V : A} {K : SyntaxPrograms.{w}}
/-- Keep the same stages and representatives when changing atomic codes. For order comparisons the prefix belongs to the earlier carrier by restriction. -/
lemma changePresentation (wf : WellFounded E) (z : modelsZF E)
    (ac : Core.satisfies E choiceAx default)
    (c : ∀ P R, isPreorder E P R → Core.Mixing.valid E C P R)
    (d : ∀ P R, isPreorder E P R → Core.Mixing.valid E D P R)
    (h : presentation E C U V a Q S T F) : presentation E D U V a Q S T F := by
  obtain ⟨oa,inp,sys,fac,en⟩ := h
  have res := Iterations.verification E z ac C c true a Q S T F oa inp sys fac
  refine ⟨oa,inp,⟨sys.dom,sys.full,?_,?_,?_⟩,?_,en⟩
  · intro j P R B sj p
    rw [sys.carrier _ _ _ _ sj]
    refine and_congr_right' (and_congr_right' (forall_congr' fun i => forall_congr' fun _ => ?_))
    have f {C D : Atomic.Codes}
        (c : ∀ P R, isPreorder E P R → Core.Mixing.valid E C P R)
        (d : ∀ P R, isPreorder E P R → Core.Mixing.valid E D P R) :
        legal E C F Q i p → legal E D F Q i p := by
      rintro ⟨X,Y,Z,q,x,v,st,g,g',xb,r,hv,m⟩
      have po := (res.pre _ _ _ _ st).1
      exact ⟨X,Y,Z,q,x,v,st,g,g',xb,r,hv,memAgree wf (c X Y po).1 (d X Y po).1 _ _ _ m⟩
    exact ⟨f c d,f d c⟩
  · intro j P R B sj b
    rw [sys.order _ _ _ _ sj]
    refine exists_congr fun p => exists_congr fun q => and_congr_right' (and_congr_right
      fun hp => and_congr_right' (forall_congr' fun i => forall_congr' fun ij => ?_))
    have f {C D : Atomic.Codes}
        (c : ∀ P R, isPreorder E P R → Core.Mixing.valid E C P R)
        (d : ∀ P R, isPreorder E P R → Core.Mixing.valid E D P R) :
        compares E C F Q S i p q → compares E D F Q S i p q := by
      rintro ⟨X,Y,Z,u,s,x,y,v,st,g,g',gx,gy,r,m⟩
      have po := (res.pre _ _ _ _ st).1
      have hv := Iterations.stageRestrict z sys st sj (.inl ij) hp r
      exact ⟨X,Y,Z,u,s,x,y,v,st,g,g',gx,gy,r,
        (treeAgree wf (c X Y po).1 (d X Y po).1 _ _ _ _ hv).mp m⟩
    exact ⟨f c d,f d c⟩
  · intro i P R B q s t si g g' gt po ft
    have l := (c P R po).1
    have r := (d P R po).1
    obtain ⟨m,n,b⟩ := sys.reps _ _ _ _ _ _ _ si g g' gt po (factorMap wf r l ft)
    refine ⟨m,n,?_⟩
    intro p x hp nx hx
    obtain ⟨y,hy,e⟩ := b p x hp nx (memAgree wf r l _ _ _ hx)
    exact ⟨y,hy,(eqAgree wf l r x y p hp).mp e⟩
  intro i P R B q s t si g g' gt po top
  exact factorMap wf (c P R po).1 (d P R po).1 (fac _ _ _ _ _ _ _ si g g' gt po top)

open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
lemma checkSame {J : Names.Codes} (wf : WellFounded E) (z : modelsZF E)
    (l : laws E L) (j : laws E J) (k : A) :
    ∀ x, check E L o k x → check E J o k x := by
  induction k using wf.induction with
  | h k ih =>
    intro x hx
    obtain ⟨y,hy,_⟩ := (j.2.2.1 o).1 k
    suffices x = y from this.symm ▸ hy
    apply extSet z
    intro b
    rw [(l.2.2.1 o).2 k x hx b,(j.2.2.1 o).2 k y hy b]
    refine exists_congr fun t => and_congr_right fun ht => exists_congr fun u => and_congr_left' ?_
    refine ⟨ih t ht u,fun hu => ?_⟩
    obtain ⟨v,hv,_⟩ := (l.2.2.1 o).1 t
    exact ((j.2.2.1 o).1 t).unique (ih t ht v hv) hu ▸ hv

/-- Translate the three parameter names to the partial order quotient before applying the local test. -/
lemma quotientImp {φ ψ : TupleForm 3} (wf : WellFounded E) (z : modelsZF E)
    (c : ∀ P R, clauses E C P R) (imp : implication E C φ ψ)
    (d : clauses E D P R) (po : isPreorder E P R) (top : greatest E P R o)
    (v : Fin 3 → A) (nm : ∀ i, isName E P (v i))
    (h : forces E D P R Set.univ v (parse φ) Fin.elim0 o) :
    forces E D P R Set.univ v (parse ψ) Fin.elim0 o := by
  obtain ⟨X,Y,f,proj,ht,_⟩ := Reduction.quotientOrder E z P R o po top
  obtain ⟨b,b',tr⟩ := Reduction.transport.{w}
  obtain ⟨m,g⟩ := tr E z P R X Y f po proj
  obtain ⟨r,hr,_⟩ := proj.fn.1.2 o top.1
  choose w hw _ using fun i => m.1.1 (v i)
  have n (i) := (m.1.2 _ _ (nm i) (hw i)).1
  have test (t : TupleForm 3) := (treeAgree wf d (c P R) (parse t) v Fin.elim0 o top.1).trans
    (g C (c P R) (c X Y) t v w (fun i => ⟨nm i,hw i⟩) o r hr)
  apply (test ψ).mpr
  have ht' := (test φ).mp h
  have e : w = ![w 0,w 1,w 2] := by funext i; fin_cases i <;> rfl
  rw [e] at ht' ⊢
  exact imp X Y r r _ _ _ (ht r hr) (ht r hr).2.1 (n 0) (n 1) (n 2) ht'

lemma threshold (z : modelsZF E) {b : A} (hb : Core.satisfies E (ordinal 0) ![b]) :
    ∃ t, Core.satisfies E (ordinal 0) ![t] ∧ ∀ θ, E t θ →
      Core.satisfies E (regularCardinal 0) ![θ] →
      E b θ ∧ Core.satisfies E (Specs.JointFoundations.FND02.SmallNames.regularUncountable 0) ![θ] := by
  obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists E z
  have wo := omegaOrder E z o ho
  have oo := ordOfTransitiveMembers z wo.1 (fun x hx => (wo.2 x hx).1)
  have ob : isOrdSet E b := (ordinalRealize E ![b] 0).2.1.mp hb
  have m : ∃ t, isOrdSet E t ∧ (E b t ∨ b = t) ∧ (E o t ∨ o = t) := by
    rcases (ordinalComparison E z b o ob oo).1 with e|e|e
    · exact ⟨o,oo,.inl e,.inr rfl⟩
    · exact ⟨o,oo,.inr e,.inr rfl⟩
    exact ⟨b,ob,.inr rfl,.inl e⟩
  obtain ⟨t,ot,bt,wt⟩ := m
  refine ⟨t,(ordinalRealize E ![t] 0).2.1.mpr ot,?_⟩
  intro θ lt reg
  obtain ⟨inf,cf⟩ := (cofinalRealize E ![θ] 0 0).2.2.mp reg
  have init := (sizeRealize E ![θ] 0 0).2.2.2.mp inf
  have down (x) (e : E x t ∨ x = t) : E x θ := by
    rcases e with h|rfl
    · exact init.1.1.1 t lt x h
    exact lt
  exact ⟨down _ bt,(regularReal ![θ] 0).mpr ⟨init,cf,o,ho,down _ wt⟩⟩

def localTransfer (E : A → A → Prop) (K : SyntaxPrograms.{w}) :=
  ∃ C, (∀ P R, clauses E C P R) ∧ implication E C (testF K.val) (localProper K.val)

lemma preserve {J : Names.Codes} (wf : WellFounded E) (z : modelsZF E)
    (ac : Core.satisfies E choiceAx default) (l : laws E L) (j : laws E J)
    (c : ∀ P R, isPreorder E P R → Core.Mixing.valid E C P R)
    (d : ∀ P R, isPreorder E P R → Core.Mixing.valid E D P R)
    (allStages : strengthening E C L)
    (levels : ∀ K, Specs.JointFoundations.FND02.ProperLevels.ground E K D J)
    (tests : ∀ K, localTransfer E K) : preservation E C := by
  intro K U V a Q S T F h properFactors
  have res := Iterations.verification E z ac C c true a Q S T F h.1 h.2.1 h.2.2.1 h.2.2.2.1
  have properD : forcedProper E K D a Q S F := by
    intro i ia P R B q s si g g' p hp
    have po := (res.pre _ _ _ _ si).1
    exact (treeAgree wf (c P R po).1 (d P R po).1 _ _ _ p hp).mp
      (properFactors i ia P R B q s si g g' p hp)
  obtain ⟨_,b,hb,chooseLevel⟩ := levels K U V a Q S T F
    (changePresentation wf z ac c d h) properD
  obtain ⟨t,ht,high⟩ := threshold z hb
  refine ⟨t,ht,?_⟩
  intro θ lt reg N model p pu pn
  obtain ⟨bt,ru⟩ := high θ lt reg
  obtain ⟨a',Q',S',T',F',k,H,an,qn,sn,tn,fn,kn,hh,sm,pres,suit⟩ :=
    chooseLevel θ bt reg N model
  obtain ⟨ord,inp,sys,fac,B,en⟩ := changePresentation wf z ac d c pres
  have r := Iterations.verification E z ac C c true a' Q' S' T' F' ord inp sys fac
  obtain ⟨A',cl,imp⟩ := tests K
  have setup : Setup E C L K a' Q' S' T' F' k θ N := by
    refine ⟨ord,inp,sys,fac,suit.1,ru,⟨H,hh,sm⟩,⟨fn,qn,model.2.2⟩,⟨kn,an,sn,tn⟩,?_,?_⟩
    · intro x hx
      apply suit.2.1 x
      tauto
    intro i P R B o X Y u si top _ gx gy cu
    have ia := (inp.1.1.1 i).mpr ⟨X,gx⟩
    obtain ⟨t,gt,_⟩ := inp.2.2.1.2 i ia
    have po := (r.pre _ _ _ _ si).1
    have ft := fac i P R B X Y t si gx gy gt po ⟨o,top⟩
    obtain ⟨v,cv,nv,hv⟩ := suit.2.2 i ia P R B X Y si gx gy o top
    have e := ((j.2.2.1 o).1 k).unique cv (checkSame wf z l j k u cu)
    subst v
    have nm : ∀ i, isName E P ((![X,Y,u] : Fin 3 → A) i) := by
      intro i
      fin_cases i
      · exact ft.carrier
      · exact ft.order
      · exact nv
    apply quotientImp wf z cl imp (c P R po).1 po top ![X,Y,u] nm
    exact (treeAgree wf (d P R po).1 (c P R po).1 _ _ _ _ top.1).mp (hv o top.1)
  exact fromZero wf z ac l c allStages setup en pu pn

theorem iteration_conditional
    (lim : Specs.JointFoundations.FND02.MasterLimit.ground_type.{u+1})
    (succ : masterSuccessor_type.{u})
    (form : formulas_type.{u+1})
    (levels : levels_type.{u}) : iteration_type.{u} := by
  obtain ⟨C,L,r,s,innerS⟩ := succ
  obtain ⟨D,J,j,d,g,innerD⟩ := levels
  have test (K : SyntaxPrograms.{u+1}) :=
    forceImp.{u} (testF K.val) (localProper K.val) (fun _ z ac => localImp form K z ac)
  have c := validOf ambient r
  have stages := inductionTheorem lim ZFSet.mem_wf ambient ambientChoice r.1 c s
  refine ⟨C,L,⟨r,c,stages,preserve ZFSet.mem_wf ambient ambientChoice r.1 j c d stages g ?_⟩,?_⟩
  · intro K
    obtain ⟨B,b,t,_⟩ := test K
    exact ⟨B,b,t⟩
  intro M inst tr B z ac
  obtain ⟨m,ab,stepM,real⟩ := innerS M tr z ac
  obtain ⟨jm,dm,gm⟩ := innerD M tr z ac
  have wf : WellFounded (Inn M) := InvImage.wf (fun x : ↥M => x.val) ZFSet.mem_wf
  have cm := validOf z m
  have allM := inductionTheorem lim wf z ac m.1 cm stepM
  refine ⟨⟨m,cm,allM,preserve wf z ac m.1 jm cm dm allM (fun K => (gm K).1) ?_⟩,ab,real⟩
  intro K
  obtain ⟨B,_,_,t⟩ := test K
  exact ⟨B,t M tr z ac⟩

end JointFoundations.FND02.ProperIteration

universe v8_closure_5910333eb2642ea4_u0
theorem _root_.«JointFoundations».«FND02».«ProperIteration».«iteration» : _root_.«Specs».«JointFoundations».«FND02».«ProperIteration».«iteration_type».{v8_closure_5910333eb2642ea4_u0} :=
  @_root_.«JointFoundations».«FND02».«ProperIteration».«iteration_conditional».{v8_closure_5910333eb2642ea4_u0} (@_root_.«JointFoundations».«FND02».«MasterLimit».«ground».{(v8_closure_5910333eb2642ea4_u0 + 1)}) (@_root_.«JointFoundations».«FND02».«masterSuccessor».{v8_closure_5910333eb2642ea4_u0}) (@_root_.«JointFoundations».«FND02».«ProperLevels».«formulas».{(v8_closure_5910333eb2642ea4_u0 + 1)}) (@_root_.«JointFoundations».«FND02».«ProperLevels».«levels».{v8_closure_5910333eb2642ea4_u0})
theorem _root_.«JointFoundations».«FND02».«ProperIteration».«localTests» : _root_.«Specs».«JointFoundations».«FND02».«ProperIteration».«local_type».{v8_closure_5910333eb2642ea4_u0} :=
  @_root_.«JointFoundations».«FND02».«ProperIteration».«localTests_conditional».{v8_closure_5910333eb2642ea4_u0}
