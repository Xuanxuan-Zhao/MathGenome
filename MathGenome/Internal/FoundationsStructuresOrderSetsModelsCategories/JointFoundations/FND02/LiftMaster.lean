import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MasterCriteria
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Mixing
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.LiftMaster
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SmallNames
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalDecisions
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe u w
namespace JointFoundations.FND02
open Core Core.Forcing Core.Names Core.ForcingSyntax Codes Codes.Grid
open Specs.JointFoundations.FND02.LiftMaster
open Specs.JointFoundations.FND02.SmallNames (smallName regularUncountable)
open Specs.JointFoundations.FND02 (Params extensionFacts forcingConclusion)
open private realCard from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
open private realSize from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CardinalComparison
open private memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private NameProof.evaluate from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private ExtensionProof.ambient from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_01

namespace LiftProof
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "B" M:max => inner Vmem M

variable {A : Type w} [Nonempty A] {E : A → A → Prop} {α : Type}

lemma countReal (v : α → A) (a : α) (h : Core.satisfies E (countableSet a) v) :
    atMostCountable E (v a) := by
  let _ := interpret E
  simp only [Core.satisfies,countableSet,Core.omegaSet,Core.inductiveSet,Core.ball,Core.bex,
    Core.empty,Core.successor,Core.subset,univClause,existClause,Formula.realize_inf,
    Formula.realize_not,Formula.realize_sup,Formula.realize_imp,Formula.realize_iff,
    memReal,eqReal,realSize,Option.elim] at h
  obtain ⟨o,ho,t,sub,f,g,r,j⟩ := h
  exact ⟨o,ho,f,g,fun x n hx => sub n ((r n).mpr ⟨x,hx⟩),j⟩

lemma graphReal (v : α → A) (a g : α) :
    Core.satisfies E (memGraph a g) v ↔ Core.Forcing.membershipGraph E (v a) (v g) := by
  simp only [memGraph,sat_all,Truth.sat_iff,memClause,sat_bex,sat_inf,sat_pair,
    Option.elim,Core.Forcing.membershipGraph]
  exact forall_congr' fun _ => iff_congr Iff.rfl ⟨fun ⟨x,hx,y,hy,m,p⟩ => ⟨x,y,hx,hy,m,p⟩,
    fun ⟨x,y,hx,hy,m,p⟩ => ⟨x,hx,y,hy,m,p⟩⟩

lemma levelTuple (v : α → A) (k h : α) :
    Core.satisfies E (hLevel k h) v ↔ Core.satisfies E (hLevel 0 1) ![v k,v h] := by
  let _ := interpret E
  simp only [Core.satisfies,Core.hLevel,Core.memHLevel,existClause,Formula.realize_inf,
    Core.unordered,univClause,Formula.realize_iff,memReal,Formula.realize_sup,eqReal,
    Core.bex,HProof.tcReal,realCard,Option.elim]
  rfl

lemma elemReal {o : A} {D : Machine E o} {K : Truth.Programs}
    (ctx : Truth.Context D K) (v : α → A) (a f h g : α) :
    Core.satisfies E (Truth.elementary K a f h g) v ↔
      Truth.Sub E false (v a) (v f) (v a) (v h) (v g) (v h) ∧
      Truth.TotalAgreement D K false (v a) (v f) (v a) (v h) (v g) (v h) := by
  unfold Truth.elementary Truth.inclusion
  rw [sat_inf,Truth.subSpec,Truth.withOmega ctx]
  exact and_congr_right fun s => Truth.agreementSpec ctx false _ _ _ _ _ _ _ _ _ rfl rfl s

lemma decode (Z : modelsZF E) (K : SyntaxPrograms.{w}) (a k : A)
    (h : Core.satisfies E (assertion K.val) ![a,k]) :
    ∃ H f g, Core.satisfies E (hLevel 0 1) ![k,H] ∧ Core.Forcing.membershipGraph E a f ∧
      Core.Forcing.membershipGraph E H g ∧
      Core.satisfies E (Truth.elementary K.val (0 : Fin 4) 1 2 3) ![a,f,H,g] ∧ atMostCountable E a := by
  obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists E Z
  obtain ⟨D,l,r,_⟩ := K.property E Z o ho
  have ctx : Truth.Context D K.val := ⟨Z,ho,l,r⟩
  simp only [assertion,elementaryIn,sat_inf,sat_ex,graphReal,elemReal ctx,Option.elim] at h
  obtain ⟨ct,H,hh,f,hf,g,hg,el⟩ := h
  exact ⟨H,f,g,(levelTuple _ _ _).mp hh,hf,hg,(elemReal ctx _ _ _ _ _).mpr el,
    countReal _ _ ct⟩

open BasicProof (Nm Ev Entries closedSupport)
variable {M W : ZFSet.{u}} [Nonempty ↥M] {L : Names.Codes} {C : Atomic.Codes}

lemma evalLift {P R o N k d : ↥M} {G : ZFSet.{u}}
    (ctx : BasicProof.Context L M P R o.val G W)
    (nm : ∀ x : ↥M, isName (B M) P x ↔ Nm L P x)
    (hd : liftName (B M) P o k N d) :
    Nm L P d ∧ ∃ a : ↥W, Ev L G d a ∧
      ∀ y, y ∈ a.val ↔ ∃ t : ↥M, (B M) t N ∧ smallName (B M) P k t ∧ val Vmem L G t.val y := by
  let F := fun t p : ↥M => (B M) t N ∧ smallName (B M) P k t ∧ p = o
  have e : Entries M d F := by
    intro z
    refine (hd z).trans ⟨?_,?_⟩
    · rintro ⟨t,tn,nt,h⟩
      exact ⟨t,o,h,tn,nt,rfl⟩
    rintro ⟨t,_,h,tn,nt,rfl⟩
    exact ⟨t,tn,nt,h⟩
  obtain ⟨nd,a,va,read⟩ := ctx.readEntries e (by
    rintro s _ ⟨_,ns,rfl⟩
    exact ⟨(nm s).mp ns.1,ctx.pos.2.1⟩)
  refine ⟨nd,a,va,fun y => ⟨?_,?_⟩⟩
  · intro hy
    obtain ⟨s,p,⟨hn,hs,_⟩,_,vs⟩ := (read ⟨y,ctx.tw _ a.property _ hy⟩).mp hy
    exact ⟨s,hn,hs,vs⟩
  rintro ⟨s,hn,hs,vs⟩
  have yw := (ctx.ext y).mpr ⟨_,s.property,(nm s).mp hs.1,vs⟩
  exact (read ⟨y,yw⟩).mpr ⟨s,o,⟨hn,hs,rfl⟩,ctx.topMem,vs⟩

lemma interReal (a s i : A) (h : Core.satisfies E intersection ![a,s,i]) :
    ∀ x, E x a ∧ E x s ↔ E x i := by
  simp only [intersection,sat_all,Truth.sat_iff,sat_inf,memClause,Option.elim] at h
  exact h

def SupportedTruth (C : Atomic.Codes) (L : Names.Codes) :=
  ∀ {α : Type} (φ : Form α), ∃ f : Form (Params α),
    Specs.JointFoundations.FND02.Decisions.supported.{u}
      (fun M _ => extensionFacts L M ∧ forcingConclusion C L φ f M)

theorem genericOfGround (law : laws (M := ZFSet.{u}) Vmem L)
    (support : SupportedTruth.{u} C L) (tr : transSet Vmem M) (Z : modelsZF (B M))
    (ml : laws (B M) L) (ab : absolute Vmem L M) (lift : groundLift (B M) C L) :
    genericLift L M := by
  intro K P R o k θ N q h G gen qg
  have pos := (ExternalGround.groundPoset M tr P R o).mp h.1
  obtain ⟨_,d,c,hd,_,hc,main,cuts⟩ := lift K P R o k θ N q h
  obtain ⟨_,S,z,t⟩ := support (assertion K.val)
  obtain ⟨ex,fc⟩ := t M tr (fun σ hs => Z σ (z hs))
  obtain ⟨W,ext,tw,inc,_⟩ := ex _ _ _ G P.property R.property pos gen.1
  have hk := inc k.property
  let : Nonempty ↥W := ⟨⟨k.val,hk⟩⟩
  let j : ↥M → ↥W := fun x => ⟨x.val,inc x.property⟩
  obtain ⟨T,zt,ct⟩ := closedSupport.{u}
  have ctx : BasicProof.Context L M P R o.val G W :=
    ⟨tr,ct M tr (fun σ hs => Z σ (zt hs)),law,pos,gen,ext,tw,inc⟩
  obtain ⟨nd,a,va,read⟩ := evalLift ctx
    (fun x => (ml.1 P x).symm.trans (ab.1 P x)) hd
  have ev := NameProof.evaluate ExtensionProof.ambient law
  have chk (x b : ↥M) (hb : check (B M) L o x b) : Nm L P b ∧ Ev L G b (j x) := by
    have l := (ab.2.1 o x b).mp hb
    exact ⟨ev.1 _ _ pos.2.1 _ _ l,(ev.2.2.1 _ _ _ _ pos gen.1).1 _ _ l⟩
  obtain ⟨nc,vc⟩ := chk k c hc
  have ma := (ctx.truth fc ![d,c] ![a,j k]
    (by intro i; fin_cases i; exact nd; exact nc)
    (by intro i; fin_cases i; exact va; exact vc)).mpr ⟨q,qg,main⟩
  obtain ⟨D,dl,pres,_⟩ := extensionTheorem.{u}
  have zw : modelsZF (B W) := ((pres M tr Z).2 P R o.val G pos gen W
    (Preservation.changeExt law dl (M := M) (P := P.val) (G := G) ext)).1
  obtain ⟨H,f,g,hh,hf,hg,el,ca⟩ := decode zw K a (j k) ma
  refine ⟨W,ext,hk,a,H,f,g,read,hh,hf,hg,el,ca,?_⟩
  intro b bn hb y hy
  obtain ⟨I,s,i,hi,hs,ci,cut⟩ := cuts b bn hb
  obtain ⟨ns,vs⟩ := chk b s hs
  obtain ⟨ni,vi⟩ := chk I i ci
  obtain ⟨_,U,zu,cu⟩ := support intersection
  have test := (ctx.truth (cu M tr (fun σ hs => Z σ (zu hs))).2 ![d,s,i] ![a,j b,j I]
    (by intro x; fin_cases x; exact nd; exact ns; exact ni)
    (by intro x; fin_cases x; exact va; exact vs; exact vi)).mpr ⟨q,qg,cut⟩
  let x : ↥M := ⟨y,tr _ b.property _ hy⟩
  have agree := (interReal _ _ _ test (j x)).trans (hi x)
  exact ⟨fun ya => (agree.mp ⟨ya,hy⟩).1,fun yn => (agree.mpr ⟨yn,hy⟩).1⟩

variable {P R o k θ N q : A} {K : SyntaxPrograms.{w}}

lemma regularData (Z : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (reg : Core.satisfies E (regularUncountable 0) ![θ]) :
    ∃ ω, HProof.Data E θ ω ∧ Core.satisfies E (regularCardinal 0) ![θ] := by
  unfold regularUncountable at reg
  rw [sat_inf,sat_ex] at reg
  obtain ⟨r,ω,hw⟩ := reg
  have ow : Omega.leastInductive E ω ∧ E ω θ := by
    let _ := interpret E
    simp only [Core.satisfies,Core.omegaSet,Core.inductiveSet,Core.ball,Core.bex,
      Core.empty,Core.successor,Core.subset,univClause,existClause,Formula.realize_inf,
      Formula.realize_not,Formula.realize_sup,Formula.realize_imp,Formula.realize_iff,
      memReal,eqReal,Option.elim] at hw
    exact hw
  obtain ⟨inf,cf⟩ := (cofinalRealize E ![θ] 0 0).2.2.mp r
  exact ⟨ω,⟨Z,ac,((sizeRealize E ![θ] 0 0).2.2.2.mp inf).1,ow.1,ow.2,cf⟩,r⟩

variable (mc : Specs.JointFoundations.FND02.masterCriteria_type.{w})
include mc in
lemma maximalPieces (Z : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (h : setup E K P R o k θ N q) :
    testsIn E N (maximalTest E P R) (fun I => predenseBelow E P R I q) := by
  obtain ⟨pos,_,_,reg,_,model,_,master⟩ := h
  obtain ⟨ω,D,r⟩ := regularData Z ac reg
  exact (((mc E Z ac K P R o pos).2 ω θ N q D.ho D.lt r model master.1).2.1).mp master

/-- Refine a condition below the master to a piece carrying a witness in N,
or to a condition ruling out every witness. -/
lemma selectPiece (mc : Specs.JointFoundations.FND02.masterCriteria_type.{w}) (Z : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (h : setup E K P R o k θ N q) {F : A → A → Prop}
    (lab : labelled E P R θ N F)
    (mono : ∀ p r x, E p P → E r P → stronger E R r p → F p x → F r x) :
    Atomic.denseAt E P R (fun r =>
      (∃ x, E x N ∧ F r x) ∨ negative E P R (fun s => ∃ x, F s x) r) q := by
  obtain ⟨D,b,f,dn,_,_,_,ma,_,gf,yes,no⟩ := lab
  obtain ⟨I,i,pr⟩ := maximalPieces mc Z ac h D dn ma
  intro p hp pq
  obtain ⟨t,ti,r,hr,rp,rt⟩ := pr.2.2 p hp pq
  obtain ⟨td,tn⟩ := (i t).mp ti
  have tp := ma.1.1 t td
  refine ⟨r,hr,rp,?_⟩
  by_cases tb : E t b
  · obtain ⟨x,hx⟩ := (gf.1.1 t).mp tb
    exact .inl ⟨x,(yes t x hx).2 tn,mono t r x tp hr rt (yes t x hx).1⟩
  exact .inr fun s hs sr => no t td tb s hs (h.1.1.1.2.2.2 s r t hs hr tp sr rt)

open private AtomicProof.regularity from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicForcing

lemma selectSmall (mc : Specs.JointFoundations.FND02.masterCriteria_type.{w}) (Z : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (h : setup E K P R o k θ N q) (dec : Specs.JointFoundations.FND02.Decisions.result E C L)
    (wit : witnesses E C L P R o k θ N)
    {n} (φ : Form (Option (Fin n))) (v : Fin n → A)
    (hv : ∀ i, E (v i) N ∧ smallName E P k (v i)) :
    let F := fun p x => smallName E P k x ∧
      forces E C P R {y | smallName E P k y} (fun i => i.elim x v) (parse φ) Fin.elim0 p
    Atomic.denseAt E P R (fun r =>
      (∃ x, E x N ∧ F r x) ∨ negative E P R (fun s => ∃ x, F s x) r) q := by
  have po := h.1.1.1
  obtain ⟨rm,_,re⟩ := AtomicProof.regularity Z po C (dec.2.1 P R)
  apply selectPiece mc Z ac h (wit.1 φ v hv)
  intro p r x hp hr rp hx
  exact ⟨hx.1,(forcingLaws E P R po C rm re _ _ _ _).1 p r hp hr rp hx.2⟩

/-- On a cone forcing membership, negative pieces cannot occur. The
membership decision rule gives a check-name equality on a refinement. -/
lemma decideInModel (mc : Specs.JointFoundations.FND02.masterCriteria_type.{w}) (Z : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (h : setup E K P R o k θ N q) (dec : Specs.JointFoundations.FND02.Decisions.result E C L)
    (wit : witnesses E C L P R o k θ N)
    {t S s p : A} (tn : E t N) (nt : smallName E P k t)
    (sn : E S N) (sk : Core.satisfies E (memHLevel 0 1) ![S,k])
    (cs : check E L o S s) (hp : E p P) (pq : stronger E R p q)
    (m : Atomic.test E C.member P R t s p) :
    Atomic.denseAt E P R (fun r => ∃ x, E x N ∧ E x S ∧
      ∃ c, check E L o x c ∧ Atomic.test E C.equal P R t c r) p := by
  have po := h.1.1.1
  obtain ⟨rm,_,re⟩ := AtomicProof.regularity Z po C (dec.2.1 P R)
  have d := selectPiece mc Z ac h (wit.2 t S tn nt sn sk) (by
    rintro a b x ha hb ba ⟨xs,c,hc,e⟩
    exact ⟨xs,c,hc,(re t c).2.1 a b ha hb ba e⟩)
  intro a ha ap
  obtain ⟨r,hr,ra,yes|no⟩ := d a ha (po.2.2.2 a p q ha hp h.2.2.2.2.2.2.2.1 ap pq)
  · exact ⟨r,hr,ra,yes⟩
  have mr := (rm t s).2.1 p r hp hr (po.2.2.2 r a p hr ha hp ra ap) m
  obtain ⟨b,hb,br,y,ys,e⟩ := (decideMember dec h.1 hr nt.1 cs mr).1 r hr (po.2.2.1 r hr)
  exact (no b hb br ⟨y,ys,e⟩).elim

/-- Restrict the level name to the first coordinates in the model. -/
lemma buildLift (Z : modelsZF E) (law : laws E L) {d : A}
    (full : Specs.JointFoundations.FND02.SmallNames.levelName E P o k d)
    (top : E o P) (N : A) :
    ∃ b, liftName E P o k N b ∧ isName E P b := by
  obtain ⟨b,cut,_⟩ := existsRestriction E Z d N
  have desc : liftName E P o k N b := by
    intro z
    rw [cut]
    constructor
    · rintro ⟨hz,x,xn,y,xy⟩
      obtain ⟨t,ht,to'⟩ := (full z).mp hz
      obtain ⟨rfl,rfl⟩ := (pairEquality E Z _ _ _ _ _ _ xy to').mp rfl
      exact ⟨x,xn,ht,xy⟩
    rintro ⟨x,xn,sm,xo⟩
    exact ⟨(full z).mpr ⟨x,sm,xo⟩,x,xn,o,xo⟩
  refine ⟨b,desc,(law.1 _ _).mp ((law.2.1 _ _).mpr ?_)⟩
  intro z hz
  obtain ⟨x,_,sm,xo⟩ := (desc z).mp hz
  exact ⟨x,(law.1 _ _).mpr sm.1,o,top,xo⟩

/-- Reduction to the two forcing tests for a fixed lift name and to the
existence of the labelled antichains. -/
def Tests (E : A → A → Prop) (C : Atomic.Codes) (L : Names.Codes) :=
  ∀ K P R o k θ N q, setup E K P R o k θ N q →
    witnesses E C L P R o k θ N ∧
    ∀ d c, liftName E P o k N d → isName E P d → check E L o k c →
      forces E C P R Set.univ ![d,c] (parse (assertion K.val)) Fin.elim0 q ∧
      ∀ S, E S N → Core.satisfies E (memHLevel 0 1) ![S,k] →
        ∀ I s i, (∀ x, E x I ↔ E x N ∧ E x S) → check E L o S s → check E L o I i →
          forces E C P R Set.univ ![d,s,i] (parse intersection) Fin.elim0 q

lemma groundOfTests (Z : modelsZF E) (law : laws E L)
    (small : Specs.JointFoundations.FND02.SmallNames.ground E C L)
    (test : Tests E C L) : groundLift E C L := by
  intro K P R o k θ N q h
  obtain ⟨c,d,hc,hd,_⟩ := small P R o k h.1 h.2.1 h.2.2.1
  obtain ⟨b,hb,nb⟩ := buildLift Z law hd h.1.2.1 N
  obtain ⟨wit,t⟩ := test K P R o k θ N q h
  obtain ⟨main,cuts⟩ := t b c hb nb hc
  refine ⟨wit,b,c,hb,nb,hc,main,?_⟩
  intro S sn sk
  obtain ⟨I,hI,_⟩ := exactSubset E Z (mem none (some (0 : Fin 1))) ![S] N
  have cutI : ∀ x, E x I ↔ E x N ∧ E x S := fun x =>
    (hI x).trans (and_congr_right' (memClause _ _ _ _))
  obtain ⟨s,hs,_⟩ := (law.2.2.1 o).1 S
  obtain ⟨i,hi,_⟩ := (law.2.2.1 o).1 I
  exact ⟨I,s,i,cutI,hs,hi,cuts S sn sk I s i cutI hs hi⟩

open private Context Context.mk Context.compose Context.transport Context.sym Context.self from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Mixing

def CheckClosure (E : A → A → Prop) (L : Names.Codes) (P o k N : A) :=
  ∀ x, E x N → Core.satisfies E (memHLevel 0 1) ![x,k] →
    ∀ c, check E L o x c → E c N ∧ smallName E P k c

lemma atomicIntersection (mc : Specs.JointFoundations.FND02.masterCriteria_type.{w}) (Z : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (h : setup E K P R o k θ N q) (dec : Specs.JointFoundations.FND02.Decisions.result E C L)
    (wit : witnesses E C L P R o k θ N)
    {d S s I i : A} (hd : liftName E P o k N d)
    (sn : E S N) (sk : Core.satisfies E (memHLevel 0 1) ![S,k])
    (hi : ∀ x, E x I ↔ E x N ∧ E x S) (cs : check E L o S s) (ci : check E L o I i)
    (closed : ∀ x, E x I → ∀ c, check E L o x c → E c N ∧ smallName E P k c)
    (x p : A) (hp : E p P) (pq : stronger E R p q) :
    Atomic.test E C.member P R x d p ∧ Atomic.test E C.member P R x s p ↔
    Atomic.test E C.member P R x i p := by
  have po := h.1.1.1
  have cl := dec.2.1 P R
  obtain ⟨rm,_,re⟩ := AtomicProof.regularity Z po C cl
  have ctx : Context E C P R :=
    Context.mk Z ((choiceEquivalences E Z).2.2.mpr ac) po ⟨cl,rm,re⟩
  have chk (b c y t : A) (hc : check E L o b c) (yb : E y b) (ht : check E L o y t) :
      graphValue E c t o := by
    obtain ⟨z,hz,_⟩ := pairExists E Z t o
    exact ⟨z,((dec.1.2.2.1 o).2 _ _ hc z).mpr ⟨y,yb,t,ht,hz⟩,hz⟩
  constructor
  · rintro ⟨xd,xs⟩
    apply (cl.1 x i p).mpr
    intro a ha ap
    obtain ⟨b,hb,ba,t,u,⟨z,hz,tz⟩,_,e⟩ := (cl.1 x d p).mp xd a ha ap
    obtain ⟨v,vn,nv,vz⟩ := (hd z).mp hz
    obtain ⟨rfl,rfl⟩ := (pairEquality E Z _ _ _ _ _ _ vz tz).mp rfl
    have bp := po.2.2.2 b a p hb ha hp ba ap
    have bq := po.2.2.2 b p q hb hp h.2.2.2.2.2.2.2.1 bp pq
    have vs := Context.transport ctx hb e (Context.self ctx s b hb)
      ((rm x s).2.1 p b hp hb bp xs)
    obtain ⟨r,hr,rb,y,yn,ys,c,hc,eq⟩ :=
      decideInModel mc Z ac h dec wit vn nv sn sk cs hb bq vs b hb (po.2.2.1 b hb)
    exact ⟨r,hr,po.2.2.2 r b a hr hb ha rb ba,c,o,chk I i y c ci ((hi y).mpr ⟨yn,ys⟩) hc,
      h.1.2.2 r hr,Context.compose ctx v x c r hr ((re x v).2.1 b r hb hr rb e) eq⟩
  intro xi
  have step (b : A) (g : ∀ y, E y I → ∀ c, check E L o y c → graphValue E b c o) :
      Atomic.test E C.member P R x b p := by
    apply (cl.1 x b p).mpr
    intro a ha ap
    obtain ⟨r,hr,ra,t,u,⟨z,hz,tz⟩,_,e⟩ := (cl.1 x i p).mp xi a ha ap
    obtain ⟨y,yi,c,hc,cz⟩ := ((dec.1.2.2.1 o).2 _ _ ci z).mp hz
    obtain ⟨rfl,rfl⟩ := (pairEquality E Z _ _ _ _ _ _ cz tz).mp rfl
    exact ⟨r,hr,ra,c,o,g y yi c hc,h.1.2.2 r hr,e⟩
  refine ⟨step d ?_,step s (fun y yi c => chk S s y c cs ((hi y).mp yi).2)⟩
  intro y yi c hc
  obtain ⟨cn,sm⟩ := closed y yi c hc
  obtain ⟨z,hz,_⟩ := pairExists E Z c o
  exact ⟨z,(hd z).mpr ⟨c,cn,sm,hz⟩,hz⟩

section Logic
variable (po : isPreorder E P R)
  (rm : Atomic.regular E P R (Atomic.test E C.member P R))
  (re : Atomic.regular E P R (Atomic.test E C.equal P R))
  {n : ℕ} (v : α → A) (b : Fin n → A)
local notation "F" t:max p:max => forces E C P R Set.univ v (parse t) b p
include po rm re

lemma forceImp (t u : JointFoundations.FND02.L.BoundedFormula α n) {p : A} (hp : E p P) :
    F (t.imp u) p ↔ ∀ r, E r P → stronger E R r p → F t r → F u r := by
  rw [parse,forces]
  have m := forcingLaws E P R po C rm re Set.univ v (parse t) b
  have g := forcingLaws E P R po C rm re Set.univ v (parse u) b
  constructor
  · intro h r hr rp ht
    apply (g.2.1 r hr).mp
    intro s hs sr
    by_contra no
    apply h s hs (po.2.2.2 s r p hs hr hp sr rp)
    rw [forces,forces]
    exact ⟨m.1 r s hr hs sr ht,fun a ha l hu => no ⟨a,ha,l,hu⟩⟩
  intro h r hr rp bad
  rw [forces,forces] at bad
  exact bad.2 r hr (po.2.2.1 r hr) (h r hr rp bad.1)

lemma forceAnd (t u : JointFoundations.FND02.L.BoundedFormula α n) {p : A} (hp : E p P) :
    F (t ⊓ u) p ↔ F t p ∧ F u p := by
  change F ((t.imp (u.imp ⊥)).imp ⊥) p ↔ _
  rw [forceImp po rm re v b _ _ hp]
  have m := forcingLaws E P R po C rm re Set.univ v (parse t) b
  have g := forcingLaws E P R po C rm re Set.univ v (parse u) b
  constructor
  · intro h
    constructor
    · apply (m.2.1 p hp).mp
      intro r hr rp
      by_contra no
      apply h r hr rp
      exact (forceImp po rm re v b _ _ hr).mpr fun a ha ar ht => (no ⟨a,ha,ar,ht⟩).elim
    apply (g.2.1 p hp).mp
    intro r hr rp
    by_contra no
    apply h r hr rp
    apply (forceImp po rm re v b _ _ hr).mpr
    intro a ha ar _
    exact (forceImp po rm re v b _ _ ha).mpr fun s hs sa hu =>
      (no ⟨s,hs,po.2.2.2 s a r hs ha hr sa ar,hu⟩).elim
  rintro ⟨ht,hu⟩ r hr rp bad
  have rr := po.2.2.1 r hr
  have k := (forceImp po rm re v b _ _ hr).mp bad r hr rr (m.1 p r hp hr rp ht)
  exact (forceImp po rm re v b _ _ hr).mp k r hr rr (g.1 p r hp hr rp hu)
end Logic

lemma forceIntersection (po : isPreorder E P R)
    (rm : Atomic.regular E P R (Atomic.test E C.member P R))
    (re : Atomic.regular E P R (Atomic.test E C.equal P R))
    (hq : E q P) (d s i : A)
    (cut : ∀ x p, E p P → stronger E R p q →
      (Atomic.test E C.member P R x d p ∧ Atomic.test E C.member P R x s p ↔
        Atomic.test E C.member P R x i p)) :
    forces E C P R Set.univ ![d,s,i] (parse intersection) Fin.elim0 q := by
  let v := ![d,s,i]
  let t := fun j : Fin 3 => Core.bind (mem none (some j))
  have body (p : A) (hp : E p P) (pq : stronger E R p q) (x : A) :
      forces E C P R Set.univ v (parse (((t 0) ⊓ (t 1)).iff (t 2))) (Fin.snoc Fin.elim0 x) p := by
    let b : Fin 1 → A := Fin.snoc Fin.elim0 x
    have atom (j : Fin 3) (r : A) :
        forces E C P R Set.univ v (parse (t j)) b r ↔ Atomic.test E C.member P R x (v j) r := by
      rfl
    apply (forceAnd po rm re v b _ _ hp).mpr
    constructor
    · apply (forceImp po rm re v b _ _ hp).mpr
      intro r hr rp h
      rw [forceAnd po rm re v b _ _ hr,atom,atom] at h
      exact (atom 2 r).mpr ((cut x r hr (po.2.2.2 r p q hr hp hq rp pq)).mp h)
    apply (forceImp po rm re v b _ _ hp).mpr
    intro r hr rp h
    rw [forceAnd po rm re v b _ _ hr,atom,atom]
    exact (cut x r hr (po.2.2.2 r p q hr hp hq rp pq)).mpr ((atom 2 r).mp h)
  unfold intersection Core.univ
  rw [parse,forces]
  intro p hp pq bad
  rw [forces] at bad
  obtain ⟨r,hr,rp,x,_,_,no⟩ := bad p hp (po.2.2.1 p hp)
  rw [forces] at no
  exact no r hr (po.2.2.1 r hr) (body r hr (po.2.2.2 r p q hr hp hq rp pq) x)

lemma intersectionOfClosure (mc : Specs.JointFoundations.FND02.masterCriteria_type.{w}) (Z : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (h : setup E K P R o k θ N q) (dec : Specs.JointFoundations.FND02.Decisions.result E C L)
    (wit : witnesses E C L P R o k θ N) (cc : CheckClosure E L P o k N)
    {d S s I i : A} (hd : liftName E P o k N d)
    (sn : E S N) (sk : Core.satisfies E (memHLevel 0 1) ![S,k])
    (hi : ∀ x, E x I ↔ E x N ∧ E x S) (cs : check E L o S s) (ci : check E L o I i) :
    forces E C P R Set.univ ![d,s,i] (parse intersection) Fin.elim0 q := by
  obtain ⟨ω,D,_⟩ := regularData Z ac h.2.1
  obtain ⟨rm,_,re⟩ := AtomicProof.regularity Z h.1.1.1 C (dec.2.1 P R)
  refine forceIntersection h.1.1.1 rm re h.2.2.2.2.2.2.2.1 d s i
    (atomicIntersection mc Z ac h dec wit hd sn sk hi cs ci ?_)
  intro x xi
  obtain ⟨xn,xs⟩ := (hi x).mp xi
  exact cc x xn ((HProof.realH D ![x,k] 0 1 rfl).mpr
    (HProof.hereditary D ((HProof.realH D ![S,k] 0 1 rfl).mp sk) xs))

/-- Isolate the remaining ground work. The truth lemma transfers the
conclusions for arbitrary generics, without countability of the ground. -/
theorem reduceToTests
    (small : Specs.JointFoundations.FND02.SmallNames.smallNames_type.{u})
    (tests : ∀ C L, SupportedTruth.{u} C L →
      Specs.JointFoundations.FND02.Decisions.result (A := ZFSet.{u}) Vmem C L →
      Specs.JointFoundations.FND02.SmallNames.ground (A := ZFSet.{u}) Vmem C L →
      (∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M → modelsZF (B M) →
        Core.satisfies (B M) choiceAx default →
        Specs.JointFoundations.FND02.Decisions.result (B M) C L ∧ absolute Vmem L M ∧
        Specs.JointFoundations.FND02.SmallNames.ground (B M) C L ∧
        Specs.JointFoundations.FND02.SmallNames.actual L M) →
      Tests (A := ZFSet.{u}) Vmem C L ∧
      ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M → modelsZF (B M) →
        Core.satisfies (B M) choiceAx default → Tests (B M) C L) :
    Specs.JointFoundations.FND02.LiftMaster.liftMaster_type.{u} := by
  obtain ⟨C,L,dec,level,sup,localFacts⟩ := small
  obtain ⟨ambientTests,modelTests⟩ := tests C L sup dec level localFacts
  refine ⟨C,L,dec,level,sup,groundOfTests ExtensionProof.ambient dec.1 level ambientTests,?_⟩
  intro M _ tr _ Z ac
  obtain ⟨d,ab,g,a⟩ := localFacts M tr Z ac
  have lift := groundOfTests Z d.1 g (modelTests M tr Z ac)
  exact ⟨d,ab,g,a,lift,genericOfGround dec.1 sup tr Z d.1 ab lift⟩

open private NameProof.inductionOn NameProof.useOne NameProof.oneReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private two extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open HProof

/-- The check recursion preserves membership in any regular level containing the top. -/
lemma checkInLevel {H ω : A} (D : Data E k ω) (l : ∀ x, E x H ↔ good E k x)
    (law : laws E L) (oh : E o H) (x : A) :
    E x H → ∀ c, check E L o x c → E c H := by
  refine NameProof.inductionOn D.z (fun x => E x H → ∀ c, check E L o x c → E c H)
    ((mem none (some (0 : Fin 2))).imp (univ
      ((NameProof.useOne L.checkF (some (some 1)) (some none) none).imp
        (mem none (some (some 0)))))) ![H,o] ?_ ?_ x
  · intro t
    let _ := interpret E
    simp only [Core.ClassRec.point, Core.satisfies, univClause, Formula.realize_imp,
      NameProof.oneReal,memReal,Option.elim]
    rfl
  intro t ih ht c hc
  obtain ⟨f,⟨hf,v⟩,_⟩ := exactGraph E D.z L.checkF (fun _ => o) t
    (fun i _ => (law.2.2.1 o).1 i)
  obtain ⟨b,hb,_⟩ := existsRange E D.z f
  obtain ⟨a,ha⟩ := two D.z o o
  obtain ⟨p,hp,sp⟩ := SmallNamesProof.productSmall D
    (rangeSmall D hf (sm D l ht) hb) (pairSmall D ha)
  have read := (law.2.2.1 o).2 t c hc
  apply close D l
  · apply HProof.sub D _ sp
    intro z hz
    obtain ⟨i,hi,s,hs,e⟩ := (read z).mp hz
    exact (hp z).mpr ⟨s,(hb s).mpr ⟨i,(v i s).mpr ⟨hi,hs⟩⟩,o,(ha o).mpr (.inl rfl),e⟩
  intro z hz
  obtain ⟨i,hi,s,hs,e⟩ := (read z).mp hz
  exact kp D l (ih i (.inl hi) (tr D l t ht i hi) s hs) oh e

/-- A graph can certify checks without interpreting the chosen check code
in a smaller domain. Every predecessor must have a value. -/
def Checks (E : A → A → Prop) (f o : A) :=
  ∀ x y, graphValue E f x y →
    (∀ i, E i x → ∃ s, graphValue E f i s) ∧
    ∀ z, E z y ↔ ∃ i, E i x ∧ ∃ s, graphValue E f i s ∧ kuratowski E s o z

def checksForm (f o : α) : Form α :=
  univ (univ ((Core.eval (some (some f)) (some none) none).imp
    (ball (some none) (exist (Core.eval (some (some (some (some f)))) (some none) none)) ⊓
     univ ((mem none (some none)).iff
       (bex (some (some none)) (exist
         (Core.eval (some (some (some (some (some f))))) (some none) none ⊓
          pair none (some (some (some (some (some o))))) (some (some none)))))))))

lemma checksReal (f o : α) (v : α → A) :
    Core.satisfies E (checksForm f o) v ↔ Checks E (v f) (v o) := by
  simp only [checksForm,Checks,Core.ball,sat_all,sat_imp,sat_inf,sat_eval,sat_ex,
    sat_bex,Truth.sat_iff,memClause,sat_pair,Option.elim]

lemma checksSound (wf : WellFounded E) (Z : modelsZF E) (law : laws E L)
    {f : A} (rules : Checks E f o) (x : A) : ∀ y, graphValue E f x y → check E L o x y := by
  induction x using wf.induction with
  | h x ih =>
    intro y hy
    obtain ⟨c,hc,_⟩ := (law.2.2.1 o).1 x
    suffices y = c by rwa [this]
    apply extSet Z
    intro z
    rw [(rules x y hy).2 z,(law.2.2.1 o).2 x c hc z]
    constructor
    · rintro ⟨i,hi,s,hs,p⟩
      exact ⟨i,hi,s,ih i hi s hs,p⟩
    rintro ⟨i,hi,s,hs,p⟩
    obtain ⟨t,ht⟩ := (rules x y hy).1 i hi
    exact ⟨i,hi,t,ht,((law.2.2.1 o).1 i).unique hs (ih i hi t ht) ▸ p⟩

section Reflect
variable {H : A} [Nonempty (Part E H)]

def Reflects (E : A → A → Prop) (N H : A) [Nonempty (Part E H)] :=
  ∀ {n} (p : Form (Option (Fin n))) (v : Fin n → Part E H), (∀ i, E (v i).val N) →
    (∃ y : Part E H, Core.satisfies (ed E H) p (fun i => i.elim y v)) →
    ∃ y : Part E H, E y.val N ∧ Core.satisfies (ed E H) p (fun i => i.elim y v)

lemma reflectsOfModel {ω : A} (D : Data E θ ω) (l : ∀ x, E x H ↔ good E θ x)
    (model : properModel E K P R θ N) : Omega.incl E N H ∧ Reflects E N H := by
  obtain ⟨pn,_,_,T,F,G,ht,hf,hg,he⟩ := model
  have e : T = H := (levelReal D l ![θ,T] 0 1 rfl).mp ht
  subst T
  obtain ⟨d,law,rep,_⟩ := K.property E D.z ω D.ho
  have ctx : Truth.Context d K.val := ⟨D.z,D.ho,law,rep⟩
  obtain ⟨subm,agree⟩ := (elemReal ctx _ _ _ _ _).mp he
  have inc : Omega.incl E N H := subm.2.2.1
  let : Nonempty (Part E N) := ⟨⟨P,pn⟩⟩
  have read {a f : A} (gr : Core.Forcing.membershipGraph E a f) (x y : Part E a) :
      graphValue E f x.val y.val ↔ ed E a x y := by
    constructor
    · rintro ⟨z,hz,hp⟩
      obtain ⟨b,c,_,_,bc,eq⟩ := (gr z).mp hz
      obtain ⟨rfl,rfl⟩ := (pairEquality E D.z _ _ _ _ _ _ eq hp).mp rfl
      exact bc
    intro xy
    obtain ⟨z,hz,_⟩ := pairExists E D.z x.val y.val
    exact ⟨z,(gr z).mpr ⟨_,_,x.property,y.property,xy,hz⟩,hz⟩
  let j : Part E N → Part E H := fun x => ⟨x.val,inc _ x.property⟩
  have transfer {n} (p : TupleForm n) (v : Fin n → Part E N) :
      Core.satisfies (ed E N) p v ↔ Core.satisfies (ed E H) p (j ∘ v) := by
    obtain ⟨s,hs,hv⟩ := (finiteSat E D.z ω D.ho d K.val law rep N F subm.1 n p v).1
    have ht : Omega.finiteSeq E H ω s := ⟨hs.1,fun i y hy => inc y (hs.2 i y hy)⟩
    have acc := (law.accept_num false 0 (code (tree Fin.val p))).mpr
      ((treeAgreement.2.2 _ _ _).mpr ⟨_,rfl,formulaAgreement.1 Fin.val p⟩)
    exact (standardSat E D.z ω D.ho d K.val law rep N F subm.1 (ed E N)
      (read hf) p Fin.val v s hs hv).symm.trans ((agree _ acc s hs).trans
        (standardSat E D.z ω D.ho d K.val law rep H G subm.2.1 (ed E H)
          (read hg) p Fin.val (j ∘ v) s ht hv))
  refine ⟨inc,?_⟩
  intro n p v hn ex
  let u : Fin n → Part E N := fun i => ⟨(v i).val,hn i⟩
  obtain ⟨y,hy⟩ := (sat_ex (E := ed E N) u p).mp
    ((transfer (exist p) u).mpr ((sat_ex v p).mpr ex))
  refine ⟨j y,y.property,?_⟩
  let a : Option (Fin n) → Fin (n+1) := fun i => i.elim 0 Fin.succ
  let b : Fin (n+1) → Part E N := Fin.cons y u
  have lift (r : A) [Nonempty (Part E r)] (w : Fin (n+1) → Part E r) :
      Core.satisfies (ed E r) (p.relabel a) w ↔ Core.satisfies (ed E r) p (w ∘ a) := by
    let _ := interpret (ed E r)
    exact Formula.realize_relabel
  have eb : b ∘ a = fun i => i.elim y u := by funext i; cases i <;> simp [a,b]
  have ej : (j ∘ b) ∘ a = fun i => i.elim (j y) v := by
    rw [Function.comp_assoc,eb]
    funext i; cases i <;> rfl
  rw [← ej,← lift H,← transfer, lift N,eb]
  exact hy

end Reflect

lemma checksAbs {ω H : A} (D : Data E θ ω) (l : ∀ x, E x H ↔ good E θ x)
    (f a : Part E H) : Checks (ed E H) f a ↔ Checks E f.val a.val := by
  constructor
  · intro h x y xy
    obtain ⟨xh,yh⟩ := values D l f.property xy
    obtain ⟨has,read⟩ := h ⟨x,xh⟩ ⟨y,yh⟩ ((valueIff D l _ _ _).mpr xy)
    constructor
    · intro i hi
      obtain ⟨s,hs⟩ := has ⟨i,tr D l _ xh _ hi⟩ hi
      exact ⟨_,(valueIff D l _ _ _).mp hs⟩
    intro z
    constructor
    · intro hz
      obtain ⟨i,hi,s,hs,e⟩ := (read ⟨z,tr D l _ yh _ hz⟩).mp hz
      exact ⟨_,hi,_,(valueIff D l _ _ _).mp hs,(pairIff D l _ _ _).mp e⟩
    rintro ⟨i,hi,s,hs,e⟩
    obtain ⟨ih,sh⟩ := values D l f.property hs
    exact (read ⟨z,kp D l sh a.property e⟩).mpr
      ⟨⟨i,ih⟩,hi,⟨s,sh⟩,(valueIff D l _ _ _).mpr hs,(pairIff D l _ _ _).mpr e⟩
  intro h x y xy
  obtain ⟨has,read⟩ := h _ _ ((valueIff D l _ _ _).mp xy)
  constructor
  · intro i hi
    obtain ⟨s,hs⟩ := has i.val hi
    exact ⟨⟨s,(values D l f.property hs).2⟩,(valueIff D l _ _ _).mpr hs⟩
  intro z
  constructor
  · intro hz
    obtain ⟨i,hi,s,hs,e⟩ := (read z.val).mp hz
    obtain ⟨ih,sh⟩ := values D l f.property hs
    exact ⟨⟨i,ih⟩,hi,⟨s,sh⟩,(valueIff D l _ _ _).mpr hs,(pairIff D l _ _ _).mpr e⟩
  rintro ⟨i,hi,s,hs,e⟩
  exact (read z.val).mpr ⟨_,hi,_,(valueIff D l _ _ _).mp hs,(pairIff D l _ _ _).mp e⟩

lemma topInModel {H ω : A} [Nonempty (Part E H)]
    (D : Data E θ ω) (l : ∀ x, E x H ↔ good E θ x)
    (pos : isForcing E P R o) (pn : E P N) (rn : E R N)
    (inc : Omega.incl E N H) (ref : Reflects E N H) : E o N := by
  let v : Fin 2 → Part E H := ![⟨P,inc _ pn⟩,⟨R,inc _ rn⟩]
  let p : Form (Option (Fin 2)) := mem none (some 0) ⊓
    ball (some 0) (Core.eval (some (some 1)) none (some none))
  have test (y : Part E H) :
      Core.satisfies (ed E H) p (fun i => i.elim y v) ↔ greatest E P R y.val := by
    simp only [p,Core.ball,sat_inf,sat_all,sat_imp,memClause,sat_eval,Option.elim,
      valueIff D l]
    exact and_congr_right' ⟨fun h x hx => h ⟨x,tr D l _ (inc _ pn) _ hx⟩ hx,
      fun h x hx => h x.val hx⟩
  obtain ⟨y,yn,hy⟩ := ref p v (by intro i; fin_cases i; exact pn; exact rn)
    ⟨⟨o,tr D l _ (inc _ pn) _ pos.2.1⟩,(test _).mpr pos.2⟩
  have g := (test y).mp hy
  exact pos.1.2 _ _ g.1 pos.2.1 (pos.2.2 _ g.1) (g.2 _ pos.2.1) ▸ yn

lemma checkTable {H U ω w' : A} (D : Data E θ ω) (l : ∀ x, E x H ↔ good E θ x)
    (d : Data E k w') (u : ∀ x, E x U ↔ good E k x) (uh : E U H)
    (law : laws E L) (ou : E o U) :
    ∃ f, E f H ∧ Checks E f o ∧ ∀ x y, graphValue E f x y ↔ E x U ∧ check E L o x y := by
  have checks := checkInLevel d u law ou
  obtain ⟨f,⟨hf,vf⟩,_⟩ := exactGraph E D.z L.checkF (fun _ => o) U
    (fun i _ => (law.2.2.1 o).1 i)
  have fh : E f H := by
    apply close D l (graphSmall D hf (sm D l uh))
    intro z hz
    obtain ⟨x,hx,y,e⟩ := hf.2 z hz
    have cy : check E L o x y := ((vf x y).mp ⟨z,hz,e⟩).2
    exact kp D l (tr D l _ uh _ hx) (tr D l _ uh _ (checks x hx y cy)) e
  have rules : Checks E f o := by
    intro x y xy
    obtain ⟨xu,cy⟩ := (vf x y).mp xy
    constructor
    · exact fun i hi => (hf.1.1 i).mp (tr d u _ xu _ hi)
    intro z
    rw [(law.2.2.1 o).2 x y cy z]
    constructor
    · rintro ⟨i,hi,s,hs,e⟩
      exact ⟨i,hi,s,(vf i s).mpr ⟨tr d u _ xu _ hi,hs⟩,e⟩
    rintro ⟨i,hi,s,hs,e⟩
    exact ⟨i,hi,s,((vf i s).mp hs).2,e⟩
  exact ⟨f,fh,rules,vf⟩

lemma checkClosure (wf : WellFounded E) (Z : modelsZF E)
    (ac : Core.satisfies E choiceAx default) (law : laws E L)
    (h : setup E K P R o k θ N q) : CheckClosure E L P o k N := by
  obtain ⟨pos,reg,pk,rt,⟨T,ht,th⟩,model,_,_⟩ := h
  obtain ⟨ω,D,_⟩ := regularData Z ac rt
  obtain ⟨w,d,_⟩ := regularData Z ac reg
  obtain ⟨H,l⟩ := level D
  obtain ⟨U,u⟩ := level d
  have et : T = U := (levelReal d u ![k,T] 0 1 rfl).mp ht
  subst T
  have uh : E U H := (l _).mpr ((realH D ![U,θ] 0 1 rfl).mp th)
  let : Nonempty (Part E H) := ⟨⟨U,uh⟩⟩
  obtain ⟨inc,ref⟩ := reflectsOfModel D l model
  have top := topInModel D l pos model.1 model.2.1 inc ref
  have pu : E P U := (u _).mpr ((realH d ![P,k] 0 1 rfl).mp pk)
  have checks := checkInLevel d u law (tr d u P pu o pos.2.1)
  obtain ⟨f,fh,rules,vf⟩ := checkTable D l d u uh law (tr d u P pu o pos.2.1)
  intro x xn xk c hc
  have xu : E x U := (u _).mpr ((realH d ![x,k] 0 1 rfl).mp xk)
  have cu := checks x xu c hc
  refine ⟨?_,(law.1 P c).mp ((NameProof.evaluate Z law).1 P o pos.2.1 x c hc),
    (realH d ![c,k] 0 1 rfl).mpr ((u c).mp cu)⟩
  let v : Fin 2 → Part E H := ![⟨x,inc _ xn⟩,⟨o,inc _ top⟩]
  let p : Form (Option (Fin 2)) := exist (checksForm none (some (some 1)) ⊓
    Core.eval none (some (some 0)) (some none))
  have test (y : Part E H) :
      Core.satisfies (ed E H) p (fun i => i.elim y v) ↔
        ∃ g : Part E H, Checks E g.val o ∧ graphValue E g.val x y.val := by
    simp only [p,sat_ex,sat_inf,checksReal,sat_eval,Option.elim,checksAbs D l,valueIff D l]
    rfl
  obtain ⟨y,yn,hy⟩ := ref p v (by intro i; fin_cases i; exact xn; exact top)
    ⟨⟨c,tr D l _ uh _ cu⟩,(test _).mpr ⟨⟨f,fh⟩,rules,(vf x c).mpr ⟨xu,hc⟩⟩⟩
  obtain ⟨g,hg,gy⟩ := (test y).mp hy
  exact ((law.2.2.1 o).1 x).unique (checksSound wf Z law hg x y.val gy) hc ▸ yn

open private Context.anti Context.select Context.coded from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Mixing
open private cut realGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "s2" a:max => some (some a)
local notation "s3" a:max => some (some (some a))

/-- Decisions are taken on all of P, with no restriction to the master's cone. -/
def Decides (E : A → A → Prop) (P R T a : A) :=
  (∃ x, graphValue E T a x) ∨ negative E P R (fun b => ∃ x, graphValue E T b x) a

def decisionForm (P R T a : α) : Form α :=
  exist (Core.eval (some T) (some a) v0) ⊔
    ball P ((Core.eval (some R) v0 (some a)).imp
      (exist (Core.eval (s2 T) v1 v0)).not)

lemma decisionReal (P R T a : α) (v : α → A) :
    Core.satisfies E (decisionForm P R T a) v ↔ Decides E (v P) (v R) (v T) (v a) := by
  simp only [decisionForm,Core.ball,sat_or,sat_all,sat_imp,sat_not,sat_ex,sat_eval,
    memClause,Option.elim,Decides,negative,stronger]

def maximalForm (P R T D : α) : Form α :=
  ball D (mem v0 (some P) ⊓ decisionForm (some P) (some R) (some T) v0) ⊓
  ball D (ball (some D) (ball (s2 P)
    ((Core.eval (s3 R) v0 v2).imp ((Core.eval (s3 R) v0 v1).imp (Core.eq v2 v1))))) ⊓
  ball P (bex (some D) (bex (s2 P)
    (Core.eval (s3 R) v0 v2 ⊓ Core.eval (s3 R) v0 v1)))

def MaxDec (E : A → A → Prop) (P R T D : A) :=
  (∀ a, E a D → E a P ∧ Decides E P R T a) ∧
  (∀ a, E a D → ∀ b, E b D → ∀ r, E r P → stronger E R r a → stronger E R r b → a = b) ∧
  ∀ p, E p P → ∃ a, E a D ∧ compatible E P R p a

lemma maximalReal (P R T D : α) (v : α → A) :
    Core.satisfies E (maximalForm P R T D) v ↔ MaxDec E (v P) (v R) (v T) (v D) := by
  simp only [maximalForm,Core.ball,sat_inf,sat_all,sat_imp,sat_bex,decisionReal,sat_eval,
    memClause,sat_eq,Option.elim,MaxDec,compatible,stronger,and_assoc]

lemma maxDecExists (ctx : Context E C P R) (po : isPreorder E P R)
    (Z : modelsZF E) (T : A) : ∃ D, MaxDec E P R T D := by
  obtain ⟨U,hU⟩ := cut Z P (Decides E P R T) (decisionForm (some 0) (some 1) (some 2) none)
    ![P,R,T] (fun _ => decisionReal _ _ _ _ _)
  obtain ⟨D,anti,subD,pr⟩ := Context.anti ctx (D := U) fun a ha => ((hU a).mp ha).1
  refine ⟨D,fun a ha => (hU a).mp (subD a ha),?_,?_⟩
  · intro a ha b hb r hr ra rb
    exact Classical.byContradiction fun ne => anti.2 a b ha hb ne ⟨r,hr,ra,rb⟩
  intro p hp
  by_cases h : negative E P R (fun b => ∃ x, graphValue E T b x) p
  · exact pr p ((hU p).mpr ⟨hp,.inr h⟩)
  unfold negative at h
  push Not at h
  obtain ⟨s,hs,sp,x,hx⟩ := h
  obtain ⟨a,ha,r,hr,rs,ra⟩ := pr s ((hU s).mpr ⟨hs,.inl ⟨x,hx⟩⟩)
  exact ⟨a,ha,r,hr,po.2.2.2 r s p hr hs hp rs sp,ra⟩

section Level
variable {H ω : A} (D : Data E θ ω) (l : ∀ x, E x H ↔ good E θ x)
include D l

lemma allIn (a : Part E H) (J : A → Prop) :
    (∀ x : Part E H, ed E H x a → J x.val) ↔ ∀ x, E x a.val → J x :=
  ⟨fun h x hx => h ⟨x,tr D l _ a.property _ hx⟩ hx, fun h x => h x.val⟩

lemma hasValue (f a : Part E H) :
    (∃ x : Part E H, graphValue (ed E H) f a x) ↔ ∃ x, graphValue E f.val a.val x :=
  ⟨fun ⟨_,h⟩ => ⟨_,(valueIff D l _ _ _).mp h⟩,fun ⟨x,h⟩ =>
    ⟨⟨x,(values D l f.property h).2⟩,(valueIff D l _ _ _).mpr h⟩⟩

lemma decisionAbs (p r t a : Part E H) :
    Decides (ed E H) p r t a ↔ Decides E p.val r.val t.val a.val := by
  unfold Decides negative stronger
  apply or_congr (hasValue D l _ _)
  simp_rw [hasValue D l, valueIff D l]
  exact (allIn D l p (fun x => graphValue E r.val x a.val →
    ¬ ∃ y, graphValue E t.val x y))

lemma maxAbs (p r t b : Part E H) :
    MaxDec (ed E H) p r t b ↔ MaxDec E p.val r.val t.val b.val := by
  simp only [MaxDec,decisionAbs D l,compatible,stronger,valueIff D l,Subtype.ext_iff]
  constructor
  · rintro ⟨i,j,k'⟩
    have u (x) (hx : E x b.val) : E x H := tr D l _ b.property _ hx
    have v (x) (hx : E x p.val) : E x H := tr D l _ p.property _ hx
    refine ⟨fun x hx => i ⟨x,u x hx⟩ hx,fun x hx y hy z hz =>
      j ⟨x,u x hx⟩ hx ⟨y,u y hy⟩ hy ⟨z,v z hz⟩ hz,?_⟩
    intro x hx
    obtain ⟨y,hy,z,hz,a,c⟩ := k' ⟨x,v x hx⟩ hx
    exact ⟨_,hy,_,hz,a,c⟩
  rintro ⟨i,j,k'⟩
  refine ⟨fun x => i x.val,fun x hx y hy z => j x.val hx y.val hy z.val,?_⟩
  intro x hx
  obtain ⟨y,hy,z,hz,a,c⟩ := k' x.val hx
  exact ⟨⟨y,tr D l _ b.property _ hy⟩,hy,⟨z,tr D l _ p.property _ hz⟩,hz,a,c⟩

end Level

open private closureIff from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TransitiveClosure
open private NameProof.coords from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names

lemma functionAbs {H ω : A} (D : Data E θ ω) (l : ∀ x, E x H ↔ good E θ x)
    (f b : Part E H) : graphOn (ed E H) f b ↔ graphOn E f.val b.val := by
  obtain ⟨t,ht,st⟩ := (l _).mp f.property
  obtain ⟨tt,subt⟩ := ((closureIff _ _).mp ht).1
  let a : Part E H := ⟨t,(l _).mpr (covered D tt (fun _ h => h) st)⟩
  have range (i y : A) (h : graphValue E f.val i y) : E y t := by
    obtain ⟨z,hz,e⟩ := h
    exact (NameProof.coords tt (subt _ hz) e).2
  constructor
  · intro g
    exact ((seqAbs D l a b f).mp ⟨g, fun i y h =>
      range _ _ ((valueIff D l _ _ _).mp h)⟩).1
  exact fun g => ((seqAbs D l a b f).mpr ⟨g,range⟩).1

def Labels (E : A → A → Prop) (T d b f : A) :=
  (∀ x, E x b ↔ E x d ∧ ∃ y, graphValue E T x y) ∧ graphOn E f b ∧
    ∀ x y, graphValue E f x y → graphValue E T x y

def labelForm (t d b f : α) : Form α :=
  univ ((mem v0 (some b)).iff (mem v0 (some d) ⊓ exist (Core.eval (s2 t) v1 v0))) ⊓
    (Core.functionGraph f b ⊓ univ (univ
      ((Core.eval (s2 f) v1 v0).imp (Core.eval (s2 t) v1 v0))))

lemma labelReal (t d b f : α) (v : α → A) :
    Core.satisfies E (labelForm t d b f) v ↔ Labels E (v t) (v d) (v b) (v f) := by
  have gr : Core.satisfies E (Core.functionGraph f b) v ↔ graphOn E (v f) (v b) :=
    realGraph _ _ _
  simp only [labelForm,Labels,sat_all,Truth.sat_iff,memClause,sat_inf,sat_ex,
    sat_imp,sat_eval,gr,Option.elim]

lemma labelAbs {H ω : A} (D : Data E θ ω) (l : ∀ x, E x H ↔ good E θ x)
    (t d b f : Part E H) :
    Labels (ed E H) t d b f ↔ Labels E t.val d.val b.val f.val := by
  unfold Labels
  simp_rw [hasValue D l, functionAbs D l,valueIff D l]
  constructor
  · rintro ⟨dom,g,ok⟩
    refine ⟨fun x => ⟨fun h => (dom ⟨x,tr D l _ b.property _ h⟩).mp h,
      fun h => (dom ⟨x,tr D l _ d.property _ h.1⟩).mpr h⟩,g,?_⟩
    intro x y h
    obtain ⟨hx,hy⟩ := values D l f.property h
    exact ok ⟨x,hx⟩ ⟨y,hy⟩ h
  exact fun ⟨dom,g,ok⟩ => ⟨fun x => dom x.val,g,fun x y => ok x.val y.val⟩

lemma labelsExist (ctx : Context E C P R) (Z : modelsZF E) (T d : A) :
    ∃ b f, Labels E T d b f := by
  obtain ⟨b,hb⟩ := cut Z d (fun x => ∃ y, graphValue E T x y)
    (exist (Core.eval (s2 (0 : Fin 1)) v1 v0)) ![T] (by
      intro x
      exact (sat_ex (E := E) (fun i => i.elim x ![T]) (Core.eval (s2 (0 : Fin 1)) v1 v0)).trans
        (exists_congr fun _ => sat_eval _ _ _ _))
  have co : Context.coded E (graphValue E T) :=
    ⟨1,Core.eval (s2 0) v1 v0,![T],fun _ _ => sat_eval _ _ _ _⟩
  obtain ⟨f,g,ok⟩ := Context.select ctx co b fun a ha => ((hb a).mp ha).2
  exact ⟨b,f,hb,g,ok⟩

lemma subsetIn {H ω a b : A} (D : Data E θ ω) (l : ∀ x, E x H ↔ good E θ x)
    (bh : E b H) (inc : Omega.incl E a b) : E a H :=
  close D l (HProof.sub D inc (sm D l bh)) fun x hx => tr D l b bh x (inc x hx)

lemma labelledOfTable (Z : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (h : setup E K P R o k θ N q) (dec : Specs.JointFoundations.FND02.Decisions.result E C L)
    {W : A → A → Prop} {T : A} (tn : E T N)
    (table : ∀ p, E p P → ∀ x, graphValue E T p x ↔ W p x) :
    labelled E P R θ N W := by
  obtain ⟨ω,D,_⟩ := regularData Z ac h.2.2.2.1
  obtain ⟨H,l⟩ := level D
  let : Nonempty (Part E H) := ⟨⟨ω,omegaIn D l⟩⟩
  have model := h.2.2.2.2.2.1
  obtain ⟨inc,ref⟩ := reflectsOfModel D l model
  have pn := model.1
  have rn := model.2.1
  have po := h.1.1.1
  obtain ⟨rm,_,re⟩ := AtomicProof.regularity Z po C (dec.2.1 P R)
  have ctx : Context E C P R :=
    Context.mk Z ((choiceEquivalences E Z).2.2.mpr ac) po ⟨dec.2.1 P R,rm,re⟩
  let t : Part E H := ⟨T,inc _ tn⟩
  let v : Fin 3 → Part E H := ![⟨P,inc _ pn⟩,⟨R,inc _ rn⟩,t]
  let p : Form (Option (Fin 3)) := maximalForm (some 0) (some 1) (some 2) none
  have test (y : Part E H) :
      Core.satisfies (ed E H) p (fun i => i.elim y v) ↔ MaxDec E P R T y.val :=
    (maximalReal _ _ _ _ _).trans (maxAbs D l _ _ _ _)
  obtain ⟨a,ha⟩ := maxDecExists ctx po Z T
  have ah := subsetIn D l (inc _ pn) (a := a) (fun x hx => (ha.1 x hx).1)
  obtain ⟨d,dn,hd⟩ := ref p v (by intro i; fin_cases i; exact pn; exact rn; exact tn)
    ⟨⟨a,ah⟩,(test _).mpr ha⟩
  obtain ⟨subD,anti,pr⟩ := (test d).mp hd
  have ma : maximalTest E P R d.val := by
    have i : Omega.incl E d.val P := fun x hx => (subD x hx).1
    refine ⟨⟨i,?_⟩,i,pr⟩
    rintro x y hx hy ne ⟨r,hr,rx,ry⟩
    exact ne (anti x hx y hy r hr rx ry)
  obtain ⟨b,f,lab⟩ := labelsExist ctx Z T d.val
  have bh := subsetIn D l d.property (a := b) (fun x hx => ((lab.1 x).mp hx).1)
  have fh : E f H := by
    apply close D l (graphSmall D lab.2.1 (sm D l bh))
    intro z hz
    obtain ⟨x,xb,y,e⟩ := lab.2.1.2 z hz
    exact kp D l (tr D l _ bh _ xb)
      (values D l t.property (lab.2.2 x y ⟨z,hz,e⟩)).2 e
  let u : Fin 2 → Part E H := ![t,d]
  let r : Form (Option (Fin 2)) := exist (labelForm (s2 0) (s2 1) v0 v1)
  have test' (y : Part E H) :
      Core.satisfies (ed E H) r (fun i => i.elim y u) ↔
        ∃ z : Part E H, Labels E T d.val z.val y.val := by
    simp only [r,sat_ex,labelReal,Option.elim,labelAbs D l]
    rfl
  obtain ⟨g,gn,hg⟩ := ref r u (by intro i; fin_cases i; exact tn; exact dn)
    ⟨⟨f,fh⟩,(test' _).mpr ⟨⟨b,bh⟩,lab⟩⟩
  obtain ⟨j,dom,graph,ok⟩ := (test' g).mp hg
  have subJ : Omega.incl E j.val d.val := fun x hx => ((dom x).mp hx).1
  refine ⟨d.val,j.val,g.val,dn,gn,(realH D ![d.val,θ] 0 1 rfl).mpr ((l _).mp d.property),
    (realH D ![g.val,θ] 0 1 rfl).mpr ((l _).mp g.property),ma,subJ,graph,?_,?_⟩
  · intro x y xy
    have xj := (graph.1.1 x).mpr ⟨_,xy⟩
    refine ⟨(table x (subD x (subJ x xj)).1 y).mp (ok x y xy),?_⟩
    intro xn
    let w : Fin 2 → Part E H := ![g,⟨x,inc x xn⟩]
    let e : Form (Option (Fin 2)) := Core.eval (some 0) (some 1) none
    have ev (z : Part E H) :
        Core.satisfies (ed E H) e (fun i => i.elim z w) ↔ graphValue E g.val x z.val :=
      (sat_eval _ _ _ _).trans (valueIff D l _ _ _)
    obtain ⟨z,zn,ez⟩ := ref e w (by intro i; fin_cases i; exact gn; exact xn)
      ⟨⟨y,(values D l g.property xy).2⟩,(ev _).mpr xy⟩
    exact (graph.1.2 x xj).unique ((ev z).mp ez) xy ▸ zn
  intro x xd nj
  rcases (subD x xd).2 with yes|no
  · exact (nj ((dom x).mpr ⟨xd,yes⟩)).elim
  rintro y hy yx ⟨z,hz⟩
  exact no y hy yx ⟨z,(table y hy z).mpr hz⟩

/-- Only the definition of the relation needs parameters in N. The set
bounding its range can be any member of the enclosing level. -/
def DefinedIn (E : A → A → Prop) (H P N : A) [Nonempty (Part E H)] (W : A → A → Prop) :=
  ∃ (n : ℕ) (φ : Core.ClassRec.Rel n) (v : Fin n → Part E H), (∀ i, E (v i).val N) ∧
    ∀ p x : Part E H, E p.val P →
      (instanceRel (ed E H) φ v p x ↔ W p.val x.val)

lemma tableOfDefinition {H ω U : A} [Nonempty (Part E H)] {W : A → A → Prop}
    (D : Data E θ ω) (l : ∀ x, E x H ↔ good E θ x)
    (inc : Omega.incl E N H) (ref : Reflects E N H) (pn : E P N)
    (uh : E U H) (bound : ∀ p, E p P → ∀ x, W p x → E x U)
    (defn : DefinedIn E H P N W) :
    ∃ T, E T N ∧ ∀ p, E p P → ∀ x, graphValue E T p x ↔ W p x := by
  obtain ⟨n,φ,v,vn,correct⟩ := defn
  have ph := inc _ pn
  obtain ⟨a,ha,sa⟩ := SmallNamesProof.productSmall D (sm D l ph) (sm D l uh)
  have ah : E a H := by
    apply close D l sa
    intro z hz
    obtain ⟨p,hp,x,hx,e⟩ := (ha z).mp hz
    exact kp D l (tr D l _ ph _ hp) (tr D l _ uh _ hx) e
  let ψ : Core.ClassRec.Dom n := exist (exist
    (pair v1 v0 v2 ⊓ φ.relabel (Option.map (Option.map some))))
  obtain ⟨b,hb⟩ := (separationSemantics _ ψ).mp (sep D l ψ) ⟨a,ah⟩ v
  have read (z : Part E H) : E z.val b.val ↔ E z.val a ∧
      ∃ p x : Part E H, kuratowski E p.val x.val z.val ∧ instanceRel (ed E H) φ v p x := by
    refine (hb z).trans (and_congr_right' ?_)
    simp only [ψ,sat_ex,sat_inf,sat_pair,pairIff D l,Option.elim]
    apply exists_congr
    intro p
    apply exists_congr
    intro x
    apply and_congr_right'
    let _ := interpret (ed E H)
    unfold Core.satisfies instanceRel
    rw [Formula.realize_relabel]
    apply iff_of_eq; apply congrArg (Formula.Realize φ)
    funext i
    rcases i with _|(_|i) <;> rfl
  let w : Fin (n+1) → Part E H := Fin.cons ⟨P,ph⟩ v
  let q : Core.ClassRec.Dom (n+1) := ball (some 0) (univ
    ((Core.eval v2 v1 v0).iff (φ.relabel (Option.map (Option.map (some ∘ Fin.succ))))))
  have test (y : Part E H) :
      Core.satisfies (ed E H) q (fun i => i.elim y w) ↔
      ∀ p, E p P → ∀ x, graphValue E y.val p x ↔ W p x := by
    have t (p x : Part E H) (hp : E p.val P) :
        Core.satisfies (ed E H) (φ.relabel (Option.map (Option.map (some ∘ Fin.succ))))
          (fun i => i.elim x (fun j => j.elim p (fun k => k.elim y w))) ↔ W p.val x.val := by
      refine Iff.trans ?_ (correct p x hp)
      let _ := interpret (ed E H)
      unfold Core.satisfies instanceRel
      rw [Formula.realize_relabel]
      apply iff_of_eq; apply congrArg (Formula.Realize φ)
      funext i
      rcases i with _|(_|i) <;> simp [Function.comp_def,w,Option.elim]
    simp only [q,Core.ball,sat_all,sat_imp,memClause,Truth.sat_iff,sat_eval,valueIff D l,Option.elim]
    constructor
    · intro g p hp x
      let i : Part E H := ⟨p,tr D l _ ph _ hp⟩
      have eq (hx : E x H) := (g i hp ⟨x,hx⟩).trans (t i ⟨x,hx⟩ hp)
      exact ⟨fun h => (eq (values D l y.property h).2).mp h,
        fun h => (eq (tr D l _ uh _ (bound p hp x h))).mpr h⟩
    exact fun g p hp x => (g p.val hp x.val).trans (t p x hp).symm
  have wn (i) : E (w i).val N := by
    cases i using Fin.cases with
    | zero => exact pn
    | succ i => simpa [w] using vn i
  obtain ⟨y,yn,hy⟩ := ref q w wn ⟨b,(test b).mpr (by
    intro p hp x
    constructor
    · rintro ⟨z,hz,e⟩
      obtain ⟨_,i,j,pair',ij⟩ := (read ⟨z,tr D l _ b.property _ hz⟩).mp hz
      obtain ⟨rfl,rfl⟩ := (pairEquality E D.z _ _ _ _ _ _ e pair').mp rfl
      exact (correct i j hp).mp ij
    intro wx
    obtain ⟨z,e,_⟩ := pairExists E D.z p x
    have xu := bound p hp x wx
    have za := (ha z).mpr ⟨p,hp,x,xu,e⟩
    exact ⟨z,(read ⟨z,tr D l _ ah _ za⟩).mpr ⟨za,⟨p,tr D l _ ph _ hp⟩,
      ⟨x,tr D l _ uh _ xu⟩,e,(correct ⟨p,tr D l _ ph _ hp⟩ ⟨x,tr D l _ uh _ xu⟩ hp).mpr wx⟩,e⟩)⟩
  exact ⟨y.val,yn,(test y).mp hy⟩

def TestDefinitions (E : A → A → Prop) (C : Atomic.Codes) (L : Names.Codes)
    (P R o k θ N : A) :=
  ∀ H, Core.satisfies E (hLevel 0 1) ![θ,H] → ∀ [Nonempty (Part E H)],
  (∀ {n} (φ : Form (Option (Fin n))) (v : Fin n → A),
    (∀ i, E (v i) N ∧ smallName E P k (v i)) →
    DefinedIn E H P N (fun p x => smallName E P k x ∧
      forces E C P R {y | smallName E P k y} (fun i => i.elim x v)
        (parse φ) Fin.elim0 p)) ∧
  ∀ t S, E t N → smallName E P k t → E S N → Core.satisfies E (memHLevel 0 1) ![S,k] →
    DefinedIn E H P N (fun p x => E x S ∧
      ∃ c, check E L o x c ∧ Atomic.test E C.equal P R t c p)

lemma witnessesOfDefinitions (Z : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (h : setup E K P R o k θ N q) (dec : Specs.JointFoundations.FND02.Decisions.result E C L)
    (defs : TestDefinitions E C L P R o k θ N) :
    witnesses E C L P R o k θ N := by
  obtain ⟨ω,D,_⟩ := regularData Z ac h.2.2.2.1
  obtain ⟨H,l⟩ := level D
  let : Nonempty (Part E H) := ⟨⟨ω,omegaIn D l⟩⟩
  have model := h.2.2.2.2.2.1
  obtain ⟨inc,ref⟩ := reflectsOfModel D l model
  obtain ⟨sm,eq⟩ := defs H ((levelReal D l ![θ,H] 0 1 rfl).mpr rfl)
  obtain ⟨T,ht,th⟩ := h.2.2.2.2.1
  have th' := (l T).mpr ((realH D ![T,θ] 0 1 rfl).mp th)
  obtain ⟨w,d,_⟩ := regularData Z ac h.2.1
  obtain ⟨U,u⟩ := level d
  have et : T = U := (levelReal d u ![k,T] 0 1 rfl).mp ht
  subst T
  constructor
  · intro n φ v hv
    obtain ⟨table,tn,read⟩ := tableOfDefinition D l inc ref model.1 th'
      (fun _ _ x hx => (u x).mpr ((realH d ![x,k] 0 1 rfl).mp hx.1.2)) (sm φ v hv)
    exact labelledOfTable Z ac h dec tn read
  intro t S tn st sn sk
  obtain ⟨table,bn,read⟩ := tableOfDefinition D l inc ref model.1 (inc _ sn)
    (fun _ _ _ hx => hx.1) (eq t S tn st sn sk)
  exact labelledOfTable Z ac h dec bn read

section Domain
variable {H ω U w' : A} [Nonempty (Part E H)]
  (D : Data E θ ω) (l : ∀ x, E x H ↔ good E θ x)
local notation "J" => ed E H
local notation "S" => Part E H

def injForm (a b : α) : Form α :=
  exist (Core.functionGraph v0 (some a) ⊓ MasterProof.injectionF v0 (some a) (some b))

include D l

lemma injAbs (a b : α) (v : α → S) :
    Core.satisfies J (injForm a b) v ↔ injectsInto E (v a).val (v b).val := by
  have gr (f x : Option α) (s : Option α → S) :
      Core.satisfies J (Core.functionGraph f x) s ↔ graphOn E (s f).val (s x).val :=
    (show Core.satisfies J _ s ↔ graphOn J (s f) (s x) from realGraph _ _ _).trans
      (functionAbs D l _ _)
  simp only [injForm,sat_ex,sat_inf,gr,MasterProof.injectionSpec D l,Option.elim]
  constructor
  · rintro ⟨f,g,t,i⟩
    refine ⟨f.val,g,?_,?_⟩
    · intro x y h
      obtain ⟨z,hz,e⟩ := t ⟨x,(values D l f.property h).1⟩ ((g.1.1 x).mpr ⟨y,h⟩)
      exact (g.1.2 x ((g.1.1 x).mpr ⟨y,h⟩)).unique e h ▸ (show E z.val (v b).val from hz)
    intro x y z h e
    exact congrArg Subtype.val (i ⟨x,(values D l f.property h).1⟩
      ⟨y,(values D l f.property e).1⟩ ⟨z,(values D l f.property h).2⟩ ⟨h,e⟩)
  rintro ⟨f,g,r,i⟩
  refine ⟨⟨f,seqIn D l (v b).property (v a).property ⟨g,r⟩⟩,g,?_,?_⟩
  · intro x hx
    obtain ⟨y,e⟩ := (g.1.1 x.val).mp hx
    exact ⟨⟨y,tr D l _ (v b).property _ (r _ _ e)⟩,r _ _ e,e⟩
  exact fun x y z e => Subtype.ext (i _ _ _ e.1 e.2)

def coverForm (x k : α) : Form α :=
  exist (transitiveSet v0 ⊓ Core.subset (some x) v0 ⊓ bex (some k) (injForm v1 v0))

lemma coverAbs (d : Data E k w') (u : ∀ x, E x U ↔ good E k x)
    (uh : E U H) (v : α → S) (x i : α) (hi : (v i).val = k) :
    Core.satisfies J (coverForm x i) v ↔ E (v x).val U := by
  simp only [coverForm,Core.transitiveSet,Core.subset,Core.ball,sat_all,sat_imp,sat_ex,
    sat_inf,sat_bex,memClause,injAbs D l,Option.elim]
  rw [u]
  constructor
  · rintro ⟨b,⟨bt,xb⟩,j,hj,f⟩
    have jk : E j.val k := hi ▸ (show E j.val (v i).val from hj)
    have sj : Hereditary.small E k j.val := by
      obtain ⟨m,⟨hm,_⟩,_⟩ := cardinalExists E d.z d.ac j.val
      refine ⟨m,hm,?_⟩
      rcases (ordinalComparison E d.z m j.val hm.1 (ordMember d.hk.1 jk)).1 with e|e|e
      · exact d.hk.1.1 _ jk _ e
      · exact e.symm ▸ jk
      · have idj := inclusionInjection d.z (show setIncl E j.val j.val from fun _ h => h)
        exact (hm.2.2 _ e (cantorBernstein E d.z _ _ idj idj)).elim
    refine covered d (b := b.val) ?_ ?_ (down d f sj)
    · intro y hy z hz
      have yh := tr D l _ b.property _ hy
      exact bt ⟨y,yh⟩ hy ⟨z,tr D l _ yh _ hz⟩ hz
    exact fun y hy => xb ⟨y,tr D l _ (v x).property _ hy⟩ hy
  rintro ⟨b,hb,j,c,jk⟩
  obtain ⟨bt,xb⟩ := ((closureIff _ _).mp hb).1
  have bu := (u b).mpr (covered d bt (fun _ h => h) ⟨j,c,jk⟩)
  have ji : E j (v i).val := hi.symm ▸ jk
  obtain ⟨f,g,r,inj⟩ := c.2.1
  exact ⟨⟨b,tr D l _ uh _ bu⟩,⟨fun y hy z hz => bt _ hy _ hz,fun y hy => xb _ hy⟩,
    ⟨j,tr D l _ (v i).property _ ji⟩,ji,f,g,fun a y e => (r y).mpr ⟨a,e⟩,inj⟩

lemma innerLevel (d : Data E k w') (u : ∀ x, E x U ↔ good E k x)
    (uh : E U H) (inc : Omega.incl E N H) (ref : Reflects E N H) (kn : E k N) :
    E U N := by
  let p : Form (Option (Fin 1)) := univ ((mem v0 v1).iff (coverForm v0 (s2 0)))
  let v : Fin 1 → S := fun _ => ⟨k,inc _ kn⟩
  have test (y : S) : Core.satisfies J p (fun i => i.elim y v) ↔
      ∀ x : S, E x.val y.val ↔ E x.val U := by
    simp only [p,sat_all,Truth.sat_iff,memClause,Option.elim]
    exact forall_congr' fun x => iff_congr Iff.rfl (coverAbs D l d u uh _ _ _ rfl)
  obtain ⟨y,yn,h⟩ := ref p v (fun _ => kn) ⟨⟨U,uh⟩,(test _).mpr (fun _ => Iff.rfl)⟩
  have e : y.val = U := extSet D.z fun x =>
    ⟨fun a => ((test y).mp h ⟨x,tr D l _ y.property _ a⟩).mp a,
     fun a => ((test y).mp h ⟨x,tr D l _ uh _ a⟩).mpr a⟩
  exact e ▸ yn

lemma nameAbs (U P x : S) (tu : transSet E U.val) (xu : E x.val U.val) :
    isName J P x ↔ isName E P.val x.val := by
  constructor
  · rintro ⟨b,xb,c⟩
    refine ⟨b.val,xb,?_⟩
    intro t ht z hz
    have th := tr D l _ b.property _ ht
    let z' : S := ⟨z,tr D l _ th _ hz⟩
    obtain ⟨s,hs,p,hp,e⟩ := c ⟨t,th⟩ ht z' hz
    exact ⟨s.val,hs,p.val,hp,(pairIff D l _ _ z').mp e⟩
  rintro ⟨b,xb,c⟩
  obtain ⟨a,ha⟩ := cut D.z U.val (fun y => E y b) (mem v0 (some 0)) ![b]
    (fun _ => memClause _ _ _ _)
  have ah := subsetIn D l U.property (a := a) (fun y e => ((ha y).mp e).1)
  refine ⟨⟨a,ah⟩,(ha _).mpr ⟨xu,xb⟩,?_⟩
  intro t ht z hz
  obtain ⟨tu',tb⟩ := (ha t.val).mp ht
  obtain ⟨s,sb,p,hp,e⟩ := c t.val tb z.val hz
  have su := (NameProof.coords tu (tu _ tu' _ hz) e).1
  exact ⟨⟨s,tr D l _ U.property _ su⟩,(ha _).mpr ⟨su,sb⟩,
    ⟨p,tr D l _ P.property _ hp⟩,hp,(pairIff D l _ _ _).mpr e⟩

lemma denseAbs (P R p : S) (F : S → Prop) (G : A → Prop)
    (e : ∀ t : S, E t.val P.val → (F t ↔ G t.val)) :
    Atomic.denseAt J P R F p ↔ Atomic.denseAt E P.val R.val G p.val := by
  constructor
  · intro h q hq qp
    let q' : S := ⟨q,tr D l _ P.property _ hq⟩
    obtain ⟨r,hr,rq,f⟩ := h q' hq ((valueIff D l R q' p).mpr qp)
    exact ⟨r.val,hr,(valueIff D l R r q').mp rq,(e r hr).mp f⟩
  intro h q hq qp
  obtain ⟨r,hr,rq,f⟩ := h q.val hq ((valueIff D l R q p).mp qp)
  let r' : S := ⟨r,tr D l _ P.property _ hr⟩
  exact ⟨r',hr,(valueIff D l R r' q).mpr rq,(e r' hr).mpr f⟩

end Domain
section Tables
open Core.Atomic
variable {U : A}

def Solves (E : A → A → Prop) (P R U : A) (F : Pred A) :=
  ∀ x, E x U → ∀ y, E y U → ∀ p, E p P →
    (F x y p ↔ both (subStep E P R (memberStep E P R F)) x y p)

lemma actualSolves (c : clauses E C P R) :
    Solves E P R U (test E C.equal P R) := by
  intro x _ y _ p hp
  have a : test E C.member P R = memberStep E P R (test E C.equal P R) :=
    funext fun x => funext fun y => funext fun p => propext (c.1 x y p)
  have b : test E C.inclusion P R = subStep E P R (test E C.member P R) :=
    funext fun x => funext fun y => funext fun p => propext (c.2.1 x y p)
  rw [c.2.2 x y p hp,b,a]

lemma childSmaller {x t : A} (h : subname E t x) : Relation.TransGen E t x := by
  obtain ⟨p,z,hz,s,hs,_,_,e⟩ := h
  exact .tail (.tail (.single ((hs t).mpr (.inl rfl))) ((e s).mpr (.inl rfl))) hz

lemma childIn (tu : transSet E U) {x t : A} (xu : E x U) (h : subname E t x) : E t U := by
  obtain ⟨p,z,hz,e⟩ := h
  exact (NameProof.coords tu (tu _ xu _ hz) e).1

lemma subChange {F G : Pred A} {x y p : A}
    (h : ∀ a b, subname E a x → subname E b y → ∀ r, E r P → (F a b r ↔ G a b r)) :
    subStep E P R (memberStep E P R F) x y p ↔
      subStep E P R (memberStep E P R G) x y p := by
  unfold subStep memberStep denseAt
  refine forall_congr' fun a => forall_congr' fun s => forall_congr' fun ha =>
    forall_congr' fun q => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun t => forall_congr' fun _ =>
    forall_congr' fun _ => exists_congr fun r => and_congr_right fun hr =>
    and_congr_right' (exists_congr fun b => exists_congr fun u => and_congr_right fun hb =>
      and_congr_right' (h a b ⟨s,ha⟩ ⟨u,hb⟩ r hr))

lemma uniqueTable (wf : WellFounded E) (tu : transSet E U) {F G : Pred A}
    (f : Solves E P R U F) (g : Solves E P R U G) (x : A) (xu : E x U)
    (y : A) (yu : E y U) (p : A) (hp : E p P) : F x y p ↔ G x y p := by
  let agree := fun a b => ∀ r, E r P → (F a b r ↔ G a b r)
  have aux (a : A) : E a U → ∀ b, E b U → agree a b ∧ agree b a := by
    induction a using wf.transGen.induction with
    | h a ih =>
      intro au b bu
      have ab (r : A) : subStep E P R (memberStep E P R F) a b r ↔
          subStep E P R (memberStep E P R G) a b r :=
        subChange fun i j ia jb =>
          (ih i (childSmaller ia) (childIn tu au ia) j (childIn tu bu jb)).1
      have ba (r : A) : subStep E P R (memberStep E P R F) b a r ↔
          subStep E P R (memberStep E P R G) b a r :=
        subChange fun j i jb ia =>
          (ih i (childSmaller ia) (childIn tu au ia) j (childIn tu bu jb)).2
      constructor
      · intro r hr
        exact (f a au b bu r hr).trans ((and_congr (ab r) (ba r)).trans (g a au b bu r hr).symm)
      intro r hr
      exact (f b bu a au r hr).trans ((and_congr (ba r) (ab r)).trans (g b bu a au r hr).symm)
  exact (aux x xu y yu).1 p hp
end Tables

section Lookup
open Core.Atomic
variable {H ω : A} [Nonempty (Part E H)]
  (D : Data E θ ω) (l : ∀ x, E x H ↔ good E θ x)
local notation "J" => ed E H
local notation "S" => Part E H

def readTable (E : A → A → Prop) (g : A) := Atomic.lookup E (graphValue E g)

include D l
lemma readAbs (g x y p : S) :
    readTable J g x y p ↔ readTable E g.val x.val y.val p.val := by
  constructor
  · rintro ⟨i,d,k,e,h⟩
    exact ⟨i.val,d.val,(pairIff D l _ _ _).mp k,(valueIff D l _ _ _).mp e,h⟩
  rintro ⟨i,d,k,e,h⟩
  obtain ⟨ih,dh⟩ := values D l g.property e
  exact ⟨⟨i,ih⟩,⟨d,dh⟩,(pairIff D l _ _ _).mpr k,(valueIff D l _ _ _).mpr e,h⟩

lemma memAbs (P R g x y p : S) :
    memberStep J P R (readTable J g) x y p ↔
      memberStep E P.val R.val (readTable E g.val) x.val y.val p.val := by
  apply denseAbs D l
  intro r _
  constructor
  · rintro ⟨a,b,h,e,f⟩
    exact ⟨a.val,b.val,(valueIff D l _ _ _).mp h,(valueIff D l _ _ _).mp e,
      (readAbs D l _ _ _ _).mp f⟩
  rintro ⟨a,b,h,e,f⟩
  obtain ⟨ah,bh⟩ := values D l y.property h
  exact ⟨⟨a,ah⟩,⟨b,bh⟩,(valueIff D l _ _ _).mpr h,(valueIff D l _ _ _).mpr e,
    (readAbs D l _ _ _ _).mpr f⟩

lemma subAbs (P R g x y p : S) :
    subStep J P R (memberStep J P R (readTable J g)) x y p ↔
      subStep E P.val R.val (memberStep E P.val R.val (readTable E g.val)) x.val y.val p.val := by
  constructor
  · intro h t s e r hr rp rs
    obtain ⟨th,sh⟩ := values D l x.property e
    let r' : S := ⟨r,tr D l _ P.property _ hr⟩
    exact (memAbs D l P R g ⟨t,th⟩ y r').mp
      (h _ ⟨s,sh⟩ ((valueIff D l _ _ _).mpr e) _ hr
        ((valueIff D l _ _ _).mpr rp) ((valueIff D l _ _ _).mpr rs))
  intro h t s e r hr rp rs
  exact (memAbs D l _ _ _ _ _ _).mpr (h t.val s.val ((valueIff D l _ _ _).mp e) r.val hr
    ((valueIff D l _ _ _).mp rp) ((valueIff D l _ _ _).mp rs))

lemma solvesAbs (P R U g : S) :
    Solves J P R U (readTable J g) ↔ Solves E P.val R.val U.val (readTable E g.val) := by
  unfold Solves both
  simp_rw [readAbs D l,subAbs D l]
  constructor
  · intro h x hx y hy p hp
    exact h ⟨x,tr D l _ U.property _ hx⟩ hx ⟨y,tr D l _ U.property _ hy⟩ hy
      ⟨p,tr D l _ P.property _ hp⟩ hp
  exact fun h x hx y hy p hp => h _ hx _ hy _ hp

omit D l in
lemma tableSolves {F : Pred A} {U : A} (tu : transSet E U) (c : clauses E C P R)
    (e : ∀ x, E x U → ∀ y, E y U → ∀ p, E p P → (F x y p ↔ test E C.equal P R x y p)) :
    Solves E P R U F := by
  intro x hx y hy p hp
  refine (e x hx y hy p hp).trans (((actualSolves c) x hx y hy p hp).trans ?_)
  exact and_congr (subChange fun a b ha hb r hr =>
    (e _ (childIn tu hx ha) _ (childIn tu hy hb) _ hr).symm)
    (subChange fun a b ha hb r hr => (e _ (childIn tu hy ha) _ (childIn tu hx hb) _ hr).symm)

open private AtomicProof.conditionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicForcing

def rowForm (T : Atomic.Test) : ClassRec.Rel 2 :=
  exist (exist (pair v1 v0 (s3 v0) ⊓ univ ((mem v0 (s3 v0)).iff
    (mem v0 (s3 (s2 0)) ⊓ T.relabel ![s3 (s2 0),s3 (s2 1),v2,v1,v0]))))

omit D l in
lemma rowReal (T : Atomic.Test) (i d : A) :
    instanceRel E (rowForm T) ![P,R] i d ↔ ∃ x y, kuratowski E x y i ∧
      ∀ p, E p d ↔ E p P ∧ test E T P R x y p := by
  simp only [instanceRel,rowForm,sat_ex,sat_inf,sat_pair,sat_all,Truth.sat_iff,memClause,
    Option.elim]
  refine exists_congr fun x => exists_congr fun y => and_congr_right' (forall_congr' fun p =>
    iff_congr Iff.rfl (and_congr_right' ?_))
  let _ := interpret E
  unfold test Core.satisfies
  rw [Formula.realize_relabel]
  apply iff_of_eq
  congr 1
  funext j
  fin_cases j <;> rfl

lemma tableExists {U : A} (uh : E U H) (ph : E P H) (tu : transSet E U)
    (c : clauses E C P R) :
    ∃ g, E g H ∧ Solves E P R U (readTable E g) := by
  obtain ⟨a,ha,sa⟩ := SmallNamesProof.productSmall D (sm D l uh) (sm D l uh)
  have total (i : A) (hi : E i a) : ∃! d, instanceRel E (rowForm C.equal) ![P,R] i d := by
    obtain ⟨x,_,y,_,xy⟩ := (ha i).mp hi
    obtain ⟨d,hd⟩ := AtomicProof.conditionSet D.z C.equal P R x y
    refine ⟨d,(rowReal _ _ _).mpr ⟨x,y,xy,hd⟩,?_⟩
    intro b h
    obtain ⟨u,v,e,t⟩ := (rowReal _ _ _).mp h
    obtain ⟨rfl,rfl⟩ := (pairEquality E D.z _ _ _ _ _ _ xy e).mp rfl
    exact extSet D.z fun p => (t p).trans (hd p).symm
  obtain ⟨g,⟨hg,eg⟩,_⟩ := exactGraph E D.z (rowForm C.equal) ![P,R] a total
  refine ⟨g,?_,tableSolves tu c ?_⟩
  · apply close D l (graphSmall D hg sa)
    intro z hz
    obtain ⟨i,hi,d,id'⟩ := hg.2 z hz
    obtain ⟨x,hx,y,hy,e⟩ := (ha i).mp hi
    obtain ⟨_,_,_,t⟩ := (rowReal _ _ _).mp ((eg i d).mp ⟨z,hz,id'⟩).2
    exact kp D l (kp D l (tr D l _ uh _ hx) (tr D l _ uh _ hy) e)
      (subsetIn D l ph (fun p h => ((t p).mp h).1)) id'
  intro x hx y hy p hp
  constructor
  · rintro ⟨i,d,xy,gd,pd⟩
    obtain ⟨u,v,e,t⟩ := (rowReal _ _ _).mp ((eg i d).mp gd).2
    obtain ⟨rfl,rfl⟩ := (pairEquality E D.z _ _ _ _ _ _ xy e).mp rfl
    exact ((t p).mp pd).2
  intro h
  obtain ⟨i,xy,_⟩ := pairExists E D.z x y
  obtain ⟨d,hd⟩ := AtomicProof.conditionSet D.z C.equal P R x y
  exact ⟨i,d,xy,(eg i d).mpr ⟨(ha i).mpr ⟨x,hx,y,hy,xy⟩,
    (rowReal _ _ _).mpr ⟨x,y,xy,hd⟩⟩,(hd p).mpr ⟨hp,h⟩⟩
end Lookup

section LocalCodes
open Core.Atomic
open private AtomicProof.eqF AtomicProof.eqSpec AtomicProof.memF AtomicProof.memSpec
  AtomicProof.subF AtomicProof.subSpec from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicForcing

def solvesForm (P R U g : α) : Form α :=
  ball U (ball (some U) (ball (s2 P)
    ((AtomicProof.eqF none (s3 P) (s3 R) (s3 g) v2 v1 v0).iff
      (AtomicProof.subF none (s3 P) (s3 R) (s3 g) v2 v1 v0 ⊓
       AtomicProof.subF none (s3 P) (s3 R) (s3 g) v1 v2 v0))))

lemma solvesReal (P R U g : α) (v : α → A) :
    Core.satisfies E (solvesForm P R U g) v ↔
      Solves E (v P) (v R) (v U) (readTable E (v g)) := by
  let _ := interpret E
  simp only [Core.satisfies,solvesForm,Core.ball,univClause,Formula.realize_imp,
    Formula.realize_inf,Formula.realize_iff,memReal,AtomicProof.eqSpec,AtomicProof.subSpec,
    Option.elim]
  rfl

def localTest (flag : Bool) : Atomic.Test :=
  exist (exist (Core.transitiveSet v1 ⊓ (mem (s2 2) v1 ⊓ (mem (s2 3) v1 ⊓
    (solvesForm (s2 0) (s2 1) v1 v0 ⊓
    (if flag then AtomicProof.eqF none (s2 0) (s2 1) v0 (s2 2) (s2 3) (s2 4)
     else AtomicProof.memF none (s2 0) (s2 1) v0 (s2 2) (s2 3) (s2 4)))))))

def localCodes : Atomic.Codes := ⟨localTest false,localTest true,localTest true⟩

def evalAtom (flag : Bool) (E : A → A → Prop) (P R : A) (F : Pred A) :=
  if flag then F else memberStep E P R F

lemma localReal (flag : Bool) (P R x y p : A) :
    test E (localTest flag) P R x y p ↔ ∃ U g, transSet E U ∧ E x U ∧ E y U ∧
      Solves E P R U (readTable E g) ∧ evalAtom flag E P R (readTable E g) x y p := by
  have eq (a b c d e f : Option (Option (Fin 5))) (v : Option (Option (Fin 5)) → A) :
      Core.satisfies E (AtomicProof.eqF none a b c d e f) v ↔
        readTable E (v c) (v d) (v e) (v f) := AtomicProof.eqSpec _ _ _ _ _ _ _ _
  have me (a b c d e f : Option (Option (Fin 5))) (v : Option (Option (Fin 5)) → A) :
      Core.satisfies E (AtomicProof.memF none a b c d e f) v ↔
        memberStep E (v a) (v b) (readTable E (v c)) (v d) (v e) (v f) :=
    AtomicProof.memSpec _ _ _ _ _ _ _ _
  cases flag <;> simp only [test,localTest,Core.transitiveSet,Core.subset,Core.ball,
    sat_ex,sat_all,sat_imp,sat_inf,memClause,solvesReal,Option.elim,Bool.false_eq_true,
    ite_false,ite_true,eq,me] <;> rfl

lemma evalCorrect (flag : Bool) (wf : WellFounded E) (c : clauses E C P R)
    {U x y p g : A} (tu : transSet E U) (xu : E x U) (yu : E y U) (hp : E p P)
    (sol : Solves E P R U (readTable E g)) :
    evalAtom flag E P R (readTable E g) x y p ↔ test E (if flag then C.equal else C.member) P R x y p := by
  have eq := uniqueTable wf tu sol (actualSolves c)
  cases flag
  · refine Iff.trans ?_ (c.1 x y p).symm
    change memberStep E P R (readTable E g) x y p ↔ _
    unfold memberStep denseAt
    refine forall_congr' fun q => forall_congr' fun _ => forall_congr' fun _ =>
      exists_congr fun r => and_congr_right fun hr => and_congr_right'
        (exists_congr fun t => exists_congr fun s => and_congr_right fun h =>
          and_congr_right' (eq _ xu _ (childIn tu yu ⟨s,h⟩) _ hr))
  exact eq x xu y yu p hp

variable {H ω : A} [Nonempty (Part E H)]
  (D : Data E θ ω) (l : ∀ x, E x H ↔ good E θ x)
local notation "J" => ed E H
local notation "S" => Part E H
include D l

lemma transAbs (U : S) : transSet J U ↔ transSet E U.val := by
  constructor
  · intro t x hx y hy
    have xh := tr D l _ U.property _ hx
    exact t ⟨x,xh⟩ hx ⟨y,tr D l _ xh _ hy⟩ hy
  exact fun t x hx y hy => t _ hx _ hy

lemma evalAbs (flag : Bool) (P R g x y p : S) :
    evalAtom flag J P R (readTable J g) x y p ↔
      evalAtom flag E P.val R.val (readTable E g.val) x.val y.val p.val := by
  cases flag
  · exact memAbs D l _ _ _ _ _ _
  exact readAbs D l _ _ _ _

lemma localAbs (flag : Bool) (wf : WellFounded E) (P R U x y p : S)
    (c : clauses E C P.val R.val) (tu : transSet E U.val)
    (xu : E x.val U.val) (yu : E y.val U.val) (hp : E p.val P.val) :
    test J (localTest flag) P R x y p ↔
      test E (if flag then C.equal else C.member) P.val R.val x.val y.val p.val := by
  rw [localReal]
  constructor
  · rintro ⟨a,g,ta,xa,ya,sol,v⟩
    exact (evalCorrect flag wf c ((transAbs D l a).mp ta) xa ya hp
      ((solvesAbs D l P R a g).mp sol)).mp ((evalAbs D l flag P R g x y p).mp v)
  intro h
  obtain ⟨g,gh,sol⟩ := tableExists D l U.property P.property tu c
  exact ⟨U,⟨g,gh⟩,(transAbs D l U).mpr tu,xu,yu,(solvesAbs D l _ _ _ _).mpr sol,
    (evalAbs D l _ _ _ _ _ _ _).mpr ((evalCorrect flag wf c tu xu yu hp sol).mpr h)⟩
end LocalCodes

section SmallFormula
variable {H ω U w' : A} [Nonempty (Part E H)]
  (D : Data E θ ω) (l : ∀ x, E x H ↔ good E θ x)
  (d : Data E k w') (u : ∀ x, E x U ↔ good E k x)
local notation "J" => ed E H
local notation "S" => Part E H
include d u

lemma smallIff (P x : A) : smallName E P k x ↔ isName E P x ∧ E x U :=
  and_congr_right' ((realH d ![x,k] 0 1 rfl).trans (u x).symm)

include D l
lemma treeAbs (wf : WellFounded E) (P R : S) (uh : E U H)
    (c : Atomic.clauses E C P.val R.val)
    (v : α → S) (hv : ∀ i, E (v i).val U) {n} (t : Tree α n)
    (b : Fin n → S) (hb : ∀ i, E (b i).val U) (p : S) (hp : E p.val P.val) :
    forces J localCodes P R {x | E x.val U} v t b p ↔
      forces E C P.val R.val {x | smallName E P.val k x} (Subtype.val ∘ v) t
        (Subtype.val ∘ b) p.val := by
  induction t generalizing p with
  | bot => rfl
  | equal x y =>
    have a (i) : E (Sum.elim v b i).val U := by cases i with
      | inl j => exact hv j
      | inr j => exact hb j
    simp only [forces]
    have e (i) : Sum.elim (Subtype.val ∘ v) (Subtype.val ∘ b) i = (Sum.elim v b i).val := by cases i <;> rfl
    rw [e x,e y]
    exact
      localAbs D l true wf P R ⟨U,uh⟩ _ _ p c (tr d u) (a x) (a y) hp
  | member x y =>
    have a (i) : E (Sum.elim v b i).val U := by cases i with
      | inl j => exact hv j
      | inr j => exact hb j
    simp only [forces]
    have e (i) : Sum.elim (Subtype.val ∘ v) (Subtype.val ∘ b) i = (Sum.elim v b i).val := by cases i <;> rfl
    rw [e x,e y]
    exact
      localAbs D l false wf P R ⟨U,uh⟩ _ _ p c (tr d u) (a x) (a y) hp
  | conj t s it is' =>
    simp only [forces]
    exact and_congr (it b hb p hp) (is' b hb p hp)
  | neg t ih =>
    simp only [forces]
    constructor
    · intro h q hq qp f
      let q' : S := ⟨q,tr D l _ P.property _ hq⟩
      exact h q' hq ((valueIff D l _ _ _).mpr qp) ((ih b hb q' hq).mpr f)
    intro h q hq qp f
    exact h _ hq ((valueIff D l _ _ _).mp qp) ((ih b hb q hq).mp f)
  | ex t ih =>
    simp only [forces]
    apply denseAbs D l
    intro r hr
    have more (x : S) (hx : E x.val U) : ∀ i, E (Fin.snoc (α := fun _ => S) b x i).val U := by
      intro i
      cases i using Fin.lastCases with
      | last => simpa using hx
      | cast i => simpa using hb i
    constructor
    · rintro ⟨x,nx,hx,f⟩
      have n := (nameAbs D l ⟨U,uh⟩ P x (tr d u) hx).mp nx
      refine ⟨x.val,n,(smallIff d u _ _).mpr ⟨n,hx⟩,?_⟩
      simpa only [Fin.comp_snoc] using (ih _ (more x hx) r hr).mp f
    rintro ⟨x,nx,hx,f⟩
    have xu := ((smallIff d u _ _).mp hx).2
    let x' : S := ⟨x,tr D l _ uh _ xu⟩
    refine ⟨x',(nameAbs D l ⟨U,uh⟩ P x' (tr d u) xu).mpr nx,xu,
      (ih _ (more x' xu) r hr).mpr ?_⟩
    simpa only [Fin.comp_snoc] using f

open private SyntaxProof.nameAt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingSyntax
open private NameProof.nameCode from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private app from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05

lemma smallDefined (wf : WellFounded E) (inc : Omega.incl E N H)
    (pn : E P N) (rn : E R N) (un : E U N) (c : Atomic.clauses E C P R)
    {n} (φ : Form (Option (Fin n))) (v : Fin n → A)
    (hv : ∀ i, E (v i) N ∧ smallName E P k (v i)) :
    DefinedIn E H P N (fun p x => smallName E P k x ∧
      forces E C P R {y | smallName E P k y} (fun i => i.elim x v) (parse φ) Fin.elim0 p) := by
  let a : S := ⟨P,inc _ pn⟩
  let b : S := ⟨R,inc _ rn⟩
  let z : S := ⟨U,inc _ un⟩
  let w : Fin n → S := fun i => ⟨v i,inc _ (hv i).1⟩
  let s : Fin (n+3) → S := Fin.cons a (Fin.cons b (Fin.cons z w))
  let j : Option (Fin n) → Option (Option (Fin (n+3))) :=
    fun i => i.elim none (fun r => s2 r.succ.succ.succ)
  let m : Form (Option (Option (Option (Fin (n+3))))) := mem v0 (s3 2)
  obtain ⟨f,hf⟩ := forcingFormula.{w} localCodes (parse φ) (s2 0) (s2 1) v1 m j Fin.elim0
  refine ⟨n+3,(mem v0 (s2 2) ⊓ app NameProof.nameCode Fin.elim0 (s2 0) v0) ⊓ f,s,?_,?_⟩
  · intro i
    refine Fin.cases pn (fun i => ?_) i
    simp only [s,Fin.cons_succ]
    refine Fin.cases rn (fun i => ?_) i
    simp only [Fin.cons_succ]
    exact Fin.cases un (fun i => by simpa [w] using (hv i).1) i
  intro p x hp
  let r : Option (Option (Fin (n+3))) → S := fun i => i.elim x (fun t => t.elim p s)
  have vs : r ∘ j = fun i => i.elim x w := by
    funext i
    cases i <;> simp [r,j,s]
  have guard : {y | Core.satisfies J m (fun i => i.elim y r)} = {y : S | E y.val U} := by
    ext y
    exact memClause _ _ _ _
  have nm : Core.satisfies J (app NameProof.nameCode Fin.elim0 (s2 0) v0) r ↔
      isName J a x := SyntaxProof.nameAt _ _ _
  unfold instanceRel
  have mx : Core.satisfies J (mem v0 (s2 2)) r ↔ E x.val U := memClause _ _ _ _
  dsimp only
  rw [sat_inf,sat_inf,mx,nm,hf J r,guard,vs,smallIff d u]
  change (E x.val U ∧ isName J a x) ∧ forces J localCodes a b _ _ _ _ p ↔ _
  by_cases xu : E x.val U
  · rw [nameAbs D l z a x (tr d u) xu,@and_comm (E x.val U) (isName E a.val x.val)]
    apply and_congr_right'
    have hu : ∀ i : Option (Fin n), E (i.elim x w).val U := by
      rintro (_|i)
      · exact xu
      exact ((smallIff d u _ _).mp (hv i).2).2
    rw [treeAbs D l d u wf a b z.property c _ hu _ _ (fun i => i.elim0) p hp]
    have ev : Subtype.val ∘ (fun i : Option (Fin n) => i.elim x w) = fun i => i.elim x.val v := by
      funext i; cases i <;> rfl
    rw [ev,Subsingleton.elim (Subtype.val ∘ (r ∘ Fin.elim0)) (Fin.elim0 : Fin 0 → A)]
  simp [xu]


def testAt (T : Atomic.Test) (P R t c p : α) : Form α := T.relabel ![P,R,t,c,p]

omit D l d u in
lemma testAtReal (T : Atomic.Test) (P R t c p : α) (v : α → A) :
    Core.satisfies E (testAt T P R t c p) v ↔ Atomic.test E T (v P) (v R) (v t) (v c) (v p) := by
  let _ := interpret E
  unfold testAt Atomic.test Core.satisfies
  rw [Formula.realize_relabel]
  apply iff_of_eq
  congr 1
  funext i
  fin_cases i <;> rfl

lemma equalityDefined (wf : WellFounded E) (inc : Omega.incl E N H)
    (pn : E P N) (rn : E R N) (on' : E o N) (uh : E U H) (ou : E o U)
    (law : laws E L) (c : Atomic.clauses E C P R) (t a : A)
    (tn : E t N) (tu : E t U) (an' : E a N) (au : E a U) :
    DefinedIn E H P N (fun p x => E x a ∧
      ∃ y, check E L o x y ∧ Atomic.test E C.equal P R t y p) := by
  let v : Fin 5 → S := ![⟨P,inc _ pn⟩,⟨R,inc _ rn⟩,⟨o,inc _ on'⟩,⟨t,inc _ tn⟩,⟨a,inc _ an'⟩]
  let f : ClassRec.Rel 5 := mem v0 (s2 4) ⊓ exist
    (exist (checksForm v0 (s2 (s2 2)) ⊓ Core.eval v0 v2 v1) ⊓
      testAt (localTest true) (s3 0) (s3 1) (s3 3) v0 v2)
  refine ⟨5,f,v,?_,?_⟩
  · intro i
    fin_cases i
    exact pn
    exact rn
    exact on'
    exact tn
    exact an'
  intro p x hp
  have read : instanceRel J f v p x ↔ E x.val a ∧ ∃ y : S,
      (∃ g : S, Checks E g.val o ∧ graphValue E g.val x.val y.val) ∧
      Atomic.test J (localTest true) (v 0) (v 1) (v 3) y p := by
    simp only [instanceRel,f,sat_inf,memClause,sat_ex,checksReal,sat_eval,
      checksAbs D l,valueIff D l,testAtReal,Option.elim]
    rfl
  rw [read]
  apply and_congr_right
  intro xa
  have xu := tr d u _ au _ xa
  have eq (y : S) (hy : check E L o x.val y.val) :
      Atomic.test J (localTest true) (v 0) (v 1) (v 3) y p ↔
      Atomic.test E C.equal P R t y.val p.val :=
    localAbs D l true wf (v 0) (v 1) ⟨U,uh⟩ (v 3) y p c (tr d u) tu
      (checkInLevel d u law ou _ xu _ hy) hp
  constructor
  · rintro ⟨y,⟨g,hg,e⟩,test⟩
    have hy := checksSound wf D.z law hg _ _ e
    exact ⟨y.val,hy,(eq y hy).mp test⟩
  rintro ⟨y,hy,test⟩
  obtain ⟨g,gh,hg,e⟩ := checkTable D l d u uh law ou
  let y' : S := ⟨y,tr D l _ uh _ (checkInLevel d u law ou _ xu _ hy)⟩
  exact ⟨y',⟨⟨g,gh⟩,hg,(e _ _).mpr ⟨xu,hy⟩⟩,(eq y' hy).mpr test⟩

end SmallFormula

lemma testDefinitions (wf : WellFounded E) (Z : modelsZF E)
    (ac : Core.satisfies E choiceAx default)
    (dec : Specs.JointFoundations.FND02.Decisions.result E C L)
    (h : setup E K P R o k θ N q) :
    TestDefinitions E C L P R o k θ N := by
  obtain ⟨pos,reg,pk,rt,⟨T,ht,th⟩,model,kn,_⟩ := h
  obtain ⟨ω,D,_⟩ := regularData Z ac rt
  obtain ⟨w,d,_⟩ := regularData Z ac reg
  obtain ⟨H,l⟩ := level D
  obtain ⟨U,u⟩ := level d
  have et : T = U := (levelReal d u ![k,T] 0 1 rfl).mp ht
  subst T
  have uh : E U H := (l _).mpr ((realH D ![U,θ] 0 1 rfl).mp th)
  intro H' hh
  have e : H' = H := (levelReal D l ![θ,H'] 0 1 rfl).mp hh
  subst H'
  intro inst
  obtain ⟨inc,ref⟩ := reflectsOfModel D l model
  have top := topInModel D l pos model.1 model.2.1 inc ref
  have un := innerLevel D l d u uh inc ref kn
  have pu : E P U := (u _).mpr ((realH d ![P,k] 0 1 rfl).mp pk)
  constructor
  · intro n φ v hv
    exact smallDefined D l d u wf inc model.1 model.2.1 un (dec.2.1 P R) φ v hv
  intro t a tn st an' ak
  exact equalityDefined D l d u wf inc model.1 model.2.1 top uh (tr d u P pu o pos.2.1)
    dec.1 (dec.2.1 P R) t a tn ((smallIff d u _ _).mp st).2 an'
    ((u a).mpr ((realH d ![a,k] 0 1 rfl).mp ak))

theorem witnessAntichains (wf : WellFounded E) (Z : modelsZF E)
    (ac : Core.satisfies E choiceAx default)
    (dec : Specs.JointFoundations.FND02.Decisions.result E C L)
    (h : setup E K P R o k θ N q) : witnesses E C L P R o k θ N :=
  witnessesOfDefinitions Z ac h dec (testDefinitions wf Z ac dec h)

def Remaining (E : A → A → Prop) (C : Atomic.Codes) (L : Names.Codes) :=
  ∀ K P R o k θ N q, setup E K P R o k θ N q →
    (witnesses E C L P R o k θ N → ∀ d c, liftName E P o k N d → isName E P d →
      check E L o k c →
      forces E C P R Set.univ ![d,c] (parse (assertion K.val)) Fin.elim0 q)

lemma testsOfRemaining (mc : Specs.JointFoundations.FND02.masterCriteria_type.{w})
    (wf : WellFounded E) (Z : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (dec : Specs.JointFoundations.FND02.Decisions.result E C L)
    (rem : Remaining E C L) : Tests E C L := by
  intro K P R o k θ N q h
  have main := rem K P R o k θ N q h
  have wit := witnessAntichains wf Z ac dec h
  refine ⟨wit,fun d c hd nd hc => ⟨main wit d c hd nd hc,?_⟩⟩
  intro S sn sk I s i hi cs ci
  exact intersectionOfClosure mc Z ac h dec wit (checkClosure wf Z ac dec.1 h)
    hd sn sk hi cs ci

open private ambientChoice from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AmbientSets

theorem reduceToRemaining
    (step : ∀ C L, SupportedTruth.{u} C L →
      Specs.JointFoundations.FND02.Decisions.result (A := ZFSet.{u}) Vmem C L →
      Specs.JointFoundations.FND02.SmallNames.ground (A := ZFSet.{u}) Vmem C L →
      (∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M → modelsZF (B M) →
        Core.satisfies (B M) choiceAx default →
        Specs.JointFoundations.FND02.Decisions.result (B M) C L ∧ absolute Vmem L M ∧
        Specs.JointFoundations.FND02.SmallNames.ground (B M) C L ∧
        Specs.JointFoundations.FND02.SmallNames.actual L M) →
      Remaining (A := ZFSet.{u}) Vmem C L ∧
      ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M → modelsZF (B M) →
        Core.satisfies (B M) choiceAx default → Remaining (B M) C L) :
    Specs.JointFoundations.FND02.LiftMaster.liftMaster_type.{u} := by
  apply reduceToTests smallNames
  intro C L sup dec g localFacts
  obtain ⟨a,b⟩ := step C L sup dec g localFacts
  refine ⟨testsOfRemaining masterCriteria ZFSet.mem_wf ExtensionProof.ambient ambientChoice dec a,?_⟩
  intro M _ tr Z ac
  exact testsOfRemaining masterCriteria (InvImage.wf (fun t : ↥M => t.val) ZFSet.mem_wf)
    Z ac (localFacts M tr Z ac).1 (b M tr Z ac)

section Generic
variable {G : Set A}

lemma meetsDecision (Z : modelsZF E) (ord : isPreorder E P R) (gen : genericOver E P R G)
    {F : A → Prop} (rep : represented E P F) :
    (∃ p ∈ G, F p) ∨ ∃ p ∈ G, negative E P R F p := by
  obtain ⟨a,ha⟩ := rep
  let f : Form (Option (Fin 3)) := mem v0 (some 0) ⊔
    ball (some 1) ((Core.eval (s2 2) v0 v1).imp (mem v0 (s2 0)).not)
  have d : FormulaTruth.Decided E P R (fun x => E x a) := by
    apply cut Z P _ f ![a,P,R]
    intro p
    simp only [f,Core.ball,sat_or,sat_all,sat_imp,sat_eval,memClause,sat_not,
      Option.elim,negative,stronger]
    rfl
  obtain ⟨p,pg,h⟩ := FormulaTruth.meet ord gen d
  rcases h with h|h
  · exact .inl ⟨p,pg,((ha p).mp h).2⟩
  exact .inr ⟨p,pg,fun q hq qp f => h q hq qp ((ha q).mpr ⟨hq,f⟩)⟩

lemma throughDense (Z : modelsZF E) (ord : isPreorder E P R) (gen : genericOver E P R G)
    {F : A → Prop} (rep : represented E P F) (qg : q ∈ G)
    (h : Atomic.denseAt E P R F q) : ∃ p ∈ G, F p := by
  rcases meetsDecision Z ord gen rep with a|⟨p,pg,no⟩
  · exact a
  obtain ⟨r,rg,rp,rq⟩ := gen.1.2.2.2 p pg q qg
  obtain ⟨s,hs,sr,f⟩ := h r (gen.1.1 _ rg) rq
  exact (no s hs (ord.2.2.2 _ _ _ hs (gen.1.1 _ rg) (gen.1.1 _ pg) sr rp) f).elim

lemma genericPiece (Z : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (h : setup E K P R o k θ N q) (gen : genericOver E P R G) (qg : q ∈ G)
    {F : A → A → Prop} (lab : labelled E P R θ N F)
    (hit : ∃ p ∈ G, ∃ x, F p x) (mono : ∀ p r x, E p P → E r P → stronger E R r p →
      F p x → F r x) : ∃ x, E x N ∧ ∃ p ∈ G, F p x := by
  obtain ⟨D,b,f,dn,_,_,_,ma,_,gf,yes,no⟩ := lab
  obtain ⟨I,i,pr⟩ := maximalPieces masterCriteria Z ac h D dn ma
  have rep : represented E P (PredenseProof.Down E R I) := by
    apply cut Z P _ (bex (some 0) (Core.eval (s2 1) v1 v0)) ![I,R]
    intro x
    simp only [sat_bex,sat_eval,Option.elim,PredenseProof.Down,stronger]
    rfl
  have dense : Atomic.denseAt E P R (PredenseProof.Down E R I) q := by
    intro p hp pq
    obtain ⟨t,ti,r,hr,rp,rt⟩ := pr.2.2 p hp pq
    exact ⟨r,hr,rp,t,ti,rt⟩
  obtain ⟨r,rg,t,ti,rt⟩ := throughDense Z h.1.1.1 gen rep qg dense
  obtain ⟨td,tn⟩ := (i t).mp ti
  have tg := gen.1.2.2.1 r rg t (pr.1 _ ti) rt
  have tb : E t b := by
    by_contra neg
    obtain ⟨p,pg,x,hx⟩ := hit
    obtain ⟨s,sg,st,sp⟩ := gen.1.2.2.2 t tg p pg
    exact no t td neg s (gen.1.1 _ sg) st ⟨x,mono p s x (gen.1.1 _ pg) (gen.1.1 _ sg) sp hx⟩
  obtain ⟨x,e⟩ := (gf.1.1 t).mp tb
  exact ⟨x,(yes _ _ e).2 tn,t,tg,(yes _ _ e).1⟩

open private SyntaxProof.nameAt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingSyntax
open private NameProof.nameCode from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private app from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05

lemma smallCode (P k : A) : ∃ c : ClassCode A, Core.classSet E c = {x | smallName E P k x} := by
  refine ⟨⟨2,app NameProof.nameCode Fin.elim0 (some 0) v0 ⊓
    SmallNamesProof.memAt v0 (some 1),![P,k]⟩,?_⟩
  ext x
  let _ := interpret E
  exact Formula.realize_inf.trans (and_congr (SyntaxProof.nameAt _ _ _) (SmallNamesProof.memAtReal _ _ _))

variable {Y : Type w} {J : Y → Y → Prop} {V : A → Y → Prop}

structure Evaluation (E : A → A → Prop) [Nonempty A] (C : Atomic.Codes) (P R k : A)
    (G : Set A) (J : Y → Y → Prop) (V : A → Y → Prop) : Prop where
  total : ∀ x, smallName E P k x → ∃ a, V x a
  onto : ∀ a, ∃ x, smallName E P k x ∧ V x a
  atom : ∀ x y a b, smallName E P k x ∧ V x a → smallName E P k y ∧ V y b →
    (a = b ↔ ∃ p ∈ G, Atomic.test E C.equal P R x y p) ∧
    (J a b ↔ ∃ p ∈ G, Atomic.test E C.member P R x y p)

lemma smallTruth (Z : modelsZF E) (ord : isPreorder E P R)
    (cl : Atomic.clauses E C P R) (gen : genericOver E P R G)
    (ev : Evaluation E C P R k G J V)
    {n} (t : Tree α n) (v : α → A) (a : α → Y)
    (va : ∀ i, smallName E P k (v i) ∧ V (v i) (a i))
    (b : Fin n → A) (d : Fin n → Y)
    (bd : ∀ i, smallName E P k (b i) ∧ V (b i) (d i)) :
    ForcingSyntax.truth J a t d ↔ ∃ p ∈ G, forces E C P R {x | smallName E P k x} v t b p := by
  obtain ⟨m,_,e⟩ := AtomicProof.regularity Z ord C cl
  obtain ⟨code,hcode⟩ := smallCode (E := E) P k
  have laws := @forcingLaws.{w} A _ E P R ord C m e {x | smallName E P k x} α
  have sets := @forcingSets.{w} A _ E Z P R C code α
  rw [hcode] at sets
  have mem := gen.1.1
  have dir := gen.1.2.2.2
  have both {n} (b : Fin n → A) (d : Fin n → Y)
      (h : ∀ i, smallName E P k (b i) ∧ V (b i) (d i)) (i : α ⊕ Fin n) :
      smallName E P k (Sum.elim v b i) ∧ V (Sum.elim v b i) (Sum.elim a d i) := by
    cases i with
    | inl j => exact va j
    | inr j => exact h j
  induction t with
  | bot => exact ⟨False.elim,fun ⟨_,_,f⟩ => f⟩
  | equal i j => exact (ev.atom _ _ _ _ (both b d bd i) (both b d bd j)).1
  | member i j => exact (ev.atom _ _ _ _ (both b d bd i) (both b d bd j)).2
  | neg t ih =>
    refine (not_congr (ih b d bd)).trans ?_
    constructor
    · exact fun h => (meetsDecision Z ord gen (sets v t b).1).resolve_left h
    rintro ⟨p,pg,no⟩ ⟨r,rg,yes⟩
    obtain ⟨s,sg,sp,sr⟩ := dir _ pg _ rg
    exact no s (mem _ sg) sp ((laws v t b).1 _ _ (mem _ rg) (mem _ sg) sr yes)
  | conj t u ht hu =>
    refine (and_congr (ht b d bd) (hu b d bd)).trans ?_
    constructor
    · rintro ⟨⟨p,pg,hp⟩,r,rg,hr⟩
      obtain ⟨s,sg,sp,sr⟩ := dir _ pg _ rg
      exact ⟨s,sg,(laws v t b).1 _ _ (mem _ pg) (mem _ sg) sp hp,
        (laws v u b).1 _ _ (mem _ rg) (mem _ sg) sr hr⟩
    exact fun ⟨p,pg,h⟩ => ⟨⟨p,pg,h.1⟩,p,pg,h.2⟩
  | ex t ih =>
    have more (x y) (h : smallName E P k x ∧ V x y) :=
      ih (Fin.snoc b x) (Fin.snoc d y) (by
        intro i
        cases i using Fin.lastCases with
        | last => simpa using h
        | cast i => simpa using bd i)
    rw [ForcingSyntax.truth]
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨x,hx,xy⟩ := ev.onto y
      obtain ⟨p,pg,f⟩ := (more x y ⟨hx,xy⟩).mp hy
      refine ⟨p,pg,?_⟩
      intro r hr rp
      exact ⟨r,hr,ord.2.2.1 r hr,x,hx.1,hx,(laws v t _).1 p r (mem _ pg) hr rp f⟩
    rintro ⟨p,pg,f⟩
    obtain ⟨r,rg,x,_,hx,g⟩ := throughDense Z ord gen ((sets v .bot b).2.2 t) pg f
    obtain ⟨y,xy⟩ := ev.total x hx
    exact ⟨y,(more x y ⟨hx,xy⟩).mpr ⟨r,rg,g⟩⟩

theorem genericWitness [Nonempty Y] (wf : WellFounded E) (Z : modelsZF E)
    (ac : Core.satisfies E choiceAx default)
    (dec : Specs.JointFoundations.FND02.Decisions.result E C L)
    (h : setup E K P R o k θ N q) (gen : genericOver E P R G) (qg : q ∈ G)
    (ev : Evaluation E C P R k G J V) {n} (φ : Form (Option (Fin n))) (a : Fin n → Y)
    (ha : ∀ i, ∃ x, E x N ∧ smallName E P k x ∧ V x (a i))
    (ex : ∃ y, Core.satisfies J φ (fun i => i.elim y a)) :
    ∃ y, (∃ x, E x N ∧ smallName E P k x ∧ V x y) ∧
      Core.satisfies J φ (fun i => i.elim y a) := by
  choose v hv using ha
  have po := h.1.1.1
  have c := dec.2.1 P R
  obtain ⟨rm,_,re⟩ := AtomicProof.regularity Z po C c
  let F := fun p x => smallName E P k x ∧
    forces E C P R {z | smallName E P k z} (fun i => i.elim x v) (parse φ) Fin.elim0 p
  have read (x y) (sx : smallName E P k x) (xy : V x y) :
      Core.satisfies J φ (fun i => i.elim y a) ↔ ∃ p ∈ G, F p x := by
    refine (parseCorrect J φ (fun i => i.elim y a) Fin.elim0).symm.trans ?_
    have m : ∀ i : Option (Fin n), smallName E P k (i.elim x v) ∧ V (i.elim x v) (i.elim y a) := by
      rintro (_|i)
      · exact ⟨sx,xy⟩
      exact (hv i).2
    refine (smallTruth Z po c gen ev (parse φ) _ _ m Fin.elim0 Fin.elim0 (fun i => i.elim0)).trans ?_
    exact exists_congr fun _ => and_congr_right' (and_iff_right sx).symm
  have lab := (witnessAntichains wf Z ac dec h).1 φ v (fun i => ⟨(hv i).1,(hv i).2.1⟩)
  have hit : ∃ p ∈ G, ∃ x, F p x := by
    obtain ⟨y,hy⟩ := ex
    obtain ⟨x,sx,xy⟩ := ev.onto y
    obtain ⟨p,pg,f⟩ := (read x y sx xy).mp hy
    exact ⟨p,pg,x,f⟩
  obtain ⟨x,xn,p,pg,f⟩ := genericPiece Z ac h gen qg lab hit (by
    intro p r x hp hr rp fx
    exact ⟨fx.1,(forcingLaws E P R po C rm re _ _ _ _).1 p r hp hr rp fx.2⟩)
  obtain ⟨y,xy⟩ := ev.total _ f.1
  exact ⟨y,⟨x,xn,f.1,xy⟩,(read x y f.1 xy).mpr ⟨p,pg,f⟩⟩

end Generic

open private TruthProof.transfer from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicTruth

lemma levelMembers (k h : A) (hl : Core.satisfies E (hLevel 0 1) ![k,h]) (y : A) :
    E y h ↔ Core.satisfies E (memHLevel 0 1) ![y,k] := by
  let _ := interpret E
  simp only [Core.satisfies,Core.hLevel,Core.memHLevel,existClause,Formula.realize_inf,
    Core.unordered,univClause,Formula.realize_iff,memReal,Formula.realize_sup,eqReal,
    Core.bex,HProof.tcReal,realCard,Option.elim] at hl ⊢
  exact hl y

lemma elementaryOfWitness (T : A → Prop)
    (tv : ∀ {n} (φ : Form (Option (Fin n))) (v : Fin n → A),
      (∀ i, T (v i)) → (∃ y, Core.satisfies E φ (fun i => i.elim y v)) →
        ∃ y, T y ∧ Core.satisfies E φ (fun i => i.elim y v)) :
    ∀ {n} (φ : TupleForm n) (v : Fin n → Subtype T),
      Core.truth E φ (Subtype.val ∘ v) ↔
        Core.truth (fun x y : Subtype T => E x.val y.val) φ v := by
  let _ := interpret E
  let _ := interpret (fun x y : Subtype T => E x.val y.val)
  let f : Subtype T ↪[JointFoundations.FND02.L] A :=
    { toFun := Subtype.val
      inj' := Subtype.val_injective
      map_fun' := fun g => nomatch g
      map_rel' := fun _ _ => Iff.rfl }
  apply f.isElementary_of_exists
  intro n ψ v a ha
  let j : Empty ⊕ Fin (n+1) → Option (Fin n) :=
    Sum.elim Empty.elim (Fin.lastCases none some)
  let p := ψ.toFormula.relabel j
  let w := f ∘ v
  have read (y : A) : Core.satisfies E p (fun i => i.elim y w) ↔
      ψ.Realize default (Fin.snoc w y : _ → A) := by
    let s := fun i : Option (Fin n) => i.elim y w
    have eq : (s ∘ j) ∘ Sum.inr = (Fin.snoc w y : _ → A) := by
      funext i
      cases i using Fin.lastCases with
      | last => simp [s,j]
      | cast i => simp [s,j]
    exact (Formula.realize_relabel.trans (ψ.realize_toFormula (s ∘ j))).trans
      (by rw [eq,Subsingleton.elim ((s ∘ j) ∘ Sum.inl) (default : Empty → A)])
  obtain ⟨y,ty,hy⟩ := tv p w (fun i => (v i).property) ⟨a,(read a).mpr ha⟩
  exact ⟨⟨y,ty⟩,(read y).mp hy⟩

open private voidEq nextEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

lemma standardNumbers (wf : WellFounded E) (Z : modelsZF E) (ho : Omega.leastInductive E o)
    {D : Machine E o} (law : D.Laws) : Function.Surjective D.ops.num := by
  have aux (x : A) : ∀ h : E x o, ∃ n, D.ops.num n = ⟨x,h⟩ := by
    induction x using wf.induction with
    | h x ih =>
      intro hx
      rcases ((omegaOrder E Z o ho).2 x hx).2.2.1 with h|⟨i,hi,s⟩
      · exact ⟨0,Subtype.ext (voidEq Z law.empty h)⟩
      obtain ⟨n,e⟩ := ih i ((s i).mpr (.inr rfl)) hi
      refine ⟨n+1,?_⟩
      change D.ops.succ (D.ops.num n) = _
      rw [e]
      exact Subtype.ext (nextEq Z (law.next ⟨i,hi⟩) s)
  exact fun x => aux x.val x.property

lemma graphFor (Z : modelsZF E) (K : SyntaxPrograms.{w}) (ho : Omega.leastInductive E o)
    {D : Machine E o} (law : D.Laws) (rep : D.represents K.val)
    (a : A) (ha : ¬ Omega.voidSet E a) :
    ∃ f, Core.Forcing.membershipGraph E a f ∧ Truth.StructureOK E false a f a ∧
      ∀ x y, E x a → E y a → (graphValue E f x y ↔ E x y) := by
  obtain ⟨f,ok,e,_⟩ := setSatGuard E Z o ho D K.val law rep a ha
  refine ⟨f,?_,ok,e⟩
  intro z
  constructor
  · intro hz
    obtain ⟨x,hx,y,hy,p⟩ := ok.2.1 z hz
    exact ⟨x,y,hx,hy,(e _ _ hx hy).mp ⟨z,hz,p⟩,p⟩
  rintro ⟨x,y,hx,hy,xy,p⟩
  obtain ⟨t,ht,r⟩ := (e _ _ hx hy).mpr xy
  exact (pairEquality E Z _ _ _ _ _ _ r p).mpr ⟨rfl,rfl⟩ ▸ ht

theorem internalOfElementary (wf : WellFounded E) (Z : modelsZF E) (K : SyntaxPrograms.{w})
    {a H : A} (inc : Omega.incl E a H) (inh : ¬ Omega.voidSet E a)
    (agree : ∀ {n} (φ : TupleForm n) (v : Fin n → {x : Part E H // E x.val a}),
      Core.truth (ed E H) φ (Subtype.val ∘ v) ↔
        Core.truth (fun x y : {x : Part E H // E x.val a} => E x.val.val y.val.val) φ v) :
    ∃ f g, Core.Forcing.membershipGraph E a f ∧ Core.Forcing.membershipGraph E H g ∧
      Core.satisfies E (Truth.elementary K.val (0 : Fin 4) 1 2 3) ![a,f,H,g] := by
  obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists E Z
  obtain ⟨D,law,rep,_⟩ := K.property E Z o ho
  have ctx : Truth.Context D K.val := ⟨Z,ho,law,rep⟩
  obtain ⟨f,hf,of',ef⟩ := graphFor Z K ho law rep a inh
  obtain ⟨g,hg,og,eg⟩ := graphFor Z K ho law rep H (fun h => inh fun x hx => h x (inc _ hx))
  refine ⟨f,g,hf,hg,(elemReal ctx _ _ _ _ _).mpr ⟨?_,?_⟩⟩
  · refine ⟨of',og,inc,fun x hx => ⟨fun e => (by cases e),fun y hy => ?_⟩⟩
    exact (ef _ _ hx hy).trans (eg _ _ (inc _ hx) (inc _ hy)).symm
  intro c acc s hs
  obtain ⟨i,rfl⟩ := standardNumbers wf Z ho law c
  obtain ⟨φ,hφ,_⟩ := Codes.decode_unique i 0 ((law.accept_num false 0 i).mp acc)
  subst i
  let T := {x : Part E H // E x.val a}
  let _ := interpret (ed E H)
  let _ := interpret (ed E a)
  let _ := interpret (fun x y : T => E x.val.val y.val.val)
  let j : T ↪ₑ[JointFoundations.FND02.L] Part E H := ⟨Subtype.val,fun _ => agree⟩
  let e : Part E a ≃[JointFoundations.FND02.L] T :=
    { toFun := fun x => ⟨⟨x.val,inc _ x.property⟩,x.property⟩
      invFun := fun y => ⟨y.val.val,y.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_fun' := fun g => nomatch g
      map_rel' := fun _ _ => Iff.rfl }
  have vals (n : ℕ) : ∃ x : Part E a, graphValue E s (D.ops.num n).val x.val := by
    obtain ⟨x,hx⟩ := (hs.1.1.1 _).mp (D.ops.num n).property
    exact ⟨⟨x,hs.2 _ _ hx⟩,hx⟩
  choose v hv using vals
  have ht : Omega.finiteSeq E H o s := ⟨hs.1,fun i y hy => inc y (hs.2 i y hy)⟩
  refine (standardSat E Z o ho D K.val law rep a f of' (ed E a)
    (fun x y => ef _ _ x.property y.property) φ id v s hs hv).trans ?_
  refine Iff.trans ?_ (standardSat E Z o ho D K.val law rep H g og (ed E H)
    (fun x y => eg _ _ x.property y.property) φ id (j ∘ e ∘ v) s ht hv).symm
  exact (StrongHomClass.realize_formula e φ (v := v)).symm.trans (j.map_formula φ (e ∘ v)).symm

lemma countIff (v : α → A) (a : α) (Z : modelsZF E) :
    Core.satisfies E (countableSet a) v ↔ atMostCountable E (v a) := by
  refine ⟨countReal v a,?_⟩
  rintro ⟨ω,ho,f,hf,sub',inj⟩
  obtain ⟨t,r,_⟩ := existsRange E Z f
  let _ := interpret E
  simp only [Core.satisfies,countableSet,Core.omegaSet,Core.inductiveSet,Core.ball,Core.bex,
    Core.empty,Core.successor,Core.subset,univClause,existClause,Formula.realize_inf,
    Formula.realize_not,Formula.realize_sup,Formula.realize_imp,Formula.realize_iff,
    memReal,eqReal,realSize,Option.elim]
  refine ⟨ω,ho,t,?_,f,hf,r,inj⟩
  intro y hy
  obtain ⟨x,e⟩ := (r y).mp hy
  exact sub' x y e

lemma countImage (Z : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (po : isPreorder E P R) {a g : A} (cnt : atMostCountable E N)
    (law : laws E L) (cover : ∀ y, E y a → ∃ x, E x N ∧ val E L g x y) :
    atMostCountable E a := by
  obtain ⟨C,_,_,all⟩ := atomicForcing.{w}
  obtain ⟨_,cl,r⟩ := all E Z P R
  obtain ⟨rm,_,re⟩ := r po
  have ctx : Context E C P R :=
    Context.mk Z ((choiceEquivalences E Z).2.2.mpr ac) po ⟨cl,rm,re⟩
  have code : Context.coded E (fun y x => E x N ∧ val E L g x y) := by
    refine ⟨2,mem v0 (s2 0) ⊓ NameProof.useOne L.valF (s2 1) v0 v1,![N,g],?_⟩
    intro y x
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,Formula.realize_inf,memReal,NameProof.oneReal,Option.elim]
    rfl
  obtain ⟨f,hf,e⟩ := Context.select ctx code a cover
  have inj : injectsInto E a N := ⟨f,hf,fun _ _ h => (e _ _ h).1,
    fun _ _ x h h' => ((law.2.2.2.2.1 g).1 x).unique (e _ _ h).2 (e _ _ h').2⟩
  obtain ⟨ω,hω,ct⟩ := cnt
  exact ⟨ω,hω,injectionTrans Z inj ct⟩

open private NameProof.graphDown NameProof.graphUp from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open SmallNamesProof (lift downLift)
section CountLift
variable [Nonempty ↥W] {P R o N : ↥M} {G : ZFSet.{u}}
  (ctx : BasicProof.Context L M P R o.val G W)
include ctx

lemma countLift (Z : modelsZF (B M)) (zw : modelsZF (B W))
    (K : SyntaxPrograms.{u+1}) (ct : atMostCountable (B M) N) :
    atMostCountable (B W) (lift ctx N) := by
  obtain ⟨ω,hω,f,hf,r,i⟩ := ct
  obtain ⟨a,⟨ha,_⟩,_⟩ := omegaExists _ zw
  obtain ⟨D,l,_,_⟩ := K.property _ Z _ hω
  have sub' (n : Codes.Num (B M) ω) : (B W) (lift ctx n.val) a := by
    obtain ⟨j,rfl⟩ := standardNumbers (InvImage.wf (fun t : ↥M => t.val) ZFSet.mem_wf) Z hω l n
    induction j with
    | zero =>
      obtain ⟨z,hz,e⟩ := ha.1.1
      have v : Omega.voidSet (B W) (lift ctx D.ops.zero.val) := by
        intro y h
        obtain ⟨b,hb,_⟩ := downLift ctx h
        exact l.empty b hb
      exact voidEq zw e v ▸ hz
    | succ j ih =>
      obtain ⟨z,hz,e⟩ := ha.1.2 _ ih
      have v : Omega.nextSet (B W) (lift ctx (D.ops.num j).val)
          (lift ctx (D.ops.succ (D.ops.num j)).val) := by
        intro y
        constructor
        · intro h
          obtain ⟨b,hb,rfl⟩ := downLift ctx h
          rcases (l.next _ b).mp hb with h|h
          · exact .inl h
          exact .inr (congrArg (lift ctx) h)
        rintro (h|rfl)
        · obtain ⟨b,hb,rfl⟩ := downLift ctx h
          exact (l.next _ b).mpr (.inl hb)
        exact (l.next _ _).mpr (.inr rfl)
      exact nextEq zw e v ▸ hz
  have graph := (ExternalGround.groundFunction W ctx.tw (lift ctx f) (lift ctx N)).mpr
    ((ExternalGround.groundFunction M ctx.tr _ _).mp hf)
  have pull {x y : ↥W} (h : graphValue (B W) (lift ctx f) x y) :
      ∃ s t : ↥M, x = lift ctx s ∧ y = lift ctx t ∧ graphValue (B M) f s t := by
    obtain ⟨sx,sy,h'⟩ := NameProof.graphDown ctx.tr (x := f) (s := x.val) (p := y.val)
      (NameProof.graphUp ctx.tw (x := lift ctx f) (s := x) (p := y) h)
    exact ⟨_,_,rfl,rfl,h'⟩
  refine ⟨a,ha,lift ctx f,graph,?_,?_⟩
  · intro x y h
    obtain ⟨s,t,_,rfl,e⟩ := pull h
    exact sub' ⟨t,r s t e⟩
  intro x y z h g
  obtain ⟨s,t,rfl,rfl,e⟩ := pull h
  obtain ⟨b,c,rfl,eq,j⟩ := pull g
  have tc : t = c := Subtype.ext (congrArg (fun z : ↥W => z.val) eq)
  subst c
  exact congrArg (lift ctx) (i s b t e j)
end CountLift

section Actual
variable [Nonempty ↥W] {P R o k N θ q : ↥M} {G : ZFSet.{u}}
  {K : SyntaxPrograms.{u+1}}

lemma evaluationOn (sup : SupportedTruth.{u} C L)
    (Z : modelsZF (B M)) (ctx : BasicProof.Context L M P R o.val G W)
    (nm : ∀ x : ↥M, isName (B M) P x ↔ Nm L P x)
    (H : ↥W) (lev : ∀ y : ↥W, (B W) y H ↔
      ∃ x : ↥M, smallName (B M) P k x ∧ Ev L G x y) :
    Evaluation (B M) C P R k {p | p.val ∈ G} (ed (B W) H)
      (fun t y => Ev L G t y.val) := by
  constructor
  · intro x hx
    obtain ⟨y,e⟩ := ctx.value ((nm x).mp hx.1)
    exact ⟨⟨y,(lev y).mpr ⟨x,hx,e⟩⟩,e⟩
  · exact fun y => (lev y.val).mp y.property
  intro x y a b ha hb
  have th (φ : TupleForm 2) :
      Core.satisfies (B W) φ ![a.val,b.val] ↔
        ∃ p : ↥M, p.val ∈ G ∧ forces (B M) C P R Set.univ ![x,y] (parse φ) Fin.elim0 p := by
    obtain ⟨_,s,z,t⟩ := sup φ
    exact ctx.truth (t M ctx.tr (fun σ h => Z σ (z h))).2 ![x,y] ![a.val,b.val]
      (by intro i; fin_cases i; exact (nm x).mp ha.1.1; exact (nm y).mp hb.1.1)
      (by intro i; fin_cases i; exact ha.2; exact hb.2)
  constructor
  · exact Subtype.ext_iff.trans ((show Core.satisfies (B W) (Core.eq 0 1) ![a.val,b.val] ↔
      a.val = b.val from sat_eq _ _ _).symm.trans (th (Core.eq 0 1)))
  exact (show Core.satisfies (B W) (mem 0 1) ![a.val,b.val] ↔
    (B W) a.val b.val from memClause _ _ _ _).symm.trans (th (mem 0 1))

/-- The external Tarski–Vaught test on the actual extension level. -/
theorem actualWitness (sup : SupportedTruth.{u} C L)
    (Z : modelsZF (B M)) (ac : Core.satisfies (B M) choiceAx default)
    (dec : Specs.JointFoundations.FND02.Decisions.result (B M) C L)
    (ab : absolute Vmem L M) (act : Specs.JointFoundations.FND02.SmallNames.actual L M)
    (h : setup (B M) K P R o k θ N q) (ctx : BasicProof.Context L M P R o.val G W)
    (qg : q.val ∈ G) (H : ↥W) [Nonempty (Part (B W) H)]
    (levelH : Core.satisfies (B W) (hLevel 0 1) ![⟨k.val,ctx.inc k.property⟩,H]) :
    let lifted := fun y : Part (B W) H => ∃ x : ↥M,
      (B M) x N ∧ smallName (B M) P k x ∧ Ev L G x y.val
    ∀ {n} (φ : Form (Option (Fin n))) (v : Fin n → Part (B W) H),
      (∀ i, lifted (v i)) →
      (∃ y, Core.satisfies (ed (B W) H) φ (fun i => i.elim y v)) →
        ∃ y, lifted y ∧ Core.satisfies (ed (B W) H) φ (fun i => i.elim y v) := by
  obtain ⟨U,hu,hk,_,small⟩ := act P R o k h.1 h.2.1 h.2.2.1 G ctx.gen
  have e : U = W := ZFSet.ext fun y => (hu y).trans (ctx.ext y).symm
  subst U
  have lev (y : ↥W) : (B W) y H ↔ ∃ x : ↥M, smallName (B M) P k x ∧ Ev L G x y :=
    (levelMembers _ _ levelH y).trans (small y)
  have ev := evaluationOn sup Z ctx (fun x => (dec.1.1 P x).symm.trans (ab.1 P x)) H lev
  have gen := (TruthProof.transfer ctx.tr P R o.val G ctx.pos ctx.gen).2
  intro lifted n φ v hv ex
  exact genericWitness (InvImage.wf (fun t : ↥M => t.val) ZFSet.mem_wf) Z ac dec h gen qg
    ev φ v hv ex
theorem actualElementary (sup : SupportedTruth.{u} C L)
    (Z : modelsZF (B M)) (ac : Core.satisfies (B M) choiceAx default)
    (dec : Specs.JointFoundations.FND02.Decisions.result (B M) C L)
    (ab : absolute Vmem L M) (act : Specs.JointFoundations.FND02.SmallNames.actual L M)
    (h : setup (B M) K P R o k θ N q) (ctx : BasicProof.Context L M P R o.val G W)
    (qg : q.val ∈ G) (H : ↥W) [Nonempty (Part (B W) H)]
    (levelH : Core.satisfies (B W) (hLevel 0 1) ![⟨k.val,ctx.inc k.property⟩,H]) :
    let lifted := fun y : Part (B W) H => ∃ x : ↥M,
      (B M) x N ∧ smallName (B M) P k x ∧ Ev L G x y.val
    ∀ {n} (φ : TupleForm n) (v : Fin n → Subtype lifted),
      Core.truth (ed (B W) H) φ (Subtype.val ∘ v) ↔
        Core.truth (fun x y : Subtype lifted => (B W) x.val.val y.val.val) φ v := by
  intro lifted
  exact elementaryOfWitness lifted (actualWitness sup Z ac dec ab act h ctx qg H levelH)

def LocalFacts (C : Atomic.Codes) (L : Names.Codes) :=
  ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M → modelsZF (B M) →
    Core.satisfies (B M) choiceAx default →
    Specs.JointFoundations.FND02.Decisions.result (B M) C L ∧ absolute Vmem L M ∧
    Specs.JointFoundations.FND02.SmallNames.ground (B M) C L ∧
    Specs.JointFoundations.FND02.SmallNames.actual L M

lemma actualAssertion (sup : SupportedTruth.{u} C L) (localF : LocalFacts.{u} C L)
    (Z : modelsZF (B M)) (ac : Core.satisfies (B M) choiceAx default)
    (h : setup (B M) K P R o k θ N q) (ctx : BasicProof.Context L M P R o.val G W)
    (qg : q.val ∈ G) (gw : G ∈ W) (a : ↥W)
    (read : ∀ y, y ∈ a.val ↔ ∃ x : ↥M, (B M) x N ∧ smallName (B M) P k x ∧ val Vmem L G x.val y) :
    Core.satisfies (B W) (assertion K.val) ![a,lift ctx k] := by
  obtain ⟨dec,ab,_,act⟩ := localF M ctx.tr Z ac
  obtain ⟨T,tl,pres,_⟩ := extensionTheorem.{u}
  obtain ⟨zw,aw⟩ := (pres M ctx.tr Z).2 P R o.val G ctx.pos ctx.gen W
    (Preservation.changeExt ctx.law tl (M := M) (P := P.val) (G := G) ctx.ext)
  have zw' : modelsZF (B W) := zw
  obtain ⟨dw,bw,_,_⟩ := localF W ctx.tw zw' (aw ac)
  have pos := (ExternalGround.groundPoset W ctx.tw (lift ctx P) (lift ctx R)
    (lift ctx o)).mpr ctx.pos
  have cnt := countLift ctx Z zw' K h.2.2.2.2.2.1.2.2.1
  have ca : atMostCountable (B W) a := by
    apply countImage zw' (aw ac) pos.1.1 (g := ⟨G,gw⟩) cnt dw.1
    intro y hy
    obtain ⟨x,xn,_,v⟩ := (read y.val).mp hy
    exact ⟨lift ctx x,xn,(bw.2.2.2.1 _ _ _).mpr v⟩
  obtain ⟨U,hu,hk,reg,small⟩ := act P R o k h.1 h.2.1 h.2.2.1 G ctx.gen
  have e : U = W := ZFSet.ext fun y => (hu y).trans (ctx.ext y).symm
  subst U
  obtain ⟨ω,D,_⟩ := regularData zw' (aw ac) (θ := lift ctx k) reg
  obtain ⟨H,l⟩ := level D
  let : Nonempty (Part (B W) H) := ⟨⟨ω,omegaIn D l⟩⟩
  have lh : Core.satisfies (B W) (hLevel 0 1) ![lift ctx k,H] :=
    (levelReal D l _ _ _ rfl).mpr rfl
  have inc : Omega.incl (B W) a H := by
    intro y hy
    obtain ⟨x,_,sx,v⟩ := (read y.val).mp hy
    exact (levelMembers _ _ lh y).mpr ((small y).mpr ⟨x,sx,v⟩)
  have tv := actualWitness sup Z ac dec ab act h ctx qg H lh (n := 0)
  have inh : ¬ Omega.voidSet (B W) a := by
    obtain ⟨y,⟨x,xn,sx,v⟩,_⟩ := tv ⊤ Fin.elim0 (fun i => i.elim0)
      ⟨⟨ω,omegaIn D l⟩,by let _ := interpret (ed (B W) H); simp [Core.satisfies]⟩
    exact fun empty => empty _ ((read _).mpr ⟨x,xn,sx,v⟩)
  have eq : (fun y : Part (B W) H => ∃ x : ↥M,
      (B M) x N ∧ smallName (B M) P k x ∧ Ev L G x y.val) =
      (fun y => (B W) y.val a) := funext fun y => propext (read y.val.val).symm
  obtain ⟨f,g,hf,hg,el⟩ := internalOfElementary (E := B W)
    (InvImage.wf (fun t : ↥W => t.val) ZFSet.mem_wf) zw' K inc inh (by
      rw [← eq]
      exact actualElementary sup Z ac dec ab act h ctx qg H lh)
  obtain ⟨oo,⟨ho,_⟩,_⟩ := omegaExists _ zw'
  obtain ⟨m,laws',rep,_⟩ := K.property _ zw' oo ho
  have c : Truth.Context m K.val := ⟨zw',ho,laws',rep⟩
  simp only [assertion,elementaryIn,sat_inf,sat_ex,graphReal,elemReal c,Option.elim]
  exact ⟨(countIff _ _ zw').mpr ca,H,(levelTuple _ _ _).mpr lh,f,hf,g,hg,
    (elemReal c _ _ _ _ _).mp el⟩

lemma countableGround (sup : SupportedTruth.{u} C L) (localF : LocalFacts.{u} C L)
    (law : laws (M := ZFSet.{u}) Vmem L) (tr : transSet Vmem M) (cnt : Countable ↥M)
    (Z : modelsZF (B M)) (ac : Core.satisfies (B M) choiceAx default) :
    Remaining (B M) C L := by
  intro K P R o k θ N q h _ d c hd nd hc
  obtain ⟨dec,ab,_,_⟩ := localF M tr Z ac
  have pos := (ExternalGround.groundPoset M tr P R o).mp h.1
  obtain ⟨_,s,z,t⟩ := sup (assertion K.val)
  obtain ⟨ex,fc⟩ := t M tr (fun σ hs => Z σ (z hs))
  have ev := NameProof.evaluate ExtensionProof.ambient law
  have ck := (ab.2.1 o k c).mp hc
  have nm (x) := (dec.1.1 P x).symm.trans (ab.1 P x)
  have nv : ∀ i, Nm L P ((![d,c] : Fin 2 → ↥M) i) := by
    intro i
    fin_cases i
    · exact (nm d).mp nd
    exact ev.1 _ _ pos.2.1 _ _ ck
  apply ((fc P R o.val pos ![d,c] nv).2.2.2 cnt q h.2.2.2.2.2.2.2.1).mpr
  intro G gen qg
  obtain ⟨U,ext,tw,inc,gw,_⟩ := ex _ _ _ G P.property R.property pos gen.1
  let : Nonempty ↥U := ⟨⟨G,gw⟩⟩
  obtain ⟨T,zt,ct⟩ := closedSupport.{u}
  have ctx : BasicProof.Context L M P R o.val G U :=
    ⟨tr,ct M tr (fun σ hs => Z σ (zt hs)),law,pos,gen,ext,tw,inc⟩
  obtain ⟨_,a,va,read⟩ := evalLift ctx nm hd
  refine ⟨U,ext,![a,lift ctx k],?_,actualAssertion sup localF Z ac h ctx qg gw a read⟩
  intro i
  fin_cases i
  · exact va
  exact (ev.2.2.1 _ _ _ _ pos gen.1).1 _ _ ck

end Actual

section Transfer
open private NameProof.pairReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private DecisionProof.posF DecisionProof.posReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalDecisions
open private SyntaxProof.nameAt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingSyntax
open private NameProof.nameCode from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private app from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05

def denseForm (P R D : α) : Form α :=
  Core.subset D P ⊓ ball P (bex (some D) (Core.eval (s2 R) v0 v1))

def openForm (P R D : α) : Form α :=
  Core.subset D P ⊓ univ (univ ((mem v1 (s2 D)).imp
    ((mem v0 (s2 P)).imp ((Core.eval (s2 R) v0 v1).imp (mem v0 (s2 D))))))

def compatForm (P R x y : α) : Form α :=
  bex P (Core.eval (some R) v0 (some x) ⊓ Core.eval (some R) v0 (some y))

def predenseForm (P R I q : α) : Form α :=
  Core.subset I P ⊓ (mem q P ⊓ ball P ((Core.eval (some R) v0 (some q)).imp
    (bex (some I) (compatForm (s2 P) (s2 R) v1 v0))))

def masterForm (P R N q : α) : Form α :=
  mem q P ⊓ ball N ((denseForm (some P) (some R) v0).imp
    ((openForm (some P) (some R) v0).imp (exist
      (univ ((mem v0 v1).iff (mem v0 v2 ⊓ mem v0 (s3 N))) ⊓
        predenseForm (s2 P) (s2 R) v0 (s2 q)))))

lemma masterReal (P R N q : α) (v : α → A) :
    Core.satisfies E (masterForm P R N q) v ↔ master E (v P) (v R) (v N) (v q) := by
  simp only [masterForm,denseForm,openForm,predenseForm,compatForm,Core.subset,Core.ball,
    sat_inf,sat_imp,sat_all,sat_ex,sat_bex,Truth.sat_iff,memClause,sat_eval,Option.elim,
    master,dense,isOpen,predenseBelow,compatible,stronger,Omega.incl]

def modelForm (T : Truth.Programs) (P R θ N : α) : Form α :=
  mem P N ⊓ (mem R N ⊓ (countableSet N ⊓ exist (exist (exist
    (hLevel (s3 θ) v2 ⊓ (memGraph (s3 N) v1 ⊓
      (memGraph v2 v0 ⊓ Truth.elementary T (s3 N) v1 v2 v0)))))))

lemma modelReal (Z : modelsZF E) (K : SyntaxPrograms.{w}) (P R θ N : α) (v : α → A) :
    Core.satisfies E (modelForm K.val P R θ N) v ↔
      properModel E K (v P) (v R) (v θ) (v N) := by
  obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists E Z
  obtain ⟨m,laws',rep,_⟩ := K.property _ Z o ho
  have c : Truth.Context m K.val := ⟨Z,ho,laws',rep⟩
  simp only [modelForm,sat_inf,sat_ex,memClause,countIff _ _ Z,graphReal,elemReal c,
    Option.elim,properModel]
  refine and_congr_right' (and_congr_right' (and_congr_right' (exists_congr fun H =>
    exists_congr fun f => exists_congr fun g => and_congr (levelTuple _ _ _) ?_)))
  rfl

def liftForm (P o k N d : α) : Form α :=
  univ ((mem v0 (some d)).iff (exist
    (mem v0 (s2 N) ⊓ ((app NameProof.nameCode Fin.elim0 (s2 P) v0 ⊓
      SmallNamesProof.memAt v0 (s2 k)) ⊓ pair v0 (s2 o) v1))))

lemma liftReal (P o k N d : α) (v : α → A) :
    Core.satisfies E (liftForm P o k N d) v ↔ liftName E (v P) (v o) (v k) (v N) (v d) := by
  let _ := interpret E
  simp only [Core.satisfies,liftForm,univClause,Formula.realize_iff,Formula.realize_inf,
    existClause,memReal,SyntaxProof.nameAt,SmallNamesProof.memAtReal,NameProof.pairReal,
    Option.elim,liftName,smallName]

def setupForm (T : Truth.Programs) (P R o k θ N q : α) : Form α :=
  DecisionProof.posF P R o ⊓ (SmallNamesProof.regAt k ⊓ (SmallNamesProof.memAt P k ⊓
   (SmallNamesProof.regAt θ ⊓ (exist (hLevel (some k) v0 ⊓ SmallNamesProof.memAt v0 (some θ)) ⊓
   (modelForm T P R θ N ⊓ (mem k N ⊓ masterForm P R N q))))))

lemma setupReal (Z : modelsZF E) (K : SyntaxPrograms.{w}) (P R o k θ N q : α) (v : α → A) :
    Core.satisfies E (setupForm K.val P R o k θ N q) v ↔
      setup E K (v P) (v R) (v o) (v k) (v θ) (v N) (v q) := by
  have reg (i : α) : Core.satisfies E (SmallNamesProof.regAt i) v ↔
      Core.satisfies E (regularUncountable 0) ![v i] := by
    let _ := interpret E
    unfold SmallNamesProof.regAt Core.satisfies
    rw [Formula.realize_relabel]
    apply iff_of_eq
    congr 1
    funext j; fin_cases j; rfl
  have ma {β : Type} (x i : β) (s : β → A) :
      Core.satisfies E (SmallNamesProof.memAt x i) s ↔
        Core.satisfies E (memHLevel 0 1) ![s x,s i] := SmallNamesProof.memAtReal _ _ _
  have pos : Core.satisfies E (DecisionProof.posF P R o) v ↔
      isForcing E (v P) (v R) (v o) := DecisionProof.posReal _ _ _ _
  simp only [setupForm,sat_inf,sat_ex,pos,reg,ma,modelReal Z K,masterReal,memClause,
    Option.elim,setup]
  exact and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right'
    (and_congr_left' (exists_congr fun _ => and_congr_left' (levelTuple _ _ _))))))

open private LocalTest.hull LocalTest.collapse from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.LocalTest

/-- Use the external well-founded membership relation and the elementary hull
construction of the local test. This also works for the ambient ZFSet type. -/
lemma localGround {X : Type (u+1)} [Nonempty X] {r : X → X → Prop}
    (wf : WellFounded r) (Z : modelsZF r) (ac : Core.satisfies r choiceAx default)
    {n} (v : Fin n → X) :
    ∃ M : ZFSet.{u}, ∃ _ : Nonempty ↥M, transSet Vmem M ∧ Countable ↥M ∧
      modelsZF (B M) ∧ Core.satisfies (B M) choiceAx default ∧
      ∃ b : Fin n → ↥M, ∀ φ : TupleForm n, Core.satisfies (B M) φ b ↔ Core.satisfies r φ v := by
  let _ := interpret r
  obtain ⟨H,hc,hn,hv⟩ := LocalTest.hull v
  let s : H → H → Prop := fun x y => r x.val y.val
  have ext : ∀ x y, (∀ z, s z x ↔ s z y) → x = y := by
    apply (extensionalitySemantics s).mp
    apply (H.subtype.map_formula Core.extensionalityAx default).mp
    rw [Unique.eq_default (H.subtype ∘ (default : Empty → H))]
    exact Z _ (by simp [Core.ZF])
  obtain ⟨M,tm,e,he⟩ := LocalTest.collapse s (InvImage.wf (fun x : H => x.val) wf) ext
  let _ := interpret (B M)
  let iso : H ≃[JointFoundations.FND02.L] ↥M :=
    { toEquiv := e
      map_fun' := fun f => nomatch f
      map_rel' := fun R w => he (w (Fin.cast R.down.symm 0)) (w (Fin.cast R.down.symm 1)) }
  let _ : Nonempty ↥M := hn.map e
  have read {β : Type} (φ : Form β) (a : β → H) :
      Core.satisfies (B M) φ (e ∘ a) ↔ Core.satisfies r φ (H.subtype ∘ a) :=
    (StrongHomClass.realize_formula iso φ (v := a)).trans (H.subtype.map_formula φ a).symm
  have sent (σ : JointFoundations.FND02.L.Sentence) :
      Core.satisfies (B M) σ default ↔ Core.satisfies r σ default := by
    have h := read σ default
    rwa [Unique.eq_default (e ∘ (default : Empty → H)),
      Unique.eq_default (H.subtype ∘ (default : Empty → H))] at h
  let a : Fin n → H := fun i => ⟨v i,hv i⟩
  exact ⟨M,inferInstance,tm,e.symm.injective.countable,fun σ h => (sent σ).mpr (Z σ h),
    (sent _).mpr ac,e ∘ a,fun φ => read φ a⟩

lemma transferRemaining (sup : SupportedTruth.{u} C L) (localF : LocalFacts.{u} C L)
    (law : laws (M := ZFSet.{u}) Vmem L)
    {X : Type (u+1)} [Nonempty X] {r : X → X → Prop} (wf : WellFounded r)
    (Z : modelsZF r) (ac : Core.satisfies r choiceAx default) :
    Remaining r C L := by
  intro K P R o k θ N q h _ d c hd nd hc
  let v : Fin 9 → X := ![P,R,o,k,θ,N,q,d,c]
  obtain ⟨M,inst,tm,cnt,zm,am,b,read⟩ := localGround wf Z ac v
  have hm : setup (B M) K (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) :=
    (setupReal zm K _ _ _ _ _ _ _ b).mp
      ((read _).mpr ((setupReal Z K 0 1 2 3 4 5 6 v).mpr h))
  have dm : liftName (B M) (b 0) (b 2) (b 3) (b 5) (b 7) :=
    (liftReal _ _ _ _ _ b).mp ((read _).mpr ((liftReal 0 2 3 5 7 v).mpr hd))
  have nm : isName (B M) (b 0) (b 7) := by
    let _ := interpret (B M)
    let _ := interpret r
    exact (SyntaxProof.nameAt 0 7 b).mp ((read _).mpr ((SyntaxProof.nameAt 0 7 v).mpr nd))
  have cm : check (B M) L (b 2) (b 3) (b 8) := by
    let _ := interpret (B M)
    let _ := interpret r
    exact (NameProof.oneReal L.checkF 2 3 8 b).mp
      ((read _).mpr ((NameProof.oneReal L.checkF 2 3 8 v).mpr hc))
  have wit := witnessAntichains (E := B M)
    (InvImage.wf (fun t : ↥M => t.val) ZFSet.mem_wf) zm am (localF M tm zm am).1 hm
  have result := countableGround sup localF law tm cnt zm am K _ _ _ _ _ _ _ hm wit _ _ dm nm cm
  obtain ⟨f,hf⟩ := forcingFormula.{u+1} C (parse (assertion K.val))
    (0 : Fin 9) 1 6 ⊤ ![7,8] Fin.elim0
  have test {Y : Type (u+1)} [Nonempty Y] (e : Y → Y → Prop) (a : Fin 9 → Y) :
      Core.satisfies e f a ↔ forces e C (a 0) (a 1) Set.univ ![a 7,a 8]
        (parse (assertion K.val)) Fin.elim0 (a 6) := by
    have e1 : a ∘ ![7,8] = ![a 7,a 8] := by funext i; fin_cases i <;> rfl
    have e2 : {x | Core.satisfies e (⊤ : Form (Option (Fin 9))) (fun i => i.elim x a)} =
        Set.univ := by
      let _ := interpret e
      ext
      simp [Core.satisfies]
    have t := hf e a
    rwa [e1,e2,Subsingleton.elim (a ∘ (Fin.elim0 : Fin 0 → Fin 9)) (Fin.elim0 : Fin 0 → Y)] at t
  exact (test r v).mp ((read f).mp ((test (B M) b).mpr result))
end Transfer

end LiftProof

open private ambientChoice from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AmbientSets

theorem liftMaster : Specs.JointFoundations.FND02.LiftMaster.liftMaster_type.{u} := by
  apply LiftProof.reduceToRemaining
  intro C L sup dec _ localF
  exact ⟨LiftProof.transferRemaining sup localF dec.1 ZFSet.mem_wf ExtensionProof.ambient ambientChoice,
    fun M _ _ Z ac => LiftProof.transferRemaining sup localF dec.1
      (InvImage.wf (fun t : ↥M => t.val) ZFSet.mem_wf) Z ac⟩

end JointFoundations.FND02

namespace JointFoundations.FND02
open Core Core.Forcing Core.Names Core.ForcingSyntax Codes Codes.Grid
open Specs.JointFoundations.FND02.LiftMaster
open Specs.JointFoundations.FND02.SmallNames (smallName)
open SmallNamesProof (Refinement)
open HProof
namespace LiftProof
variable {A : Type w} [Nonempty A] {E : A → A → Prop} {α : Type}
  {P R S o t k θ N q : A} {K : SyntaxPrograms.{w}} {L : Names.Codes} {C : Atomic.Codes}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "s2" a:max => some (some a)
local notation "s3" a:max => some (some (some a))

/-- Bounded description of a refinement, with a freely chosen greatest element. -/
def refinementForm (P R S : α) : Form α :=
  Core.subset S R ⊓
  ball P (Core.eval (some S) v0 v0) ⊓
  ball P (ball (some P) (ball (s2 P)
    ((Core.eval (s3 S) v2 v1).imp ((Core.eval (s3 S) v1 v0).imp
      (Core.eval (s3 S) v2 v0))))) ⊓
  ball P (ball (some P) ((Core.eval (s2 S) v1 v0).imp
    ((Core.eval (s2 S) v0 v1).imp (Core.eq v1 v0)))) ⊓
  bex P (ball (some P) (Core.eval (s2 S) v0 v1)) ⊓
  ball P (ball (some P) ((Core.eval (s2 R) v1 v0).imp (bex (s2 P)
    (Core.eval (s3 R) v2 v0 ⊓ Core.eval (s3 S) v0 v2 ⊓ Core.eval (s3 S) v0 v1))))

lemma refinementReal {H ω : A} [Nonempty (Part E H)]
    (D : Data E θ ω) (l : ∀ x, E x H ↔ good E θ x) (v : α → Part E H)
    (a b c : α) (pre : isPreorder E (v a).val (v b).val) :
    Core.satisfies (ed E H) (refinementForm a b c) v ↔
      ∃ u, isForcing E (v a).val (v c).val u ∧ Refinement E (v a).val (v b).val (v c).val := by
  simp only [refinementForm,Core.subset,Core.ball,sat_all,sat_imp,sat_inf,sat_bex,
    sat_eval,sat_eq,memClause,Option.elim,valueIff D l,Subtype.ext_iff,and_assoc]
  let p (x) (hx : E x (v a).val) : Part E H := ⟨x,tr D l _ (v a).property _ hx⟩
  constructor
  · rintro ⟨sub,rf,trans,anti,⟨u,hu,top⟩,adj⟩
    have inc : Omega.incl E (v c).val (v b).val :=
      fun z hz => sub ⟨z,tr D l _ (v c).property _ hz⟩ hz
    have ord : isPreorder E (v a).val (v c).val :=
      ⟨pre.1,fun z hz => pre.2.1 z (inc z hz),fun x hx => rf (p x hx) hx,
       fun x y z hx hy hz => trans (p x hx) hx (p y hy) hy (p z hz) hz⟩
    refine ⟨u.val,⟨⟨ord,fun x y hx hy => anti (p x hx) hx (p y hy) hy⟩,
      hu,fun x hx => top (p x hx) hx⟩,pre,ord,?_,?_⟩
    · rintro x y ⟨z,hz,e⟩
      exact ⟨z,inc z hz,e⟩
    intro x y hx hy xy
    obtain ⟨z,hz,d⟩ := adj (p x hx) hx (p y hy) hy xy
    exact ⟨z.val,hz,d⟩
  rintro ⟨u,⟨⟨ord,anti⟩,hu,top⟩,d⟩
  refine ⟨?_,fun x hx => ord.2.2.1 _ hx,
    fun x hx y hy z hz => ord.2.2.2 _ _ _ hx hy hz,
    fun x hx y hy => anti _ _ hx hy,⟨p u hu,hu,fun x hx => top _ hx⟩,?_⟩
  · intro z hz
    obtain ⟨x,_,y,_,e⟩ := ord.2.1 _ hz
    obtain ⟨w,hw,f⟩ := d.sub (x := x) (y := y) ⟨z.val,hz,e⟩
    change E z.val (v b).val
    exact ((pairEquality E D.z _ _ _ _ _ _ f e).mpr ⟨rfl,rfl⟩) ▸ hw
  intro x hx y hy xy
  obtain ⟨z,hz,h⟩ := d.adjust hx hy xy
  exact ⟨p z hz,hz,h⟩

lemma refineSetup (Z : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (h : setupPreorder E K P R o k θ N q) :
    ∃ S t, setup E K P S t k θ N q ∧ Refinement E P R S := by
  obtain ⟨pos,reg,pk,rt,ht,m,kn,mq⟩ := h
  obtain ⟨ω,D,r⟩ := regularData Z ac rt
  obtain ⟨H,l⟩ := level D
  let : Nonempty (Part E H) := ⟨⟨ω,omegaIn D l⟩⟩
  obtain ⟨inc,ref⟩ := reflectsOfModel D l m
  let v : Fin 2 → Part E H := ![⟨P,inc _ m.1⟩,⟨R,inc _ m.2.1⟩]
  let f := refinementForm (some (0 : Fin 2)) (some 1) none
  have test (s : Part E H) : Core.satisfies (ed E H) f (fun i => i.elim s v) ↔
      ∃ t, isForcing E P s.val t ∧ Refinement E P R s.val :=
    refinementReal D l (fun i : Option (Fin 2) => i.elim s v) (some 0) (some 1) none pos.1
  obtain ⟨T,to',d⟩ := SmallNamesProof.refineOrder Z ac pos.1 pos.2
  have th : E T H := by
    apply subsetIn D l (inc _ m.2.1)
    intro z hz
    obtain ⟨x,_,y,_,e⟩ := d.ord.2.1 z hz
    obtain ⟨w,hw,g⟩ := d.sub (x := x) (y := y) ⟨z,hz,e⟩
    exact ((pairEquality E Z _ _ _ _ _ _ g e).mpr ⟨rfl,rfl⟩) ▸ hw
  obtain ⟨s,sn,hs⟩ := ref f v (by intro i; fin_cases i; exact m.1; exact m.2.1)
    ⟨⟨T,th⟩,(test _).mpr ⟨o,to',d⟩⟩
  obtain ⟨t,ord,ds⟩ := (test s).mp hs
  have ms : properModel E K P s.val θ N := ⟨m.1,sn,m.2.2⟩
  refine ⟨s.val,t,⟨ord,reg,pk,rt,ht,ms,kn,?_⟩,ds⟩
  apply ((masterCriteria E Z ac K P _ t ord).2 ω θ N q D.ho D.lt r ms mq.1).2.1.mpr
  intro B bn ma
  have comp {x y} (hx : E x P) (hy : E y P) (c : compatible E P R x y) :
      compatible E P s.val x y := by
    obtain ⟨z,hz,zx,zy⟩ := c
    obtain ⟨a,ha,_,_,ax,ay⟩ := ds.joint hz hx hy zx zy
    exact ⟨a,ha,ax,ay⟩
  have mb : maximalTest E P R B := by
    refine ⟨⟨ma.1.1,fun x y hx hy ne c => ma.1.2 x y hx hy ne
      (comp (ma.1.1 _ hx) (ma.1.1 _ hy) c)⟩,ma.2.1,?_⟩
    intro x hx
    obtain ⟨y,hy,z,hz,a,b⟩ := ma.2.2 _ hx
    exact ⟨y,hy,z,hz,ds.sub a,ds.sub b⟩
  obtain ⟨I,hi,pr⟩ := ((masterPreorderCriteria E Z ac K P R o pos).2 ω θ N q
    D.ho D.lt r m mq.1).2.1.mp mq B bn mb
  refine ⟨I,hi,pr.1,mq.1,?_⟩
  intro x hx xq
  obtain ⟨y,hy,c⟩ := pr.2.2 x hx (ds.sub xq)
  exact ⟨y,hy,comp hx (pr.1 _ hy) c⟩

open private Context Context.mk Context.compose Context.transport Context.sym Context.self
  from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Mixing
open private AtomicProof.regularity from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicForcing
section Compare
variable (Z : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (dec : Specs.JointFoundations.FND02.Decisions.result E C L)
    (d : Refinement E P R S) (wf : WellFounded E)
local notation "EqAt" => Atomic.test E C.equal P R
include Z ac dec d wf in
/-- Compare arbitrary quantifier domains and parameters equivalent at every condition. -/
lemma compareForcing (U : Set A) (v w : α → A)
    (e : ∀ i p, E p P → EqAt (v i) (w i) p) {n} (f : Tree α n) :
    ∀ b p, E p P → (forces E C P R U v f b p ↔ forces E C P S U w f b p) := by
  have c := dec.2.1 P R
  have s := dec.2.1 P S
  obtain ⟨m,_,g⟩ := AtomicProof.regularity Z d.pre C c
  have ctx := Context.mk Z ((choiceEquivalences E Z).2.2.mpr ac) d.pre ⟨c,m,g⟩
  have atom {j} (b : Fin j → A) p (hp : E p P) :
      ∀ i, EqAt (Sum.elim v b i) (Sum.elim w b i) p := by
    rintro (i|i)
    · exact e i p hp
    exact Context.self ctx _ p hp
  have laws := @forcingLaws _ _ E P R d.pre C m g U
  induction f with
  | bot => exact fun _ _ _ => Iff.rfl
  | equal i j =>
    intro b p hp
    rw [forces,forces,← d.eqTransfer Z wf c s _ _ p hp]
    have a := atom b p hp i
    have l := atom b p hp j
    exact ⟨fun h => Context.compose ctx _ _ _ p hp (Context.sym ctx hp a)
      (Context.compose ctx _ _ _ p hp h l),
      fun h => Context.compose ctx _ _ _ p hp a
        (Context.compose ctx _ _ _ p hp h (Context.sym ctx hp l))⟩
  | member i j =>
    intro b p hp
    rw [forces,forces]
    refine Iff.trans ?_ (d.memTransfer Z c s hp (fun t _ => d.eqTransfer Z wf c s _ t))
    have a := atom b p hp i
    have l := atom b p hp j
    exact ⟨Context.transport ctx hp a l,
      Context.transport ctx hp (Context.sym ctx hp a) (Context.sym ctx hp l)⟩
  | conj t u i j =>
    intro b p hp
    exact and_congr (i b p hp) (j b p hp)
  | neg t ih =>
    intro b p hp
    constructor
    · intro h q hq a hq'
      exact h q hq (d.sub a) ((ih b q hq).mpr hq')
    intro h q hq a hq'
    obtain ⟨r,hr,_,rq,rp⟩ := d.adjust hq hp a
    exact h r hr rp ((ih b r hr).mp ((laws v t b).1 _ _ hq hr (d.sub rq) hq'))
  | ex t ih =>
    intro b p hp
    constructor
    · intro h q hq a
      obtain ⟨r,hr,l,x,hx,ux,hf⟩ := h q hq (d.sub a)
      obtain ⟨u,hu,_,ur,uq⟩ := d.adjust hr hq l
      exact ⟨u,hu,uq,x,hx,ux,(ih (Fin.snoc b x) u hu).mp
        ((laws v t (Fin.snoc b x)).1 _ _ hr hu (d.sub ur) hf)⟩
    intro h q hq a
    obtain ⟨u,hu,_,uq,up⟩ := d.adjust hq hp a
    obtain ⟨r,hr,l,x,hx,ux,hf⟩ := h u hu up
    exact ⟨r,hr,d.sub (d.ord.2.2.2 _ _ _ hr hu hq l uq),x,hx,ux,
      (ih (Fin.snoc b x) r hr).mpr hf⟩

include dec in
lemma matchingNames (po : isPreorder E P R) {x y : A}
    (a : ∀ i j, graphValue E x i j → ∃ b u, graphValue E y b u ∧ greatest E P R u ∧
      ∀ p, E p P → EqAt i b p)
    (b : ∀ i j, graphValue E y i j → ∃ a u, graphValue E x a u ∧ greatest E P R u ∧
      ∀ p, E p P → EqAt a i p) (p) (hp : E p P) : EqAt x y p := by
  have c := dec.2.1 P R
  apply (c.2.2 _ _ _ hp).mpr
  constructor
  · apply (c.2.1 _ _ _).mpr
    intro i j g q hq _ _
    obtain ⟨v,u,hv,top,eq⟩ := a _ _ g
    apply (c.1 _ _ _).mpr
    intro r hr _
    exact ⟨r,hr,po.2.2.1 _ hr,v,u,hv,top.2 _ hr,eq r hr⟩
  apply (c.2.1 _ _ _).mpr
  intro i j g q hq _ _
  obtain ⟨v,u,hv,top,eq⟩ := b _ _ g
  apply (c.1 _ _ _).mpr
  intro r hr _
  exact ⟨r,hr,po.2.2.1 _ hr,v,u,hv,top.2 _ hr,
    (c.2.2 _ _ _ hr).mpr (And.symm ((c.2.2 _ _ _ hr).mp (eq r hr)))⟩

include Z dec wf in
lemma checkChange (po : isPreorder E P R) (go : greatest E P R o) (gt : greatest E P R t)
    (x : A) : ∀ a b, check E L o x a → check E L t x b → ∀ p, E p P → EqAt a b p := by
  have read := dec.1.2.2.1
  induction x using wf.induction with
  | h x ih =>
    intro a b ha hb
    apply matchingNames dec po
    · rintro i j ⟨z,hz,ij⟩
      obtain ⟨y,hy,c,hc,co'⟩ := ((read o).2 _ _ ha z).mp hz
      obtain ⟨rfl,rfl⟩ := (pairEquality E Z _ _ _ _ _ _ ij co').mp rfl
      obtain ⟨l,hl,_⟩ := (read t).1 y
      obtain ⟨w,hw,_⟩ := pairExists E Z l t
      exact ⟨l,t,⟨w,((read t).2 _ _ hb w).mpr ⟨y,hy,l,hl,hw⟩,hw⟩,gt,ih y hy _ _ hc hl⟩
    rintro i j ⟨z,hz,ij⟩
    obtain ⟨y,hy,c,hc,ct⟩ := ((read t).2 _ _ hb z).mp hz
    obtain ⟨rfl,rfl⟩ := (pairEquality E Z _ _ _ _ _ _ ij ct).mp rfl
    obtain ⟨l,hl,_⟩ := (read o).1 y
    obtain ⟨w,hw,_⟩ := pairExists E Z l o
    exact ⟨l,o,⟨w,((read o).2 _ _ ha w).mpr ⟨y,hy,l,hl,hw⟩,hw⟩,go,ih y hy _ _ hl hc⟩

include d in
lemma recoverLabels {U V : A → A → Prop} (lab : labelled E P S θ N V)
    (same : ∀ p, E p P → ∀ x, U p x ↔ V p x)
    (mono : ∀ p r, E p P → E r P → stronger E R r p → ∀ x, U p x → U r x) :
    labelled E P R θ N U := by
  obtain ⟨D,B,f,dn,fn,dh,fh,ma,sub,g,yes,no⟩ := lab
  refine ⟨D,B,f,dn,fn,dh,fh,⟨⟨ma.1.1,?_⟩,ma.2.1,?_⟩,sub,g,?_,?_⟩
  · rintro x y hx hy ne ⟨z,hz,zx,zy⟩
    obtain ⟨a,ha,_,_,ax,ay⟩ := d.joint hz (ma.1.1 _ hx) (ma.1.1 _ hy) zx zy
    exact ma.1.2 _ _ hx hy ne ⟨a,ha,ax,ay⟩
  · intro x hx
    obtain ⟨y,hy,z,hz,a,b⟩ := ma.2.2 _ hx
    exact ⟨y,hy,z,hz,d.sub a,d.sub b⟩
  · intro p x px
    have hp := ma.1.1 p (sub p ((g.1.1 p).mpr ⟨x,px⟩))
    exact ⟨(same p hp x).mpr (yes p x px).1,(yes p x px).2⟩
  rintro p hp nb q hq qp ⟨x,hx⟩
  obtain ⟨r,hr,_,rq,rp⟩ := d.adjust hq (ma.1.1 _ hp) qp
  exact no p hp nb r hr rp ⟨x,(same r hr x).mp (mono q r hq hr (d.sub rq) x hx)⟩

include Z ac dec d wf in
lemma recoverWitnesses (go : greatest E P R o) (gt : greatest E P R t)
    (wit : witnesses E C L P S t k θ N) : witnesses E C L P R o k θ N := by
  have c := dec.2.1 P R
  obtain ⟨m,_,g⟩ := AtomicProof.regularity Z d.pre C c
  have ctx := Context.mk Z ((choiceEquivalences E Z).2.2.mpr ac) d.pre ⟨c,m,g⟩
  constructor
  · intro n φ v hv
    apply recoverLabels d (wit.1 φ v hv)
    · intro p hp x
      exact and_congr_right' (compareForcing Z ac dec d wf _ _ _
        (fun _ p hp => Context.self ctx _ p hp) _ _ p hp)
    intro p r hp hr rp x hx
    exact ⟨hx.1,(forcingLaws E P R d.pre C m g _ _ _ _).1 p r hp hr rp hx.2⟩
  intro a B an sa bn sb
  apply recoverLabels d (wit.2 a B an sa bn sb)
  · intro p hp x
    apply and_congr_right'
    have changeEq (u v) (hu : check E L o x u) (hv : check E L t x v) :
        EqAt a u p ↔ Atomic.test E C.equal P S a v p := by
      rw [← d.eqTransfer Z wf c (dec.2.1 P S) _ _ p hp]
      have e := checkChange Z dec wf d.pre go gt x u v hu hv p hp
      exact ⟨fun h => Context.compose ctx _ _ _ p hp h e,
        fun h => Context.compose ctx _ _ _ p hp h (Context.sym ctx hp e)⟩
    constructor
    · rintro ⟨u,hu,e⟩
      obtain ⟨v,hv,_⟩ := (dec.1.2.2.1 t).1 x
      exact ⟨v,hv,(changeEq u v hu hv).mp e⟩
    rintro ⟨v,hv,e⟩
    obtain ⟨u,hu,_⟩ := (dec.1.2.2.1 o).1 x
    exact ⟨u,hu,(changeEq u v hu hv).mpr e⟩
  rintro p r hp hr rp x ⟨hx,u,hu,eq⟩
  exact ⟨hx,u,hu,(g a u).2.1 _ _ hp hr rp eq⟩

end Compare

lemma groundPreorder (Z : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (wf : WellFounded E) (dec : Specs.JointFoundations.FND02.Decisions.result E C L)
    (small : Specs.JointFoundations.FND02.SmallNames.groundPre E C L)
    (lift : groundLift E C L) : groundLiftPreorder E C L := by
  intro K P R o k θ N q h
  obtain ⟨S,t,hs,d⟩ := refineSetup Z ac h
  have go := h.1.2
  have gt : greatest E P R t := ⟨hs.1.2.1,fun x hx => d.sub (hs.1.2.2 x hx)⟩
  obtain ⟨wit,a,b,ha,_,hb,main,cuts⟩ := lift K P S t k θ N q hs
  obtain ⟨c,F,hc,hF,_⟩ := small P R o k h.1 h.2.1 h.2.2.1
  obtain ⟨u,hu,nu⟩ := buildLift Z dec.1 hF go.1 N
  obtain ⟨m,_,g⟩ := AtomicProof.regularity Z d.pre C (dec.2.1 P R)
  have ctx := Context.mk Z ((choiceEquivalences E Z).2.2.mpr ac) d.pre ⟨dec.2.1 P R,m,g⟩
  have eu : ∀ p, E p P → Atomic.test E C.equal P R u a p := by
    apply matchingNames dec d.pre
    · rintro i j ⟨z,hz,ij⟩
      obtain ⟨x,xn,sx,xo⟩ := (hu z).mp hz
      obtain ⟨rfl,rfl⟩ := (pairEquality E Z _ _ _ _ _ _ ij xo).mp rfl
      obtain ⟨w,hw,_⟩ := pairExists E Z i t
      exact ⟨i,t,⟨w,(ha w).mpr ⟨i,xn,sx,hw⟩,hw⟩,gt,Context.self ctx i⟩
    rintro i j ⟨z,hz,ij⟩
    obtain ⟨x,xn,sx,xt⟩ := (ha z).mp hz
    obtain ⟨rfl,rfl⟩ := (pairEquality E Z _ _ _ _ _ _ ij xt).mp rfl
    obtain ⟨w,hw,_⟩ := pairExists E Z i o
    exact ⟨i,o,⟨w,(hu w).mpr ⟨i,xn,sx,hw⟩,hw⟩,go,Context.self ctx i⟩
  have eq := checkChange Z dec wf d.pre go gt
  have hq := h.2.2.2.2.2.2.2.1
  refine ⟨recoverWitnesses Z ac dec d wf go gt wit,u,c,hu,nu,hc,?_,?_⟩
  · refine (compareForcing Z ac dec d wf Set.univ ![u,c] ![a,b] ?_
      (parse (assertion K.val)) Fin.elim0 q hq).mpr main
    intro i
    fin_cases i
    · exact eu
    exact eq k c b hc hb
  intro X xn xk
  obtain ⟨I,s,i,hi,cs,ci,test⟩ := cuts X xn xk
  obtain ⟨s',cs',_⟩ := (dec.1.2.2.1 o).1 X
  obtain ⟨i',ci',_⟩ := (dec.1.2.2.1 o).1 I
  refine ⟨I,s',i',hi,cs',ci',(compareForcing Z ac dec d wf Set.univ ![u,s',i'] ![a,s,i] ?_
    (parse intersection) Fin.elim0 q hq).mpr test⟩
  intro j
  fin_cases j
  · exact eu
  · exact eq X s' s cs' cs
  exact eq I i' i ci' ci

local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
lemma genericPreorder {M : ZFSet.{u}} [Nonempty ↥M] (tr : transSet Vmem M)
    (Z : modelsZF (inner Vmem M)) (ac : Core.satisfies (inner Vmem M) choiceAx default)
    (lift : genericLift L M) : genericLiftPreorder L M := by
  intro K P R o k θ N q h G gen qg
  obtain ⟨S,t,hs,d⟩ := refineSetup Z ac h
  have sub : G ⊆ P.val := fun {_} hg => gen.1.1 _ hg
  exact lift K P S t k θ N q hs G ((ExternalGround.groundGeneric M tr P S G sub).mp
    (d.generic ((ExternalGround.groundGeneric M tr P R G sub).mpr gen))) qg
end LiftProof

open private ambientChoice from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AmbientSets
open private ExtensionProof.ambient from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_01

theorem liftMasterPreorder : liftMasterPreorder_type.{u} := by
  obtain ⟨C,L,dec,small,sup,lift,localFacts⟩ := liftMaster.{u}
  have sm := SmallNamesProof.preorderGround ExtensionProof.ambient ambientChoice ZFSet.mem_wf dec small
  refine ⟨C,L,dec,sm,sup,LiftProof.groundPreorder ExtensionProof.ambient ambientChoice
    ZFSet.mem_wf dec sm lift,?_⟩
  intro M _ tr _ Z ac
  obtain ⟨r,ab,g,act,gr,gen⟩ := localFacts M tr Z ac
  have wf := InvImage.wf (fun x : ↥M => x.val) ZFSet.mem_wf
  have sg := SmallNamesProof.preorderGround Z ac wf r g
  exact ⟨r,ab,sg,SmallNamesProof.preorderActual tr Z ac act,
    LiftProof.groundPreorder Z ac wf r sg gr,LiftProof.genericPreorder tr Z ac gen⟩

end JointFoundations.FND02
