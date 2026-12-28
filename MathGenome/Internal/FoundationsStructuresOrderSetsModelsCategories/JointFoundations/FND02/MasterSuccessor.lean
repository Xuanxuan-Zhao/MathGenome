import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MasterSuccessor
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Iterations
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.LiftMaster
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.LiftedSliceWitness

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcedIterandMaster
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.LiftedSliceWitness
namespace JointFoundations.FND02.MasterSuccessor
universe w u
open Core Core.Forcing Core.Names Core.Iterations Core.TwoStep
open Iterations Iterations.Verification
open Specs.JointFoundations.FND02.MasterSuccessor
open private noLoop from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private cut from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
set_option maxHeartbeats 800000

variable {A : Type w} [Nonempty A] {E : A → A → Prop}
  {C : Atomic.Codes} {L : Names.Codes}
  {a Q S T F i j k P R B U V D X Y Z N q t o r : A}

theorem sameStage (H : modelsZF E) (sys : System E C true a Q S T F)
    (st : stage E F i P R B) (h : request E C L N i P R o P q t) :
    solution E C L N i P R o P R q t q := by
  have self (x) (hx : E x P) : isRestriction E x i x :=
    fun z => ⟨fun hz => ⟨hz,((sys.carrier _ _ _ _ st x).mp hx).1.2 z hz⟩,And.left⟩
  refine ⟨h.1,self q h.1.1,?_⟩
  intro b hb bq
  obtain ⟨c,hc,cb,x,y,xn,hx,xy,cy,dec⟩ := h.2.2 b hb bq
  have e := (existsRestriction E H x i).unique (self x hx) xy
  subst y
  exact ⟨c,hc,cb,c,x,self c hc,xn,hx,cy,dec⟩

variable (d : Context E C true a Q S T F)
include d

theorem successorOrder (st : stage E F i P R B) (sj : stage E F j U V D)
    (n : Omega.nextSet E i j) {u s b x p v y z : A}
    (hu : graphValue E Q i u) (hs : graphValue E S i s)
    (hb : E b U) (hx : E x U) (bp : isRestriction E b i p) (xv : isRestriction E x i v)
    (by' : graphValue E b i y) (xz : graphValue E x i z)
    (pv : stronger E R p v) (yz : below E C P R u s y z p) : stronger E V b x := by
  apply (stageOrder d.H d.sys sj hb hx).mpr
  intro l lj
  rcases (n l).mp lj with li|rfl
  · exact d.prefixOrder st sj (.inl ((n i).mpr (.inr rfl))) hb hx bp xv pv li
  exact ⟨P,R,B,u,s,y,z,p,st,hu,hs,by',xz,bp,yz⟩

/-- At β the original name is still a name over α. Decide its *full* value
by restricting the strengthening at β back to α. -/
def prefixDecisions (E : A → A → Prop) (C : Atomic.Codes) (L : Names.Codes)
    (N k X Y o P R i U t r : A) :=
  Atomic.denseAt E P R (fun v => ∃ p x w, isRestriction E v k p ∧
    E x N ∧ E x U ∧ isRestriction E x i w ∧ stronger E R v w ∧
    decides E C L X Y o t p x) r

theorem initialDecisions (st : stage E F i P R B)
    (h : request E C L N i P R o U q t) :
    prefixDecisions E C L N i P R o P R i U t q := by
  intro b hb bq
  obtain ⟨c,hc,cb,x,w,xn,hx,xw,cw,dec⟩ := h.2.2 b hb bq
  exact ⟨c,hc,cb,c,x,w,fun z => ⟨fun hz => ⟨hz,(d.fn st hc).2 z hz⟩,And.left⟩,
    xn,hx,xw,cw,dec⟩

/-- The coordinate comparison on the deciding pieces suffices for the
forced membership conclusion, even for names outside the model. -/
theorem finish (sk : stage E F k X Y Z) (st : stage E F i P R B)
    (sj : stage E F j U V D) (ki : E k i ∨ k = i) (n : Omega.nextSet E i j)
    {u s m b : A} (hu : graphValue E Q i u) (hs : graphValue E S i s)
    (rq : isRestriction E r k q) (br : isRestriction E b i r)
    (bm : graphValue E b i m) (mb : master E U V N b)
    (dec : prefixDecisions E C L N k X Y o P R i U t r)
    (low : ∀ v p x w z, E v P → stronger E R v r → isRestriction E v k p →
      E x N → E x U → isRestriction E x i w → stronger E R v w →
      decides E C L X Y o t p x → graphValue E x i z → below E C P R u s m z v) :
    solution E C L N k X Y o U V q t b := by
  have incl := (ordinalComparison E d.H k i (d.ordinal sk) (d.ordinal st)).2.2.2.1.mpr ki
  have ij := (n i).mpr (.inr rfl)
  obtain ⟨_,_,_,u',s',top,st',hu',hs',_,data,fac,_,names⟩ := d.get sj (d.earlier sj) ij
  obtain ⟨rfl,rfl,rfl⟩ := stageUnique d.H d.sys st st'
  have eu := (d.data.1.1.2 i (d.incl sj i ij)).unique hu hu'
  have es := (d.data.2.1.1.2 i (d.incl sj i ij)).unique hs hs'
  subst u' s'
  refine ⟨mb,through d.H incl br rq,?_⟩
  intro c hc cb
  obtain ⟨y,l,cy,hy,cl,hl,my⟩ := d.atCoordinate st sj ij hu hc
  have lr := d.restrictLE st sj (.inl ij) hc mb.1 cl br cb
  obtain ⟨v,hv,vl,p,x,w,vp,xn,hx,xw,vw,dx⟩ := dec l hl lr
  have hr := stageRestrict d.H d.sys st sj (.inl ij) mb.1 br
  have vr := data.tr hv hl hr vl lr
  obtain ⟨e,he,ec,ev,tail⟩ := d.amalgamate st sj (.inl ij) hc hv cl vl
  have ey := (tail i (noLoop d.H i) y).mpr cy
  obtain ⟨z,w',xz,hz,xw',hw,mz⟩ := d.atCoordinate st sj ij hu hx
  have ew := (existsRestriction E d.H x i).unique xw xw'
  subst w'
  obtain ⟨m',r',bm',hm,br',_,mm⟩ := d.atCoordinate st sj ij hu mb.1
  have em := ((d.fn sj mb.1).1.2 i ij).unique bm bm'
  have er := (existsRestriction E d.H b i).unique br br'
  subst m' r'
  have eb := (d.good sj).1.2.2.2 e c b he hc mb.1 ec cb
  have ym := d.compareAt st sj ij hu hs he mb.1 eb ey bm ev
  have yz := fac.trans v y m z hv (names _ hy) (names _ hm) (names _ hz)
    (data.down hl hv vl my) (data.down hr hv vr mm) (data.down hw hv vw mz)
    ym (low v p x w z hv vr vp xn hx xw vw dx xz)
  exact ⟨e,he,ec,p,x,through d.H incl ev vp,xn,hx,
    successorOrder d st sj n hu hs he hx ev xw ey xz vw yz,dx⟩

/-- A common strengthening in the second forcing need not itself be one
of the chosen representatives. Replace it before appending. -/
theorem compatibleOfSlice (st : stage E F i P R B) (sj : stage E F j U V D)
    (n : Omega.nextSet E i j) {u s b x p v w y z h : A}
    (hu : graphValue E Q i u) (hs : graphValue E S i s)
    (hb : E b U) (hx : E x U) (bp : isRestriction E b i p) (xw : isRestriction E x i w)
    (by' : graphValue E b i y) (xz : graphValue E x i z)
    (hv : E v P) (vp : stronger E R v p) (vw : stronger E R v w)
    (nh : isName E P h) (mh : Atomic.test E C.member P R h u v)
    (hy : below E C P R u s h y v) (hz : below E C P R u s h z v) :
    compatible E U V b x := by
  have ij := (n i).mpr (.inr rfl)
  obtain ⟨_,_,_,u',s',top,st',hu',hs',ht,data,fac,_⟩ := d.get sj (d.earlier sj) ij
  obtain ⟨rfl,rfl,rfl⟩ := stageUnique d.H d.sys st st'
  have eu := (d.data.1.1.2 i (d.incl sj i ij)).unique hu hu'
  have es := (d.data.2.1.1.2 i (d.incl sj i ij)).unique hs hs'
  subst u' s'
  obtain ⟨l,hl,e⟩ := (d.sys.reps i P R B u s top st hu hs ht data.ord fac).2.2 v h hv nh mh
  obtain ⟨c,⟨hc,ap⟩,_⟩ := d.append st sj n hu hv hl (data.substMem hv e mh)
  obtain ⟨cv,cl⟩ := splitAppend d.H (d.fn st hv) ap
  exact ⟨c,hc,successorOrder d st sj n hu hs hc hb cv bp cl by' vp
    (data.substLE hv e (data.selfEq hv y) hy),
    successorOrder d st sj n hu hs hc hx cv xw cl xz vw
      (data.substLE hv e (data.selfEq hv z) hz)⟩

/-- Ground form of the predensity test on D/G. The chosen member x of D
must be in N, while the common lower bound h can be any name. -/
theorem masterOfSlices (st : stage E F i P R B) (sj : stage E F j U V D)
    (n : Omega.nextSet E i j) {u s : A} (hu : graphValue E Q i u) (hs : graphValue E S i s)
    (hr : E r U)
    (hit : ∀ D', E D' N → openTest E U V D' →
      ∀ b p y, E b U → stronger E V b r → isRestriction E b i p → graphValue E b i y →
      ∃ x w z v h, E x D' ∧ E x N ∧ isRestriction E x i w ∧ graphValue E x i z ∧
        E v P ∧ stronger E R v p ∧ stronger E R v w ∧ isName E P h ∧
        Atomic.test E C.member P R h u v ∧ below E C P R u s h y v ∧ below E C P R u s h z v) :
    master E U V N r := by
  refine ⟨hr,?_⟩
  intro D' dn denseD openD
  obtain ⟨I,hI⟩ := cut d.H D' (fun x => E x N)
    (Core.mem none (some (0 : Fin 1))) ![N] (fun _ => Iff.rfl)
  refine ⟨I,hI,fun x hx => denseD.1 x ((hI x).mp hx).1,hr,?_⟩
  intro b hb br
  obtain ⟨y,p,by',_,bp,_⟩ := d.atCoordinate st sj ((n i).mpr (.inr rfl)) hu hb
  obtain ⟨x,w,z,v,h,xd,xn,xw,xz,hv,vp,vw,nh,mh,hy,hz⟩ :=
    hit D' dn ⟨denseD,openD⟩ b p y hb br bp by'
  exact ⟨x,(hI x).mpr ⟨xd,xn⟩,compatibleOfSlice d st sj n hu hs hb (denseD.1 x xd)
    bp xw by' xz hv vp vw nh mh hy hz⟩


omit d
open FirstOrder FirstOrder.Language
open private memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realEval realRestr from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private HierarchyProof.app HierarchyProof.appReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
open private SyntaxProof.atomAt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingSyntax
open private TwoStep.meetCone from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TwoStep
open private AtomicProof.regularity AtomicProof.conditionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicForcing
open private TruthProof.facts TruthProof.hit TruthProof.hitE TruthProof.hitS TruthProof.hitM
  from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicTruth
open private Reduction.childName from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingConventions
open private NameProof.graphUp NameProof.graphDown from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names

local notation "up" x:max => some (some (some (some x)))

theorem meetSolution (H : modelsZF E) (pre : isPreorder E U V)
    (sol : solution E C L N i P R o U V q t r)
    {G : Set A} (gen : genericOver E U V G) (rg : r ∈ G) :
    ∃ b ∈ G, ∃ p x, isRestriction E b i p ∧ E x N ∧ x ∈ G ∧ decides E C L P R o t p x := by
  let W := fun b => ∃ p x, isRestriction E b i p ∧ E x N ∧ E x U ∧
    stronger E V b x ∧ decides E C L P R o t p x
  let c := (none : Option (Option (Option (Option (Fin 8)))))
  let x := (some none : Option (Option (Option (Option (Fin 8)))))
  let p := (some (some none) : Option (Option (Option (Option (Fin 8)))))
  let b := (some (some (some none)) : Option (Option (Option (Option (Fin 8)))))
  obtain ⟨D',law⟩ := cut H U W (k := 8)
    (exist (exist (exist (Core.restriction b (up 0) p ⊓ Core.mem x (up 1) ⊓ Core.mem x (up 2) ⊓
      Core.eval (up 3) b x ⊓ HierarchyProof.app L.checkF (fun _ => up 4) x c ⊓
      Formula.relabel ![up 5,up 6,up 7,c,p] C.equal)))) ![i,N,U,V,o,P,R,t] (by
        intro a'
        let _ := interpret E
        simp only [Core.satisfies,existClause,Formula.realize_inf,realRestr,memReal,realEval,
          HierarchyProof.appReal,SyntaxProof.atomAt,c,x,p,b,Option.elim]
        simp only [W,decides,check,and_assoc,exists_and_left,Function.comp_def]
        rfl)
  obtain ⟨z,zg,zd⟩ := TwoStep.meetCone H pre gen rg (D := D')
    ⟨fun _ h => ((law _).mp h).1,sol.1.1,fun a' ha ar => by
      obtain ⟨l,hl,la,w⟩ := sol.2.2 a' ha ar
      exact ⟨l,(law l).mpr ⟨hl,w⟩,la⟩⟩
  obtain ⟨_,v,y,zv,yn,yu,zy,dec⟩ := (law z).mp zd
  exact ⟨z,zg,v,y,zv,yn,gen.1.2.2.1 z zg y yu zy,dec⟩

local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
section
variable {M : ZFSet.{u}} [Nonempty ↥M]
local notation "RelM" => inner Vmem M

/-- Soundness for a decision of a checked value, directly for preorders.
Induct on the ground value, using the atomic generic tests in each direction. -/
theorem decisionValue (tr : Core.transSet Vmem M) (H : modelsZF RelM)
    (law : laws (M := ZFSet.{u}) Vmem L) (res : Specs.JointFoundations.FND02.Decisions.result RelM C L)
    {P R o : ↥M} (pre : isPreorder RelM P R) (top : greatest RelM P R o)
    {G : ZFSet.{u}} (gen : genericOver RelM P R {p | p.val ∈ G})
    (x : ↥M) : ∀ t p : ↥M, isName RelM P t → p.val ∈ G →
      decides RelM C L P R o t p x → val Vmem L G t.val x.val := by
  have cl := res.2.1 P R
  have f : TruthProof.facts RelM C P R :=
    ⟨cl,AtomicProof.conditionSet H _ P R,AtomicProof.conditionSet H _ P R⟩
  obtain ⟨g,hg⟩ := gen.1.2.1
  have og := gen.1.2.2.1 g hg o top.1 (top.2 g (gen.1.1 g hg))
  have vt := law.2.2.2.2.1 G
  have ck := (res.1.2.2.1 o).2
  induction x using (InvImage.wf (fun x : ↥M => x.val.rank) wellFounded_lt).induction with
  | h x ih =>
    rintro t p nt pg ⟨c,hc,eq⟩
    have info (y s : ↥M) (e : graphValue RelM c y s) :
        ∃ z : ↥M, z.val ∈ x.val ∧ check RelM L o z y ∧ s = o := by
      obtain ⟨b,hb,k⟩ := e
      obtain ⟨z,hz,u,hu,l⟩ := (ck x c hc b).mp hb
      obtain ⟨rfl,rfl⟩ := (pairEquality RelM H _ _ _ _ _ _ k l).mp rfl
      exact ⟨z,hz,hu,rfl⟩
    have valid (y s) (e : graphValue RelM c y s) : RelM s P :=
      (info y s e).choose_spec.2.2.symm ▸ top.1
    have tv := fun y s (e : graphValue RelM t y s) => (Reduction.childName H nt e).2
    have he := TruthProof.hitE cl pre.2.2 gen
    obtain ⟨l,r⟩ := (he t c).mp ⟨p,pg,eq⟩
    obtain ⟨a,ha,_⟩ := vt.1 t.val
    suffices a = x.val from this ▸ ha
    apply ZFSet.ext
    intro z
    refine (vt.2 _ _ ha z).trans ?_
    constructor
    · rintro ⟨u,⟨s,sg,k⟩,vu⟩
      obtain ⟨um,sm,e⟩ := NameProof.graphDown tr (x := t) k
      have hm := (TruthProof.hitS f pre.2.2 gen t c tv).mp l _ _ e sg
      obtain ⟨y,v,m,_,p',pg',eq'⟩ := (TruthProof.hitM f pre.2.2 gen _ c valid).mp hm
      obtain ⟨w,hw,cw,_⟩ := info y v m
      have vw := ih w (ZFSet.rank_lt_of_mem hw) _ p' (Reduction.childName H nt e).1 pg'
        ⟨y,cw,eq'⟩
      exact (vt.1 u).unique vu vw ▸ hw
    · intro hz
      let w : ↥M := ⟨z,tr _ x.property _ hz⟩
      obtain ⟨y,cy,_⟩ := (res.1.2.2.1 o).1 w
      obtain ⟨b,hb,_⟩ := pairExists RelM H y o
      have e : graphValue RelM c y o := ⟨b,(ck x c hc b).mpr ⟨w,hz,y,cy,hb⟩,hb⟩
      have hm := (TruthProof.hitS f pre.2.2 gen c t valid).mp r y o e og
      obtain ⟨u,s,m,sg,eq'⟩ := (TruthProof.hitM f pre.2.2 gen y t tv).mp hm
      obtain ⟨l',r'⟩ := (he y u).mp eq'
      obtain ⟨p',pg',e'⟩ := (he u y).mpr ⟨r',l'⟩
      exact ⟨u.val,⟨s.val,sg,NameProof.graphUp tr m⟩,
        ih w (ZFSet.rank_lt_of_mem hz) u p' (Reduction.childName H nt m).1 pg' ⟨y,cy,e'⟩⟩

end

theorem realizeSolution (law : laws (M := ZFSet.{u}) Vmem L)
    (M : ZFSet.{u}) [Nonempty ↥M] (tr : Core.transSet Vmem M)
    (H : modelsZF (inner Vmem M)) (ac : Core.satisfies (inner Vmem M) choiceAx default)
    (res : Specs.JointFoundations.FND02.Decisions.result (inner Vmem M) C L) :
    realization C L M := by
  let E' := inner Vmem M
  intro K a Q S T F k θ N h i j P R X o U V D q t r ij st sj top req sol G gen rg
  have valid : ∀ P R, isPreorder E' P R → Core.Mixing.valid E' C P R := by
    intro P R pre
    obtain ⟨m,_,e⟩ := AtomicProof.regularity H pre C (res.2.1 P R)
    exact ⟨res.2.1 P R,m,e⟩
  have ctx : Context E' C true a Q S T F := ⟨H,ac,valid,h.ord,h.data,h.sys,h.fac⟩
  have pre := (ctx.good st).1
  have post := (ctx.good sj).1
  obtain ⟨f,z,pr,_,rz,_⟩ := ctx.project st sj ij
  obtain ⟨_,_,_,proj⟩ := Iterations.actual.{u}
  obtain ⟨J,hJ,eq,_⟩ := (proj M tr H P R U V f z pre post pr).2 G gen
  have gg := (ExternalGround.groundGeneric M tr U V G gen.1.1).mpr gen
  have gj := (ExternalGround.groundGeneric M tr P R J hJ.1.1).mpr hJ
  have iffJ (p : ↥M) : p.val ∈ J ↔ ∃ b : ↥M, b.val ∈ G ∧ isRestriction E' b i p := by
    refine (Set.ext_iff.mp eq p).trans ?_
    constructor
    · rintro ⟨b,bg,e⟩
      exact ⟨b,bg,((rz b p).mp e).2⟩
    rintro ⟨b,bg,e⟩
    exact ⟨b,bg,(rz b p).mpr ⟨gg.1.1 b bg,e⟩⟩
  obtain ⟨b,bg,p,x,bp,xn,xg,dec⟩ := meetSolution H post sol gg rg
  exact ⟨J,hJ,(iffJ q).mpr ⟨r,rg,sol.2.1⟩,iffJ,x.val,xg,xn,
    decisionValue tr H law res pre top gj x t p req.2.1 ((iffJ p).mpr ⟨b,bg,bp⟩) dec⟩


open private NameProof.checkFacts from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private Mixing.Context Mixing.Context.coded Mixing.Context.decide Mixing.Context.compose
  from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Mixing
open private TwoStep.Data.ctx from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TwoStep
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

section
variable (data : TwoStep.Data E C P R) (law : laws E L) (top : greatest E P R o)
include data law top

/-- Distinct checked values cannot be forced equal. -/
theorem checkUnique (wf : WellFounded E) (x : A) :
    ∀ y c e p, check E L o x c → check E L o y e → E p P →
      Atomic.test E C.equal P R c e p → x = y := by
  have ck := (law.2.2.1 o).2
  have matchChild {a b c e p z} (ca : check E L o a c) (eb : check E L o b e)
      (hp : E p P) (ce : Atomic.test E C.equal P R c e p) (za : E z a) :
      ∃ w f g r, E w b ∧ check E L o z f ∧ check E L o w g ∧ E r P ∧
        Atomic.test E C.equal P R f g r := by
    obtain ⟨f,hf,_⟩ := (law.2.2.1 o).1 z
    obtain ⟨u,hu,_⟩ := pairExists E data.H f o
    have k : graphValue E c f o := ⟨u,(ck a c ca u).mpr ⟨z,za,f,hf,hu⟩,hu⟩
    have sub := ((data.V.1.2.1 c e p).mp ((data.V.1.2.2 c e p hp).mp ce).1)
    have m := sub f o k p hp (data.refl hp) (top.2 p hp)
    obtain ⟨r,hr,_,g,s,⟨v,hv,kv⟩,_,fg⟩ :=
      (data.V.1.1 f e p).mp m p hp (data.refl hp)
    obtain ⟨w,wb,g',gw,kw⟩ := (ck b e eb v).mp hv
    obtain ⟨rfl,_⟩ := (pairEquality E data.H _ _ _ _ _ _ kv kw).mp rfl
    exact ⟨w,f,g,r,wb,hf,gw,hr,fg⟩
  induction x using wf.induction with
  | h x ih =>
    intro y c e p cx ey hp ce
    apply extSet data.H
    intro z
    constructor
    · intro zx
      obtain ⟨w,f,g,r,wy,hf,hg,hr,fg⟩ := matchChild cx ey hp ce zx
      exact (ih z zx w f g r hf hg hr fg).symm ▸ wy
    intro zy
    obtain ⟨w,f,g,r,wx,hf,hg,hr,fg⟩ := matchChild ey cx hp (data.symEq hp ce) zy
    exact ih w wx z g f r hg hf hr (data.symEq hr fg) ▸ wx

/-- Select an antichain of full decisions, but mix only their restrictions. -/
theorem mixRestrictions (h : request E C L N k P R o U q t) (i : A) :
    ∃ t', isName E P t' ∧ Atomic.denseAt E P R (fun v =>
      ∃ x w, E x N ∧ E x U ∧ isRestriction E x i w ∧
        decides E C L P R o t v x ∧ decides E C L P R o t' v w) q := by
  let J := fun v y => ∃ x w, E x N ∧ E x U ∧ isRestriction E x i w ∧
    decides E C L P R o t v x ∧ check E L o w y
  have co : Mixing.Context.coded E J := by
    let β := Option (Option (Option (Option (Option (Fin 7)))))
    let a : Fin 7 → β := fun l => some (up l)
    let v : β := up none
    let y : β := some (some (some none))
    let x : β := some (some none)
    let w : β := some none
    let c : β := none
    refine ⟨7,exist (exist (exist (Core.mem x (a 0) ⊓ Core.mem x (a 1) ⊓
      Core.restriction x (a 2) w ⊓ HierarchyProof.app L.checkF (fun _ => a 3) x c ⊓
      Formula.relabel ![a 4,a 5,a 6,c,v] C.equal ⊓
      HierarchyProof.app L.checkF (fun _ => a 3) w y))),![N,U,i,o,P,R,t],?_⟩
    intro b e
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,existClause,Formula.realize_inf,realRestr,memReal,
      HierarchyProof.appReal,SyntaxProof.atomAt,c,x,y,v,w,a,Option.elim]
    constructor
    · rintro ⟨x,w,c,⟨⟨⟨⟨xn,xu⟩,xw⟩,cx⟩,eq⟩,wy⟩
      exact ⟨x,w,xn,xu,xw,⟨c,cx,eq⟩,wy⟩
    rintro ⟨x,w,xn,xu,xw,⟨c,cx,eq⟩,wy⟩
    exact ⟨x,w,c,⟨⟨⟨⟨xn,xu⟩,xw⟩,cx⟩,eq⟩,wy⟩
  have den : Atomic.denseAt E P R (fun v => ∃ y, J v y) q := by
    intro b hb bq
    obtain ⟨v,hv,vb,x,_,xn,xu,_,_,dx⟩ := h.2.2 b hb bq
    obtain ⟨w,xw,_⟩ := existsRestriction E data.H x i
    obtain ⟨y,wy,_⟩ := (law.2.2.1 o).1 w
    exact ⟨v,hv,vb,y,x,w,xn,xu,xw,dx,wy⟩
  obtain ⟨A',f,anti,g,ok,cover⟩ := Mixing.Context.decide (TwoStep.Data.ctx data) co den
  have ass : Core.Mixing.assignment E P R A' f := by
    refine ⟨anti,g,?_⟩
    intro b y by'
    obtain ⟨_,w,_,_,_,_,wy⟩ := ok b y by'
    exact (law.1 P y).mp (NameProof.checkFacts data.H law P o P top.1 top.1 w y wy).1
  obtain ⟨t',nt',_,mix⟩ := (Mixing.ground E data.H data.ac C P R data.ord data.V).1 A' f ass
  refine ⟨t',nt',?_⟩
  intro b hb bq
  obtain ⟨v,hv,vb,l,hl,vl⟩ := cover b hb bq
  obtain ⟨y,ly⟩ := (g.1.1 l).mp hl
  obtain ⟨x,w,xn,xu,xw,⟨c,cx,eq⟩,wy⟩ := ok l y ly
  have down := fun z z' => (data.V.2.2 z z').2.1 l v (anti.1 l hl) hv vl
  exact ⟨v,hv,vb,x,w,xn,xu,xw,⟨c,cx,down _ _ eq⟩,y,wy,down _ _ (mix l y ly)⟩

end

theorem decidesUnique (data : TwoStep.Data E C P R) (law : laws E L)
    (top : greatest E P R o) (wf : WellFounded E)
    {p x y : A} (hp : E p P) (dx : decides E C L P R o t p x)
    (dy : decides E C L P R o t p y) : x = y := by
  obtain ⟨c,cx,eq⟩ := dx
  obtain ⟨e,ey,eq'⟩ := dy
  exact checkUnique data law top wf x y c e p cx ey hp
    (Mixing.Context.compose (TwoStep.Data.ctx data) t c e p hp (data.symEq hp eq) eq')

theorem decidesDown (data : TwoStep.Data E C P R) {p x : A}
    (hp : E p P) (hq : E q P) (qp : stronger E R q p)
    (dx : decides E C L P R o t p x) : decides E C L P R o t q x := by
  obtain ⟨c,cx,eq⟩ := dx
  exact ⟨c,cx,(data.V.2.2 t c).2.1 p q hp hq qp eq⟩

include d

/-- Apply the predecessor assertion to a newly mixed name and pull the
original decisions through the resulting exact prefix by amalgamation. -/
theorem predecessor (wf : WellFounded E) (law : laws E L)
    (sk : stage E F k X Y Z) (st : stage E F i P R B) (sj : stage E F j U V D)
    (ki : E k i ∨ k = i) (ij : E i j) (kn : E k N)
    (closed : ∀ x w, E x N → E x U → isRestriction E x i w → E w N)
    (top : greatest E X Y o) (to' : isRestriction E T k o)
    (req : request E C L N k X Y o U q t) (ih : assertion E C L F T N i) :
    ∃ r, master E P R N r ∧ isRestriction E r k q ∧
      prefixDecisions E C L N k X Y o P R i U t r := by
  have pre := (d.good sk).1
  have data : TwoStep.Data E C X Y := ⟨d.H,d.ac,pre,d.valid X Y pre⟩
  obtain ⟨t',nt',den⟩ := mixRestrictions data law top req i
  have incl := (ordinalComparison E d.H k i (d.ordinal sk) (d.ordinal st)).2.2.2.1.mpr ki
  have req' : request E C L N k X Y o P q t' := by
    refine ⟨req.1,nt',?_⟩
    intro b hb bq
    obtain ⟨v,hv,vb,x,w,xn,xu,xw,dx,dw⟩ := den b hb bq
    obtain ⟨l,hl,lv,y,z,_,_,yz,lz,dy⟩ := req.2.2 v hv (data.tr hv hb req.1.1 vb bq)
    have xy := decidesUnique data law top wf hl (decidesDown data hv hl lv dx) dy
    subst y
    exact ⟨l,hl,data.tr hl hv hb lv vb,w,z,closed x w xn xu xw,
      stageRestrict d.H d.sys st sj (.inl ij) xu xw,nested d.H incl xw yz,lz,
      decidesDown data hv hl lv dw⟩
  obtain ⟨r,mr,rq,ds⟩ := ih k X Y Z o P R B q t' kn ki sk st top to' req'
  refine ⟨r,mr,rq,?_⟩
  intro b hb br
  obtain ⟨v,hv,vb,p,w,vp,_,hw,vw,dw⟩ := ds b hb br
  have hp := stageRestrict d.H d.sys sk st ki hv vp
  have vr := (d.good st).1.2.2.2 v b r hv hb mr.1 vb br
  have pq := d.restrictLE sk st ki hv mr.1 vp rq vr
  obtain ⟨l,hl,lp,x,y,xn,xu,xy,dx,dy⟩ := den p hp pq
  have wy := decidesUnique data law top wf hl (decidesDown data hp hl lp dw) dy
  subst y
  obtain ⟨c,hc,cv,cl,_⟩ := d.amalgamate sk st ki hv hl vp lp
  have trans := (d.good st).1.2.2.2
  exact ⟨c,hc,trans c v b hc hv hb cv vb,l,x,w,cl,xn,xu,xy,trans c v w hc hv hw cv vw,dx⟩


omit d

open Core.ForcingSyntax

namespace Slice
def meet (E : A → A → Prop) (C : Atomic.Codes) (N i P R u s D p y : A) :=
  ∃ x w z v h, E x D ∧ E x N ∧ isRestriction E x i w ∧ graphValue E x i z ∧
    E v P ∧ stronger E R v p ∧ stronger E R v w ∧ isName E P h ∧
    Atomic.test E C.member P R h u v ∧ below E C P R u s h y v ∧ below E C P R u s h z v

def hits (E : A → A → Prop) (C : Atomic.Codes) (N i P R U V u s b m : A) :=
  ∀ D, E D N → openTest E U V D → ∀ p y, E p P → stronger E R p b → isName E P y →
    Atomic.test E C.member P R y u p → below E C P R u s y m p → meet E C N i P R u s D p y

/-- The very same lifted model l is used on every piece of the antichain. -/
def forcedMaster (E : A → A → Prop) (C : Atomic.Codes) (P R u s l m p : A) :=
  forces E C P R Set.univ ![u,s,l,m] (parse (masterF 0 1 2 3)) Fin.elim0 p

def masterHits (E : A → A → Prop) (C : Atomic.Codes) (N i P R U V u s r l : A) :=
  ∀ m, isName E P m → Atomic.test E C.member P R m u r →
    forcedMaster E C P R u s l m r → hits E C N i P R U V u s r m

end Slice

/-- A name for the second coordinate, with the two tests needed before
appending it. The second test uses arbitrary common lower bound names. -/
def coordinate (E : A → A → Prop) (C : Atomic.Codes) (L : Names.Codes)
    (N k X Y o P R B i U V u s t r : A) :=
  ∃ m, E m B ∧ Atomic.test E C.member P R m u r ∧
    (∀ v p x w z, E v P → stronger E R v r → isRestriction E v k p →
      E x N → E x U → isRestriction E x i w → stronger E R v w →
      decides E C L X Y o t p x → graphValue E x i z → below E C P R u s m z v) ∧
    Slice.hits E C N i P R U V u s r m

include d in
theorem appendCoordinate (sk : stage E F k X Y Z) (st : stage E F i P R B)
    (sj : stage E F j U V D) (ki : E k i ∨ k = i) (n : Omega.nextSet E i j)
    {u s : A} (hu : graphValue E Q i u) (hs : graphValue E S i s)
    (mr : master E P R N r) (rq : isRestriction E r k q)
    (dec : prefixDecisions E C L N k X Y o P R i U t r)
    (choice : coordinate E C L N k X Y o P R B i U V u s t r) :
    ∃ b, solution E C L N k X Y o U V q t b := by
  obtain ⟨m,hm,mem,low,hit⟩ := choice
  obtain ⟨b,⟨hb,ap⟩,_⟩ := d.append st sj n hu mr.1 hm mem
  obtain ⟨br,bm⟩ := splitAppend d.H (d.fn st mr.1) ap
  refine ⟨b,finish d sk st sj ki n hu hs rq br bm ?_ dec low⟩
  apply masterOfSlices d st sj n hu hs hb
  intro D' dn od c p y hc cb cp cy
  have ij := (n i).mpr (.inr rfl)
  obtain ⟨y',p',cy',hy,cp',hp,my⟩ := d.atCoordinate st sj ij hu hc
  have ey := ((d.fn sj hc).1.2 i ij).unique cy cy'
  have ep := (existsRestriction E d.H c i).unique cp cp'
  subst y' p'
  obtain ⟨_,_,_,_,_,_,st',_,_,_,_,_,_,names⟩ := d.get sj (d.earlier sj) ij
  obtain ⟨rfl,rfl,rfl⟩ := stageUnique d.H d.sys st st'
  exact hit D' dn od p y hp (d.restrictLE st sj (.inl ij) hc hb cp br cb)
    (names y hy) my (d.compareAt st sj ij hu hs hc hb cb cy bm cp)

/-- Remaining elementary submodel and local properness obligations. -/
def localChoices (E : A → A → Prop) (C : Atomic.Codes) (L : Names.Codes) :=
  ∀ K a Q S T F k θ N i j, Setup E C L K a Q S T F k θ N →
    E j N → (E j a ∨ j = a) → Omega.nextSet E i j →
    ∀ P R B U V D, stage E F i P R B → stage E F j U V D →
    (∀ x w, E x N → E x U → isRestriction E x i w → E w N) ∧
    ∀ l X Y Z o t q r u s, E l N → (E l i ∨ l = i) → stage E F l X Y Z →
      greatest E X Y o → isRestriction E T l o → graphValue E Q i u → graphValue E S i s →
      request E C L N l X Y o U q t → master E P R N r → isRestriction E r l q →
      prefixDecisions E C L N l X Y o P R i U t r →
      coordinate E C L N l X Y o P R B i U V u s t r

theorem stepOfLocalChoices (H : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (wf : WellFounded E) (res : Specs.JointFoundations.FND02.Decisions.result E C L)
    (choices : localChoices E C L) : Specs.JointFoundations.FND02.MasterSuccessor.step E C L := by
  intro K a Q S T F k θ N i j h jn ja n ih l X Y Z o U V D q t ln lj sk sj top to' req
  have valid : ∀ P R, isPreorder E P R → Core.Mixing.valid E C P R := by
    intro P R pre
    obtain ⟨m,_,e⟩ := AtomicProof.regularity H pre C (res.2.1 P R)
    exact ⟨res.2.1 P R,m,e⟩
  have ctx : Context E C true a Q S T F := ⟨H,ac,valid,h.ord,h.data,h.sys,h.fac⟩
  rcases lj with lj|rfl
  · have ij := (n i).mpr (.inr rfl)
    have li := (n l).mp lj
    obtain ⟨P,R,B,u,s,_,st,hu,hs,_⟩ := ctx.get sj (ctx.earlier sj) ij
    obtain ⟨closed,choose⟩ := choices K a Q S T F k θ N i j h jn ja n P R B U V D st sj
    obtain ⟨r,mr,rq,dec⟩ := predecessor ctx wf res.1 sk st sj li ij ln closed top to' req ih
    exact appendCoordinate ctx sk st sj li n hu hs mr rq dec
      (choose l X Y Z o t q r u s ln li sk top to' hu hs req mr rq dec)
  obtain ⟨rfl,rfl,rfl⟩ := stageUnique H h.sys sk sj
  exact ⟨q,sameStage H h.sys sk req⟩


open private ExtensionProof.ambient from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_01
open private ambientChoice from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AmbientSets
open Specs.JointFoundations.FND02 (forcingConclusion Params)
open Specs.JointFoundations.FND02.Decisions (result supported)
open Specs.JointFoundations.FND02.LiftMaster
open Specs.JointFoundations.FND02.SmallNames

/-- The remaining construction is entirely in the ground. The local
forcing tests and both forms of the lift are available for the same codes. -/
def remaining (C : Atomic.Codes) (L : Names.Codes) :=
  result (A := ZFSet.{u}) Vmem C L →
  ground (A := ZFSet.{u}) Vmem C L →
  (∀ {α : Type} (φ : Form α), ∃ f : Form (Params α),
    supported.{u} (fun M _ => Specs.JointFoundations.FND02.extensionFacts L M ∧
      forcingConclusion C L φ f M)) →
  groundLift (A := ZFSet.{u}) Vmem C L →
  (∀ (M : ZFSet.{u}) [Nonempty ↥M], Core.transSet Vmem M →
      let B := inner Vmem M
      modelsZF B → Core.satisfies B choiceAx default →
      result B C L ∧ absolute Vmem L M ∧ ground B C L ∧
      actual L M ∧ groundLift B C L ∧ genericLift L M) →
  localChoices (A := ZFSet.{u}) Vmem C L ∧
    ∀ (M : ZFSet.{u}) [Nonempty ↥M], Core.transSet Vmem M →
      let B := inner Vmem M
      modelsZF B → Core.satisfies B choiceAx default → localChoices B C L

theorem assemble (build : ∀ C L, remaining.{u} C L) (lift : liftMaster_type.{u}) :
    masterSuccessor_type.{u} := by
  obtain ⟨C,L,res,g,tests,gl,ext⟩ := lift
  obtain ⟨c,m⟩ := build C L res g tests gl ext
  have wf : WellFounded (fun x y : ZFSet.{u} => x ∈ y) :=
    Subrelation.wf (fun h => ZFSet.rank_lt_of_mem h)
      (InvImage.wf ZFSet.rank wellFounded_lt)
  refine ⟨C,L,res,stepOfLocalChoices ExtensionProof.ambient ambientChoice wf res c,?_⟩
  intro M inst tr B H ac
  obtain ⟨r,ab,_⟩ := ext M tr H ac
  have wf' : WellFounded B := InvImage.wf (fun x : ↥M => x.val) wf
  exact ⟨r,ab,stepOfLocalChoices H ac wf' r (m M tr H ac),realizeSolution res.1 M tr H ac r⟩


/-- Mix any definable dense family of witnesses, choosing a representative
from the system without changing the values on the antichain. -/
theorem mixFamily (data : TwoStep.Data E C P R) {u s I J : A}
    (it : Iteration E C P R u s B I J) (hr : E r P)
    (W : A → A → Prop) (code : ∃ n, ∃ f : ClassRec.Rel n, ∃ v : Fin n → A,
      ∀ a x, instanceRel E f v a x ↔ W a x)
    (den : Atomic.denseAt E P R (fun b => ∃ y, W b y) r)
    (good : ∀ b y, E b P → W b y → isName E P y ∧ Atomic.test E C.member P R y u b) :
    ∃ m, E m B ∧ Atomic.test E C.member P R m u r ∧
      Atomic.denseAt E P R (fun v => ∃ a y, E a P ∧ stronger E R v a ∧ W a y ∧
        Atomic.test E C.equal P R m y v) r := by
  obtain ⟨D',f,anti,g,ok,cover⟩ := Mixing.Context.decide (TwoStep.Data.ctx data)
    (F := W) code den
  have ass : Core.Mixing.assignment E P R D' f :=
    ⟨anti,g,fun b y by' =>
      (good b y (anti.1 b ((g.1.1 b).mpr ⟨y,by'⟩)) (ok b y by')).1⟩
  obtain ⟨x,nx,_,mix⟩ := (Mixing.ground E data.H data.ac C P R data.ord data.V).1 D' f ass
  have mx : Atomic.test E C.member P R x u r := by
    apply ((data.V.2.1 x u).2.2 r hr).mp
    intro b hb br
    obtain ⟨v,hv,vb,a,ha,va⟩ := cover b hb br
    obtain ⟨y,ay⟩ := (g.1.1 a).mp ha
    have ap := anti.1 a ha
    exact ⟨v,hv,vb,data.down ap hv va (data.substMem ap
      (data.symEq ap (mix a y ay)) (good a y ap (ok a y ay)).2)⟩
  obtain ⟨m,hm,xm⟩ := it.cover r x hr nx mx
  refine ⟨m,hm,data.substMem hr xm mx,?_⟩
  intro b hb br
  obtain ⟨v,hv,vb,a,ha,va⟩ := cover b hb br
  obtain ⟨y,ay⟩ := (g.1.1 a).mp ha
  have ap := anti.1 a ha
  exact ⟨v,hv,vb,a,y,ap,va,ok a y ay,
    Mixing.Context.compose (TwoStep.Data.ctx data) x m y v hv
      ((data.V.2.2 m x).2.1 r v hr hv (data.tr hv hb hr vb br) (data.symEq hr xm))
      ((data.V.2.2 x y).2.1 a v ap hv va (mix a y ay))⟩

open private Mixing.Context.transport from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Mixing

/-- Substitution for the free parameters of a fixed forcing test. Bound
variables agree because we use the same witness at an existential. -/
theorem substituteParams (dt : TwoStep.Data E C P R) {α : Type} {n : ℕ} (φ : Tree α n) :
    ∀ (v w : α → A) (b : Fin n → A) p, E p P →
      (∀ j, Atomic.test E C.equal P R (v j) (w j) p) →
      forces E C P R Set.univ v φ b p → forces E C P R Set.univ w φ b p := by
  have atom {k} {v w : α → A} (b : Fin k → A) {p} (hp : E p P)
      (eq : ∀ j, Atomic.test E C.equal P R (v j) (w j) p) (j : α ⊕ Fin k) :
      Atomic.test E C.equal P R (Sum.elim v b j) (Sum.elim w b j) p := by
    cases j with
    | inl i => exact eq i
    | inr i => exact dt.selfEq hp (b i)
  have comp := Mixing.Context.compose (TwoStep.Data.ctx dt)
  induction φ with
  | bot => exact fun _ _ _ _ _ _ bad => bad
  | equal i j =>
    intro v w b p hp eq he
    exact comp _ _ _ p hp (dt.symEq hp (atom b hp eq i))
      (comp _ _ _ p hp he (atom b hp eq j))
  | member i j =>
    intro v w b p hp eq hm
    exact Mixing.Context.transport (TwoStep.Data.ctx dt) hp (atom b hp eq i) (atom b hp eq j) hm
  | neg t ih =>
    intro v w b p hp eq h q hq qp g
    exact h q hq qp (ih w v b q hq
      (fun i => dt.symEq hq ((dt.V.2.2 _ _).2.1 p q hp hq qp (eq i))) g)
  | conj t u ih jh =>
    intro v w b p hp eq h
    exact ⟨ih v w b p hp eq h.1,jh v w b p hp eq h.2⟩
  | ex t ih =>
    intro v w b p hp eq h q hq qp
    obtain ⟨r,hr,rq,x,nx,ux,g⟩ := h q hq qp
    have rp := dt.tr hr hq hp rq qp
    exact ⟨r,hr,rq,x,nx,ux,ih v w (Fin.snoc b x) r hr
      (fun i => (dt.V.2.2 _ _).2.1 p r hp hr rp (eq i)) g⟩

/-- Local equality to forced masters on dense refinements makes the
representative of the mixed name a forced master at r itself. -/
theorem mixedMaster (dt : TwoStep.Data E C P R) {u s l m : A} (hr : E r P)
    (den : Atomic.denseAt E P R (fun q => ∃ y, Atomic.test E C.equal P R m y q ∧
      Slice.forcedMaster E C P R u s l y q) r) : Slice.forcedMaster E C P R u s l m r := by
  apply ((dt.goodF ![u,s,l,m] (parse (masterF 0 1 2 3)) Fin.elim0).2.1 r hr).mp
  intro p hp pr
  obtain ⟨q,hq,qp,y,eq,fm⟩ := den p hp pr
  refine ⟨q,hq,qp,substituteParams dt (parse (masterF 0 1 2 3))
    ![u,s,l,y] ![u,s,l,m] Fin.elim0 q hq ?_ fm⟩
  intro j
  fin_cases j
  · exact dt.selfEq hq u
  · exact dt.selfEq hq s
  · exact dt.selfEq hq l
  · exact dt.symEq hq eq

include d in
/-- Mix the masters, carry the lower bound through the mixing, then
apply the dense-slice criterion to the resulting single master. -/
theorem coordinateOfDense (sk : stage E F k X Y Z) (st : stage E F i P R B)
    (sj : stage E F j U V D) (ki : E k i ∨ k = i) (n : Omega.nextSet E i j)
    {u s : A} (hu : graphValue E Q i u) (hs : graphValue E S i s) (hr : E r P)
    (W : A → A → Prop) (code : ∃ n, ∃ f : ClassRec.Rel n, ∃ v : Fin n → A,
      ∀ a x, instanceRel E f v a x ↔ W a x)
    (den : Atomic.denseAt E P R (fun b => ∃ y, W b y) r)
    (good : ∀ b y, E b P → W b y → isName E P y ∧ Atomic.test E C.member P R y u b)
    (low : ∀ a m, E a P → W a m →
      ∀ v p x w z, E v P → stronger E R v a → isRestriction E v k p →
      E x N → E x U → isRestriction E x i w → stronger E R v w →
      decides E C L X Y o t p x → graphValue E x i z → below E C P R u s m z v)
    {l : A} (fm : ∀ a y, E a P → W a y → Slice.forcedMaster E C P R u s l y a)
    (hit : Slice.masterHits E C N i P R U V u s r l) :
    coordinate E C L N k X Y o P R B i U V u s t r := by
  have pre := (d.good st).1
  have data : TwoStep.Data E C P R := ⟨d.H,d.ac,pre,d.valid P R pre⟩
  have ord := (d.good sk).1
  have datak : TwoStep.Data E C X Y := ⟨d.H,d.ac,ord,d.valid X Y ord⟩
  obtain ⟨_,_,it,_⟩ := d.step st sj n hu hs
  obtain ⟨m,hm,mem,cover⟩ := mixFamily data it hr W code den good
  refine ⟨m,hm,mem,?_,?_⟩
  · intro v p x w z hv vr vp xn xu xw vw dx xz
    apply ((data.goodF ![s,u,u] edge ![z,m]).2.1 v hv).mp
    intro b hb bv
    obtain ⟨l,hl,lb,a,y,ha,la,wy,eq⟩ := cover b hb (data.tr hb hv hr bv vr)
    obtain ⟨p',lp,_⟩ := existsRestriction E d.H l k
    have lv := data.tr hl hb hv lb bv
    have pp := d.restrictLE sk st ki hl hv lp vp lv
    have dx' := decidesDown datak (stageRestrict d.H d.sys sk st ki hv vp)
      (stageRestrict d.H d.sys sk st ki hl lp) pp dx
    have hw := stageRestrict d.H d.sys st sj (.inl ((n i).mpr (.inr rfl))) xu xw
    have yz := low a y ha wy l p' x w z hl la lp xn xu xw (data.tr hl hv hw lv vw) dx' xz
    exact ⟨l,hl,lb,data.substLE hl (data.symEq hl eq) (data.selfEq hl z) yz⟩
  apply hit m (it.names m hm) mem
  apply mixedMaster data hr
  intro p hp pr
  obtain ⟨q,hq,qp,a,y,ha,qa,wy,eq⟩ := cover p hp pr
  exact ⟨q,hq,qp,y,eq,(data.goodF ![u,s,l,y] (parse (masterF 0 1 2 3)) Fin.elim0).1
    a q ha hq qa (fm a y ha wy)⟩

namespace Elementary
open Codes Core.Truth
variable {N H G J θ : A} {K : SyntaxPrograms.{w}}
abbrev Part (E : A → A → Prop) (N : A) := {x : A // E x N}
abbrev rel (E : A → A → Prop) (N : A) (a b : Part E N) := E a.val b.val

structure Inclusion (E : A → A → Prop) (N H : A) : Prop where
  incl : ∀ x, E x N → E x H
  agree : ∀ {α : Type} [Fintype α] (φ : Form α) (v : α → Part E N),
    Core.truth (rel E N) φ v ↔
      Core.truth (rel E H) φ (fun i => ⟨(v i).val,incl _ (v i).property⟩)

theorem graphMem (z : modelsZF E) (m : Forcing.membershipGraph E N G)
    (x y : Part E N) : graphValue E G x.val y.val ↔ rel E N x y := by
  constructor
  · rintro ⟨t,ht,xy⟩
    obtain ⟨a,b,_,_,ab,p⟩ := (m t).mp ht
    obtain ⟨ea,eb⟩ := (pairEquality E z _ _ _ _ _ _ xy p).mp rfl
    exact show E x.val y.val by rwa [ea,eb]
  intro h
  obtain ⟨t,p,_⟩ := pairExists E z x.val y.val
  exact ⟨t,(m t).mpr ⟨x.val,y.val,x.property,y.property,h,p⟩,p⟩

theorem inclusionOfCodes (z : modelsZF E) (ng : Forcing.membershipGraph E N G)
    (hj : Forcing.membershipGraph E H J)
    (el : Core.satisfies E (Truth.elementary K.val (0 : Fin 4) 1 2 3) ![N,G,H,J]) :
    Inclusion E N H := by
  obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists E z
  obtain ⟨D,law,rep,_⟩ := K.property E z o ho
  have ctx : Truth.Context D K.val := ⟨z,ho,law,rep⟩
  unfold Truth.elementary Truth.inclusion at el
  rw [Codes.sat_inf,subSpec,withOmega ctx] at el
  have sub : Sub E false N G N H J H := el.1
  have ag : TotalAgreement D K.val false N G N H J H := by
    exact (agreementSpec ctx false _ _ _ _ _ _ _ _ _ rfl rfl sub).mp el.2
  have inc := sub.2.2.1
  refine ⟨inc,?_⟩
  intro α _ φ v
  let e := Fintype.equivFin α
  let f := fun i => (e i).val
  obtain ⟨s,hs,hv⟩ := (finiteSat E z o ho D K.val law rep N G sub.1
    (Fintype.card α) ⊥ (v ∘ e.symm)).1
  have read (i) : graphValue E s (D.ops.num (f i)).val (v i).val := by
    simpa only [Function.comp_apply,Equiv.symm_apply_apply,f] using hv (e i)
  have hs' : Omega.finiteSeq E H o s := ⟨hs.1,fun a b h => inc b (hs.2 a b h)⟩
  have valid := (law.accept_num false 0 (code (tree f φ))).mpr
    ((treeAgreement.2.2 _ _ _).mpr ⟨_,rfl,plain f φ⟩)
  exact (standardSat E z o ho D K.val law rep N G sub.1 (rel E N) (graphMem z ng)
    φ f v s hs read).symm.trans ((ag _ valid s hs).trans
      (standardSat E z o ho D K.val law rep H J sub.2.1 (rel E H) (graphMem z hj)
        φ f _ s hs' read))

variable (h : Inclusion E N H)
include h

omit [Nonempty A] in
theorem witness {α : Type} [Fintype α] (φ : Form (Option α)) (v : α → Part E N)
    (x : Part E H)
    (hx : Core.truth (rel E H) φ (fun j => j.elim x fun i =>
      ⟨(v i).val,h.incl _ (v i).property⟩)) :
    ∃ y : Part E H, E y.val N ∧ Core.truth (rel E H) φ (fun j => j.elim y fun i =>
      ⟨(v i).val,h.incl _ (v i).property⟩) := by
  let _ := interpret (rel E H)
  let _ := interpret (rel E N)
  have ex := (h.agree (exist φ) v).mpr ((existClause _ φ).mpr ⟨x,hx⟩)
  obtain ⟨y,hy⟩ := (existClause _ φ).mp ex
  refine ⟨⟨y.val,h.incl _ y.property⟩,y.property,?_⟩
  have u := (h.agree φ (fun j => j.elim y v)).mp hy
  convert u using 1
  funext j
  cases j <;> rfl


open private NameProof.pairDown NameProof.pairUp NameProof.pairReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
variable (tr : Core.transSet E H) (z : modelsZF E)
include tr z

theorem predMem (jn : E j N) (n : Omega.nextSet E i j) (oi : isOrdSet E i) :
    E i N := by
  let j' : Part E H := ⟨j,h.incl j jn⟩
  let i' : Part E H := ⟨i,tr j j'.property i ((n i).mpr (.inr rfl))⟩
  let φ := Core.successor (none : Option (Fin 1)) (some 0)
  have iffNext (y : Part E H) :
      Core.truth (rel E H) φ (fun l => l.elim y ![j']) ↔ Omega.nextSet (rel E H) y j' := by
    let _ := interpret (rel E H)
    simp only [Core.truth,φ,Core.successor,univClause,Formula.realize_iff,Formula.realize_sup,
      memReal,eqReal,Option.elim,Omega.nextSet]
    rfl
  have hi : Omega.nextSet (rel E H) i' j' := fun x =>
    (n x.val).trans (or_congr Iff.rfl ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩)
  obtain ⟨y,yn,hy⟩ := witness h φ ![⟨j,jn⟩] i' ((iffNext i').mpr hi)
  have ynext := (iffNext y).mp hy
  rcases (ynext i').mp ((n i).mpr (.inr rfl)) with iy|e
  · rcases (n y.val).mp ((ynext y).mpr (.inr rfl)) with yi|e
    · exact (noLoop z i (oi.1 y.val yi i iy)).elim
    exact e ▸ yn
  exact (show y.val = i from (congrArg Subtype.val e).symm) ▸ yn

omit z [Nonempty A] in
theorem valueMem {f x y : A} (fn : E f N) (xn : E x N) (g : graphValue E f x y)
    (uniq : ∀ u, graphValue E f x u → y = u) : E y N := by
  let f' : Part E H := ⟨f,h.incl f fn⟩
  obtain ⟨xh,yh,e⟩ := NameProof.graphDown tr (x := f') g
  let _ : Nonempty (Part E H) := ⟨f'⟩
  obtain ⟨u,un,hu⟩ := witness h (Core.eval (some (0 : Fin 2)) (some 1) none)
    ![⟨f,fn⟩,⟨x,xn⟩] ⟨y,yh⟩ ((realEval (E := rel E H) _ _ _ _).mpr e)
  have gu : graphValue (rel E H) f' ⟨x,xh⟩ u := (realEval _ _ _ _).mp hu
  exact (uniq u.val (NameProof.graphUp tr gu)).symm ▸ un

theorem pairMem {x y p : A} (pn : E p N) (e : kuratowski E x y p) :
    E x N ∧ E y N := by
  let p' : Part E H := ⟨p,h.incl p pn⟩
  obtain ⟨xh,yh,k⟩ := NameProof.pairDown tr (z := p') e
  let _ : Nonempty (Part E H) := ⟨p'⟩
  let _ := interpret (rel E H)
  let φ := Core.pair (some (none : Option (Fin 1))) none (some (some 0))
  obtain ⟨u,un,hu⟩ := witness h (exist φ) ![⟨p,pn⟩] ⟨x,xh⟩
    ((existClause _ φ).mpr ⟨⟨y,yh⟩,(NameProof.pairReal _ _ _ _).mpr k⟩)
  obtain ⟨v,hv⟩ := (existClause _ φ).mp hu
  have uv : kuratowski (rel E H) u v p' := (NameProof.pairReal _ _ _ _).mp hv
  have xu := ((pairEquality E z _ _ _ _ _ _ e (NameProof.pairUp tr uv)).mp rfl).1
  have xn : E x N := xu.symm ▸ un
  obtain ⟨w,wn,hw⟩ := witness h (Core.pair (some (0 : Fin 2)) none (some 1))
    ![⟨x,xn⟩,⟨p,pn⟩] ⟨y,yh⟩ ((NameProof.pairReal _ _ _ _).mpr k)
  have xw : kuratowski (rel E H) ⟨x,xh⟩ w p' := (NameProof.pairReal _ _ _ _).mp hw
  have yw := ((pairEquality E z _ _ _ _ _ _ e (NameProof.pairUp tr xw)).mp rfl).2
  exact ⟨xn,yw.symm ▸ wn⟩

omit h z [Nonempty A] in
theorem restrictionAbs (x i y : Part E H) :
    isRestriction (rel E H) x i y ↔ isRestriction E x.val i.val y.val := by
  have test (b : Part E H) :
      (∃ a : Part E H, rel E H a i ∧ ∃ c, kuratowski (rel E H) a c b) ↔
      (∃ a, E a i.val ∧ ∃ c, kuratowski E a c b.val) := by
    constructor
    · rintro ⟨a,ai,c,k⟩
      exact ⟨a.val,ai,c.val,NameProof.pairUp tr k⟩
    rintro ⟨a,ai,c,k⟩
    obtain ⟨ha,hc,k'⟩ := NameProof.pairDown tr (z := b) k
    exact ⟨⟨a,ha⟩,ai,⟨c,hc⟩,k'⟩
  constructor
  · intro m b
    constructor
    · intro by'
      let u : Part E H := ⟨b,tr _ y.property _ by'⟩
      exact ⟨((m u).mp by').1,(test u).mp ((m u).mp by').2⟩
    rintro ⟨bx,l⟩
    let u : Part E H := ⟨b,tr _ x.property _ bx⟩
    exact (m u).mpr ⟨bx,(test u).mpr l⟩
  intro m b
  exact (m b.val).trans (and_congr_right' (test b).symm)

theorem restrictMem {x y : A} (xn : E x N) (in' : E i N) (yh : E y H)
    (r : isRestriction E x i y) : E y N := by
  let x' : Part E H := ⟨x,h.incl x xn⟩
  let i' : Part E H := ⟨i,h.incl i in'⟩
  let _ : Nonempty (Part E H) := ⟨x'⟩
  have e := (restrictionAbs tr x' i' ⟨y,yh⟩).mpr r
  obtain ⟨u,un,hu⟩ := witness h (Core.restriction (some (0 : Fin 2)) (some 1) none)
    ![⟨x,xn⟩,⟨i,in'⟩] ⟨y,yh⟩ ((realRestr (E := rel E H) _ _ _ _).mpr e)
  have ru : isRestriction (rel E H) x' i' u := (realRestr _ _ _ _).mp hu
  exact ((existsRestriction E z x i).unique r ((restrictionAbs tr x' i' u).mp ru)).symm ▸ un


theorem stageMem {a Q S T F P R B : A} {C : Atomic.Codes}
    (sys : System E C true a Q S T F) (fn : E F N) (in' : E i N)
    (st : stage E F i P R B) : E P N ∧ E R N ∧ E B N := by
  obtain ⟨b,_,g⟩ := sys.dom
  obtain ⟨p,d,fp,pr,db⟩ := st
  have pn := valueMem h tr fn in' fp
    (fun _ e => (g.1.2 i ((g.1.1 i).mpr ⟨p,fp⟩)).unique fp e)
  obtain ⟨dn,bn⟩ := pairMem h tr z pn db
  exact ⟨(pairMem h tr z dn pr).1,(pairMem h tr z dn pr).2,bn⟩

end Elementary

open SmallNamesProof (InH dataOfReg productSmall)
open private NameProof.pairDown from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
variable {K : SyntaxPrograms.{w}} {θ χ : A}

theorem modelInclusion (z : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (reg : Core.satisfies E (regularUncountable 0) ![θ])
    (model : properModel E K F Q θ N) :
    ∃ H, Core.transSet E H ∧ Elementary.Inclusion E N H ∧
      ∀ x y, E x H → setIncl E y x → E y H := by
  obtain ⟨H,g,j,lev,ng,hj,el⟩ := model.2.2.2
  obtain ⟨o,data⟩ := dataOfReg z ac reg
  obtain ⟨H',hl⟩ := HProof.level data
  have e : H = H' := (HProof.levelReal data hl ![θ,H] 0 1 rfl).mp lev
  subst H'
  have tr := HProof.tr data hl
  refine ⟨H,tr,Elementary.inclusionOfCodes (K := K) z ng hj el,?_⟩
  intro x y hx sub
  exact HProof.close data hl (HProof.sub data sub (HProof.sm data hl hx))
    (fun a ha => tr x hx a (sub a ha))

theorem prefixClosed (z : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (h : Setup E C L K a Q S T F χ θ N) (jn : E j N) (ja : E j a ∨ j = a)
    (n : Omega.nextSet E i j) :
    E i N ∧ ∀ x y, E x N → isRestriction E x i y → E y N := by
  obtain ⟨H,tr,inc,sub⟩ := modelInclusion z ac h.high h.model
  have ij := (n i).mpr (.inr rfl)
  have oj : isOrdSet E j := ja.elim (ordMember h.ord) (fun e => e.symm ▸ h.ord)
  have inn := Elementary.predMem inc tr z jn n (ordMember oj ij)
  exact ⟨inn,fun x y xn r => Elementary.restrictMem inc tr z xn inn
    (sub x y (inc.incl x xn) fun b hb => ((r b).mp hb).1) r⟩

theorem stageModel (z : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (h : Setup E C L K a Q S T F χ θ N) (inn : E i N) (st : stage E F i P R B) :
    properModel E K P R θ N ∧ E B N ∧ InH E χ P ∧ InH E χ R ∧ InH E χ B := by
  obtain ⟨H,tr,inc,_⟩ := modelInclusion z ac h.high h.model
  obtain ⟨pn,rn,bn⟩ := Elementary.stageMem inc tr z h.sys h.model.1 inn st
  refine ⟨⟨pn,rn,h.model.2.2⟩,bn,?_⟩
  obtain ⟨o,data⟩ := dataOfReg z ac h.reg
  obtain ⟨M,hl⟩ := HProof.level data
  have tm := HProof.tr data hl
  have real (x : A) : InH E χ x ↔ E x M :=
    (HProof.realH data ![x,χ] 0 1 rfl).trans (hl x).symm
  have fm := (real F).mp (h.size F (.inr (.inl rfl)))
  obtain ⟨p,d,fp,pr,db⟩ := st
  obtain ⟨_,pm,_⟩ := NameProof.graphDown tm (x := ⟨F,fm⟩) fp
  obtain ⟨dm,bm,_⟩ := NameProof.pairDown tm (z := ⟨p,pm⟩) db
  obtain ⟨pm',rm,_⟩ := NameProof.pairDown tm (z := ⟨d,dm⟩) pr
  exact ⟨(real P).mpr pm',(real R).mpr rm,(real B).mpr bm⟩


theorem smallValue (z : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (reg : Core.satisfies E (regularUncountable 0) ![χ])
    {f x y : A} (hf : InH E χ f) (g : graphValue E f x y) : InH E χ y := by
  obtain ⟨o,data⟩ := dataOfReg z ac reg
  obtain ⟨M,hl⟩ := HProof.level data
  have real (x : A) : InH E χ x ↔ E x M :=
    (HProof.realH data ![x,χ] 0 1 rfl).trans (hl x).symm
  obtain ⟨_,ym,_⟩ := NameProof.graphDown (HProof.tr data hl) (x := ⟨f,(real f).mp hf⟩) g
  exact (real y).mpr ym

theorem smallSubset (z : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (reg : Core.satisfies E (regularUncountable 0) ![χ])
    {x y : A} (hx : InH E χ x) (sub : setIncl E y x) : InH E χ y := by
  obtain ⟨o,data⟩ := dataOfReg z ac reg
  obtain ⟨M,hl⟩ := HProof.level data
  have real (x : A) : InH E χ x ↔ E x M :=
    (HProof.realH data ![x,χ] 0 1 rfl).trans (hl x).symm
  have xm := (real x).mp hx
  exact (real y).mpr (HProof.close data hl (HProof.sub data sub (HProof.sm data hl xm))
    (fun a ha => HProof.tr data hl x xm a (sub a ha)))

include d in
theorem coordinateNames (h : Setup E C L K a Q S T F χ θ N)
    (inn : E i N) (st : stage E F i P R B) (sj : stage E F j U V D) (ij : E i j)
    {u s : A} (hu : graphValue E Q i u) (hs : graphValue E S i s) :
    (E u N ∧ smallName E P χ u) ∧ (E s N ∧ smallName E P χ s) ∧
      ∀ x y, E x U → E x N → graphValue E x i y → E y N ∧ smallName E P χ y := by
  obtain ⟨H,tr,inc,_⟩ := modelInclusion d.H d.ac h.high h.model
  have ia := d.incl sj i ij
  have un := Elementary.valueMem inc tr h.model.2.1 inn hu
    (fun _ g => (h.data.1.1.2 i ia).unique hu g)
  have sn := Elementary.valueMem inc tr h.params.2.2.1 inn hs
    (fun _ g => (h.data.2.1.1.2 i ia).unique hs g)
  obtain ⟨_,_,_,u',s',_,st',hu',hs',_,_,fac,_,names⟩ := d.get sj (d.earlier sj) ij
  obtain ⟨rfl,rfl,rfl⟩ := stageUnique d.H d.sys st st'
  have eu := (h.data.1.1.2 i ia).unique hu hu'
  have es := (h.data.2.1.1.2 i ia).unique hs hs'
  subst u' s'
  refine ⟨⟨un,fac.carrier,smallValue d.H d.ac h.reg (h.size Q (by simp)) hu⟩,
    ⟨sn,fac.order,smallValue d.H d.ac h.reg (h.size S (by simp)) hs⟩,?_⟩
  intro x y xu xn xy
  have fn := (d.fn sj xu).1.2 i ij
  obtain ⟨y',_,xy',yb,_⟩ := d.atCoordinate st sj ij hu xu
  have ey := fn.unique xy xy'
  subst y'
  have bm := (stageModel d.H d.ac h inn st).2.2.2.2
  obtain ⟨o,data⟩ := dataOfReg d.H d.ac h.reg
  exact ⟨Elementary.valueMem inc tr xn inn xy (fun _ g => fn.unique xy g),names y yb,
    (HProof.realH data ![y,χ] 0 1 rfl).mpr
      (HProof.hereditary data ((HProof.realH data ![B,χ] 0 1 rfl).mp bm) yb)⟩


namespace Slice
open private Construction.EdgeCode Construction.edgeCode Construction.edgeReal
  from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Iterations
open private NameProof.nameCode from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private SyntaxProof.nameAt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingSyntax
variable {α : Type}
local notation "v0" => none
local notation "v1" => (some none)
local notation "v2" => (some (some none))
local notation "v3" => (some (some (some none)))
local notation "s₂" x:max => some (some x)
local notation "sat" => @Formula.Realize JointFoundations.FND02.L A (interpret E) α

def piece (E : A → A → Prop) (C : Atomic.Codes) (L : Names.Codes)
    (k X Y o P R i U u s t b m : A) :=
  isName E P m ∧ Atomic.test E C.member P R m u b ∧
    ∃ p x z c, isRestriction E b k p ∧ E x U ∧ graphValue E x i z ∧
      check E L o x c ∧ Atomic.test E C.equal X Y t c p ∧ below E C P R u s m z b

def pieceF (C : Atomic.Codes) (L : Names.Codes) (e : TupleForm 7)
    (k X Y o P R i U u s t b m : α) : Form α :=
  HierarchyProof.app NameProof.nameCode Fin.elim0 P m ⊓
  Formula.relabel ![P,R,m,u,b] C.member ⊓
  exist (exist (exist (exist (
    Core.restriction (up b) (up k) v3 ⊓ mem v2 (up U) ⊓ Core.eval v2 (up i) v1 ⊓
    HierarchyProof.app L.checkF (fun _ => up o) v2 v0 ⊓
    Formula.relabel ![up X,up Y,up t,v0,v3] C.equal ⊓
    Formula.relabel ![up P,up R,up u,up s,up m,v1,up b] e))))

private theorem pieceReal {e} (he : Construction.EdgeCode E C e)
    (k X Y o P R i U u s t b m : α) (v : α → A) :
    sat (pieceF C L e k X Y o P R i U u s t b m) v ↔
      piece E C L (v k) (v X) (v Y) (v o) (v P) (v R) (v i) (v U)
        (v u) (v s) (v t) (v b) (v m) := by
  let _ := interpret E
  simp only [pieceF,existClause,Formula.realize_inf,memReal,realEval,realRestr,
    SyntaxProof.nameAt,SyntaxProof.atomAt,Construction.edgeReal he]
  simp only [HierarchyProof.appReal,
    Option.elim,Function.comp_def,and_assoc,piece,check]

/-- Code a choice by a decision of the full condition, the bound at its
last coordinate, and the fixed master formula with parameter l. -/
theorem pieceCode (E : A → A → Prop) (C : Atomic.Codes) (L : Names.Codes)
    (k X Y o P R i U u s t l : A) :
    ∃ n, ∃ f : ClassRec.Rel n, ∃ v : Fin n → A, ∀ b m, instanceRel E f v b m ↔
      piece E C L k X Y o P R i U u s t b m ∧ forcedMaster E C P R u s l m b := by
  obtain ⟨e,he⟩ := Construction.edgeCode E C
  let β := Option (Option (Fin 12))
  let a : Fin 12 → β := fun i => s₂ i
  obtain ⟨f,hf⟩ := forcingFormula.{w} C (parse (masterF 0 1 2 3))
    (a 4) (a 5) v1 ⊤ ![a 8,a 9,a 11,v0] Fin.elim0
  let env : Fin 12 → A := ![k,X,Y,o,P,R,i,U,u,s,t,l]
  refine ⟨12,pieceF C L e (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7)
    (a 8) (a 9) (a 10) v1 v0 ⊓ f,env,fun b m => ?_⟩
  let v : β → A := fun j => j.elim m (fun i => i.elim b env)
  let _ := interpret E
  refine Formula.realize_inf.trans (and_congr
    (pieceReal he (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10) v1 v0 v) ?_)
  have hv : v ∘ ![a 8,a 9,a 11,v0] = ![u,s,l,m] := by funext j; fin_cases j <;> rfl
  have all : {x | Core.satisfies E (⊤ : Form (Option β)) (fun j => j.elim x v)} = Set.univ := by
    ext x
    simp [Core.satisfies]
  have h := hf E v
  rw [hv,all,Subsingleton.elim (v ∘ (Fin.elim0 : Fin 0 → β)) (Fin.elim0 : Fin 0 → A)] at h
  exact h

/-- Local choices may strengthen the deciding prefix b. Every choice
is a master for the same lift, so after mixing we can test at r. -/
def fixed (E : A → A → Prop) (C : Atomic.Codes) (N i P R U V u s r : A) :=
  ∃ l, masterHits E C N i P R U V u s r l ∧
    ∀ x w z b, E x N → E x U → isRestriction E x i w → graphValue E x i z →
      E b P → stronger E R b r → stronger E R b w →
      ∃ v m, E v P ∧ stronger E R v b ∧ isName E P m ∧ Atomic.test E C.member P R m u v ∧
        forcedMaster E C P R u s l m v ∧ below E C P R u s m z v

include d in
theorem ofFixed (wf : WellFounded E) (law : laws E L)
    (sk : stage E F k X Y Z) (st : stage E F i P R B)
    (sj : stage E F j U V D) (ki : E k i ∨ k = i) (n : Omega.nextSet E i j)
    {u s : A} (hu : graphValue E Q i u) (hs : graphValue E S i s) (hr : E r P)
    (top : greatest E X Y o)
    (dec : prefixDecisions E C L N k X Y o P R i U t r)
    (fix : fixed E C N i P R U V u s r) :
    coordinate E C L N k X Y o P R B i U V u s t r := by
  have pre := (d.good st).1
  have data : TwoStep.Data E C P R := ⟨d.H,d.ac,pre,d.valid P R pre⟩
  have ord := (d.good sk).1
  have datak : TwoStep.Data E C X Y := ⟨d.H,d.ac,ord,d.valid X Y ord⟩
  have ij := (n i).mpr (.inr rfl)
  obtain ⟨lift,hit,choose⟩ := fix
  refine coordinateOfDense d sk st sj ki n hu hs hr _ (pieceCode E C L k X Y o P R i U u s t lift)
    ?_ (fun _ _ _ e => ⟨e.1.1,e.1.2.1⟩) ?_ (l := lift) (fun _ _ _ e => e.2) hit
  · intro a ha ar
    obtain ⟨b,hb,ba,p,x,w,bp,xn,xu,xw,bw,dx⟩ := dec a ha ar
    obtain ⟨z,xz⟩ := ((d.fn sj xu).1.1 i).mp ij
    obtain ⟨v,m,hv,vb,nm,mm,fm,mz⟩ := choose x w z b xn xu xw xz hb (data.tr hb ha hr ba ar) bw
    obtain ⟨l,vl,_⟩ := existsRestriction E d.H v k
    have lp := d.restrictLE sk st ki hv hb vl bp vb
    obtain ⟨c,cx,eq⟩ := decidesDown datak (stageRestrict d.H d.sys sk st ki hb bp)
      (stageRestrict d.H d.sys sk st ki hv vl) lp dx
    exact ⟨v,hv,data.tr hv hb ha vb ba,m,⟨nm,mm,l,x,z,c,vl,xu,xz,cx,eq,mz⟩,fm⟩
  rintro b m hb ⟨⟨_,_,l,x',z',c,bl,_,xz',cx,eq,mz'⟩,_⟩ v p x w z hv vb vp _ xu _ _ dx xz
  have pl := d.restrictLE sk st ki hv hb vp bl vb
  have hp := stageRestrict d.H d.sys sk st ki hv vp
  have dx' := decidesDown datak (L := L) (o := o) (t := t) (x := x')
    (stageRestrict d.H d.sys sk st ki hb bl) hp pl ⟨c,cx,eq⟩
  have ex := decidesUnique datak law top wf hp dx dx'
  subst x'
  have ez := ((d.fn sj xu).1.2 i ij).unique xz xz'
  subst z'
  exact data.lower hb hv vb mz'

end Slice

/-- Only the fixed-value local argument remains. No name over an earlier
stage occurs in this test. -/
def singleStage (E : A → A → Prop) (C : Atomic.Codes) (L : Names.Codes) :=
  ∀ K a Q S T F k θ N i j, Setup E C L K a Q S T F k θ N →
    E i N → E j N → Omega.nextSet E i j →
    ∀ P R B U V D u s r, stage E F i P R B → stage E F j U V D →
      graphValue E Q i u → graphValue E S i s → master E P R N r →
      Slice.fixed E C N i P R U V u s r

theorem choicesOfSingle (z : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (wf : WellFounded E) (res : result E C L) (single : singleStage E C L) :
    localChoices E C L := by
  intro K a Q S T F k θ N i j h jn ja n P R B U V D st sj
  obtain ⟨inn,closed⟩ := prefixClosed z ac h jn ja n
  refine ⟨fun x y xn _ xy => closed x y xn xy,?_⟩
  intro l X Y Z o t q r u s _ li sk top _ hu hs _ mr _ dec
  have valid : ∀ P R, isPreorder E P R → Core.Mixing.valid E C P R := by
    intro P R pre
    obtain ⟨m,_,e⟩ := AtomicProof.regularity z pre C (res.2.1 P R)
    exact ⟨res.2.1 P R,m,e⟩
  have ctx : Context E C true a Q S T F := ⟨z,ac,valid,h.ord,h.data,h.sys,h.fac⟩
  exact Slice.ofFixed ctx wf res.1 sk st sj li n hu hs mr.1 top dec
    (single K a Q S T F k θ N i j h inn jn n P R B U V D u s r st sj hu hs mr)

open Specs.JointFoundations.FND02.SmallNames
namespace Quotient
open Core.Reduction Elementary
open private NameProof.pairUp NameProof.pairReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names

variable {H f : A} {α : Type}
local notation "s₂" x:max => some (some x)
local notation "s₃" x:max => some (some (some x))
local notation "s₄" x:max => some (some (some (some x)))
local notation "v0" => none
local notation "v1" => (some none)
local notation "v2" => (some (some none))
local notation "v3" => (some (some (some none)))

/-- Separation in the large level, with parameters from the elementary model. -/
theorem definedSet (z : modelsZF E) (tr : Core.transSet E H) (inc : Inclusion E N H)
    {n : ℕ} (φ : Form (Option (Fin n))) (v : Fin n → Part E N)
    {x : A} (xh : E x H)
    (test : ∀ y : Part E H, Core.truth (rel E H) φ (fun l => l.elim y fun i =>
      ⟨(v i).val,inc.incl _ (v i).property⟩) ↔ E y.val x) : E x N := by
  let _ := interpret (rel E H)
  let ψ := Formula.relabel (Option.map (some : Fin n → Option (Fin n))) φ
  have law (a : Part E H) :
      Core.truth (rel E H) (exactSet ψ none) (fun l => l.elim a fun i =>
        ⟨(v i).val,inc.incl _ (v i).property⟩) ↔ a.val = x := by
    simp only [Core.truth,exactSet,univClause,Formula.realize_iff,memReal,
      ψ,Formula.realize_relabel]
    have eq (y : Part E H) :
        (fun l : Option (Option (Fin n)) => l.elim y (fun l => l.elim a fun i =>
          (⟨(v i).val,inc.incl _ (v i).property⟩ : Part E H))) ∘ Option.map some =
        (fun l : Option (Fin n) => l.elim y fun i => ⟨(v i).val,inc.incl _ (v i).property⟩) := by
      funext l
      cases l <;> rfl
    simp only [eq]
    change (∀ y : Part E H, E y.val a.val ↔ Core.truth (rel E H) φ _) ↔ _
    constructor
    · intro h
      apply extSet z
      intro y
      constructor
      · intro ya
        let b : Part E H := ⟨y,tr _ a.property _ ya⟩
        exact (test b).mp ((h b).mp ya)
      intro yx
      let b : Part E H := ⟨y,tr _ xh _ yx⟩
      exact (h b).mpr ((test b).mpr yx)
    intro ax y
    exact ax.symm ▸ (test y).symm
  obtain ⟨a,an,ha⟩ := witness inc (exactSet ψ none) v ⟨x,xh⟩ ((law _).mpr rfl)
  exact (law a).mp ha ▸ an

omit [Nonempty A] in
theorem graphAbs (tr : Core.transSet E H) (f x y : Part E H) :
    graphValue (rel E H) f x y ↔ graphValue E f.val x.val y.val := by
  constructor
  · exact NameProof.graphUp tr
  intro g
  obtain ⟨_,_,h⟩ := NameProof.graphDown tr (x := f) g
  exact h

def classF (P R x a : α) : Form α :=
  exactSet (mem v0 (some P) ⊓ Core.eval (some R) v0 (some x) ⊓
    Core.eval (some R) (some x) v0) a

def cls (E : A → A → Prop) (P R x a : A) :=
  ∀ y, E y a ↔ E y P ∧ stronger E R y x ∧ stronger E R x y

omit [Nonempty A] in
private theorem classReal (tr : Core.transSet E H) (P R x a : α) (v : α → Part E H) :
    @Formula.Realize JointFoundations.FND02.L _ (interpret (rel E H)) α (classF P R x a) v ↔
      cls E (v P).val (v R).val (v x).val (v a).val := by
  let _ := interpret (rel E H)
  let _ : Nonempty (Part E H) := ⟨v P⟩
  simp only [classF,exactSet,univClause,Formula.realize_iff,Formula.realize_inf,memReal,
    realEval,graphAbs tr,Option.elim,and_assoc]
  constructor
  · intro h y
    constructor
    · intro ya
      exact (h ⟨y,tr _ (v a).property _ ya⟩).mp ya
    intro hy
    exact (h ⟨y,tr _ (v P).property _ hy.1⟩).mpr hy
  intro h y
  exact h y.val

variable (z : modelsZF E) (tr : Core.transSet E H) (inc : Inclusion E N H)
  (proj : Core.Reduction.Projection E P R Q S f)
include z tr inc proj

theorem quotientMapMem (pn : E P N) (rn : E R N) (fh : E f H) : E f N := by
  let φ : Form (Option (Fin 2)) := bex (some 0) (exist
    (Core.pair v1 v0 v2 ⊓ classF (s₃ 0) (s₃ 1) v1 v0))
  apply definedSet z tr inc φ ![⟨P,pn⟩,⟨R,rn⟩] fh
  intro y
  let _ := interpret (rel E H)
  let _ : Nonempty (Part E H) := ⟨y⟩
  simp only [Core.truth,φ,Core.bex,existClause,Formula.realize_inf,memReal,
    NameProof.pairReal,classReal tr,Option.elim]
  constructor
  · rintro ⟨p,hp,a,pa,ca⟩
    obtain ⟨b,pb⟩ := (proj.fn.1.1 p.val).mp hp
    have ab : a.val = b := extSet z fun w => (ca w).trans (proj.classes _ _ pb w).symm
    obtain ⟨l,lf,pl⟩ := pb
    have yl := (pairEquality E z _ _ _ _ _ _ (NameProof.pairUp tr pa) pl).mpr ⟨rfl,ab⟩
    exact yl.symm ▸ lf
  intro yf
  obtain ⟨p,hp,a,pa⟩ := proj.fn.2 y.val yf
  obtain ⟨ph,ah,l⟩ := NameProof.pairDown tr (z := y) pa
  exact ⟨⟨p,ph⟩,hp,⟨a,ah⟩,l,proj.classes p a ⟨y.val,yf,pa⟩⟩

theorem carrierMem (fn : E f N) (qh : E Q H) : E Q N := by
  apply definedSet z tr inc (exist (Core.eval (s₂ (0 : Fin 1)) v0 v1)) ![⟨f,fn⟩] qh
  intro y
  let _ := interpret (rel E H)
  let _ : Nonempty (Part E H) := ⟨y⟩
  simp only [Core.truth,existClause,realEval,graphAbs tr,Option.elim]
  constructor
  · rintro ⟨p,g⟩
    exact (proj.onto y.val).mpr ⟨p.val,g⟩
  intro yq
  obtain ⟨p,g⟩ := (proj.onto y.val).mp yq
  obtain ⟨ph,_⟩ := NameProof.graphDown tr (x := ⟨f,inc.incl f fn⟩) g
  exact ⟨⟨p,ph⟩,g⟩

theorem orderMem (fn : E f N) (rn : E R N) (sh : E S H) : E S N := by
  let φ : Form (Option (Fin 2)) := exist (exist (exist (exist (
    Core.pair v3 v2 (s₄ v0) ⊓ Core.eval (s₄ (some 0)) v1 v3 ⊓
    Core.eval (s₄ (some 0)) v0 v2 ⊓ Core.eval (s₄ (some 1)) v1 v0))))
  apply definedSet z tr inc φ ![⟨f,fn⟩,⟨R,rn⟩] sh
  intro y
  let _ := interpret (rel E H)
  let _ : Nonempty (Part E H) := ⟨y⟩
  simp only [Core.truth,φ,existClause,Formula.realize_inf,NameProof.pairReal,realEval,
    graphAbs tr,Option.elim,and_assoc]
  constructor
  · rintro ⟨b,c,p,q,bc,pb,qc,pq⟩
    obtain ⟨l,ls,kl⟩ := (proj.order pb qc).mp pq
    have yl := (pairEquality E z _ _ _ _ _ _ (NameProof.pairUp tr bc) kl).mpr ⟨rfl,rfl⟩
    exact yl.symm ▸ ls
  intro ys
  obtain ⟨b,bq,c,cq,bc⟩ := proj.pos.1.2.1 _ ys
  obtain ⟨p,pb⟩ := (proj.onto b).mp bq
  obtain ⟨q,qc⟩ := (proj.onto c).mp cq
  obtain ⟨bh,ch,l⟩ := NameProof.pairDown tr (z := y) bc
  obtain ⟨ph,_⟩ := NameProof.graphDown tr (x := ⟨f,inc.incl f fn⟩) pb
  obtain ⟨qh,_⟩ := NameProof.graphDown tr (x := ⟨f,inc.incl f fn⟩) qc
  exact ⟨⟨b,bh⟩,⟨c,ch⟩,⟨p,ph⟩,⟨q,qh⟩,l,pb,qc,(proj.order pb qc).mpr ⟨y.val,ys,bc⟩⟩

omit proj in
theorem preimageMem (fn : E f N) {D B : A} (dn : E D N) (bh : E B H)
    (eq : elts E B = back E f (elts E D)) : E B N := by
  apply definedSet z tr inc (bex (some (0 : Fin 2)) (Core.eval (s₂ 1) v1 v0))
    ![⟨D,dn⟩,⟨f,fn⟩] bh
  intro y
  let _ := interpret (rel E H)
  let _ : Nonempty (Part E H) := ⟨y⟩
  simp only [Core.truth,Core.bex,existClause,Formula.realize_inf,realEval,memReal,
    graphAbs tr,Option.elim]
  refine Iff.trans ?_ (Set.ext_iff.mp eq y.val).symm
  constructor
  · rintro ⟨a,ad,ya⟩
    exact ⟨a.val,ad,ya⟩
  rintro ⟨a,ad,ya⟩
  exact ⟨⟨a,tr D (inc.incl D dn) a ad⟩,ad,ya⟩

theorem imageMaster (sub : ∀ x y, E x H → setIncl E y x → E y H)
    (pn : E P N) (fn : E f N) (cor : correspondence E P R Q S f)
    (mr : master E P R N r) (rq : graphValue E f r q) : master E Q S N q := by
  have qq := (proj.onto q).mpr ⟨r,rq⟩
  refine ⟨qq,?_⟩
  intro D dn den op
  obtain ⟨B,eq⟩ := (cor.1 D).2
  obtain ⟨im,bop⟩ := cor.2.2.1 D B den.1 eq
  have bp : setIncl E B P := by
    intro b hb
    obtain ⟨a,_,ba⟩ := (Set.ext_iff.mp eq b).mp hb
    exact (proj.fn.1.1 b).mpr ⟨a,ba⟩
  have bn := preimageMem z tr inc fn dn (sub P B (inc.incl P pn) bp) eq
  have db := (cor.2.1 B D bp im.symm).1.mpr den
  obtain ⟨I,hi,pd⟩ := mr.2 B bn db (bop op)
  obtain ⟨J,hj⟩ := cut z D (fun x => E x N) (Core.mem none (some (0 : Fin 1))) ![N]
    (fun _ => Iff.rfl)
  refine ⟨J,hj,fun x xj => den.1 _ ((hj x).mp xj).1,qq,?_⟩
  intro x xq le
  obtain ⟨b,bx⟩ := (proj.onto x).mp xq
  have hb := (proj.fn.1.1 b).mpr ⟨x,bx⟩
  obtain ⟨c,ci,l,hl,lb,lc⟩ := pd.2.2 b hb ((proj.order bx rq).mpr le)
  obtain ⟨cb,cn⟩ := (hi c).mp ci
  obtain ⟨y,yd,cy⟩ := (Set.ext_iff.mp eq c).mp cb
  have yn := valueMem inc tr fn cn cy
    (fun _ e => (proj.fn.1.2 c (bp c cb)).unique cy e)
  obtain ⟨w,lw⟩ := (proj.fn.1.1 l).mp hl
  exact ⟨y,(hj y).mpr ⟨yd,yn⟩,w,(proj.onto w).mpr ⟨l,lw⟩,
    (proj.order lw bx).mp lb,(proj.order lw cy).mp lc⟩

omit tr inc in
theorem quotientLevel (ac : Core.satisfies E choiceAx default)
    (reg : Core.satisfies E (regularUncountable 0) ![χ]) (ph : InH E χ P) :
    InH E χ Q ∧ InH E χ S ∧ InH E χ f := by
  obtain ⟨o,data⟩ := dataOfReg z ac reg
  obtain ⟨M,hl⟩ := HProof.level data
  have real (x : A) : InH E χ x ↔ E x M :=
    (HProof.realH data ![x,χ] 0 1 rfl).trans (hl x).symm
  have tm := HProof.tr data hl
  have pm := (real P).mp ph
  have sm := HProof.sm data hl pm
  have qm : E Q M := by
    apply HProof.close data hl (HProof.rangeSmall data proj.fn sm proj.onto)
    intro b bq
    obtain ⟨p,pb⟩ := (proj.onto b).mp bq
    exact (real b).mp (smallSubset z ac reg ph fun y yb => ((proj.classes _ _ pb y).mp yb).1)
  have pair {x y a : A} (hx : E x M) (hy : E y M) (hp : kuratowski E x y a) : E a M := by
    obtain ⟨l,h1,m,h2,h3⟩ := hp
    exact HProof.pairIn data hl (HProof.pairIn data hl hx hx h1)
      (HProof.pairIn data hl hx hy h2) h3
  refine ⟨(real Q).mpr qm,(real S).mpr ?_,(real f).mpr ?_⟩
  · have sq := HProof.sm data hl qm
    obtain ⟨W,prod,sw⟩ := productSmall data sq sq
    apply HProof.close data hl (HProof.sub data (fun a ha => (prod a).mpr
      (proj.pos.1.2.1 a ha)) sw)
    intro a ha
    obtain ⟨x,hx,y,hy,k⟩ := proj.pos.1.2.1 a ha
    exact pair (tm _ qm x hx) (tm _ qm y hy) k
  apply HProof.close data hl (HProof.graphSmall data proj.fn sm)
  intro a ha
  obtain ⟨x,hx,y,k⟩ := proj.fn.2 a ha
  exact pair (tm _ pm x hx) (tm _ qm y ((proj.onto y).mpr ⟨x,a,ha,k⟩)) k

end Quotient

open Specs.JointFoundations.FND02.LiftMaster
open Specs.JointFoundations.FND02.SmallNames

/-- Apply the poset version of the lift to the actual quotient, leaving
the iteration itself on its original preorder. -/
theorem quotientSetup (z : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (h : Setup E C L K a Q S T F χ θ N) (inn : E i N)
    (st : stage E F i P R B) (pre : isPreorder E P R) (top : greatest E P R o)
    (mr : master E P R N r) :
    ∃ X Y f t b, Core.Reduction.Projection E P R X Y f ∧
      graphValue E f o t ∧ graphValue E f r b ∧ E f N ∧ InH E χ f ∧
      setup E K X Y t χ θ N b := by
  obtain ⟨modP,_,ph,_⟩ := stageModel z ac h inn st
  obtain ⟨X,Y,f,pr,one,cor⟩ := Reduction.quotientOrder E z P R o pre top
  obtain ⟨t,ot⟩ := (pr.fn.1.1 o).mp top.1
  obtain ⟨b,rb⟩ := (pr.fn.1.1 r).mp mr.1
  obtain ⟨xh,_,fh⟩ := Quotient.quotientLevel z pr ac h.reg ph
  obtain ⟨H,tr,inc,sub⟩ := modelInclusion z ac h.high modP
  obtain ⟨w,data⟩ := dataOfReg z ac h.high
  obtain ⟨M,hl⟩ := HProof.level data
  obtain ⟨H',g,j,lev,ng,hj,el⟩ := modP.2.2.2
  have e : H' = M := (HProof.levelReal data hl ![θ,H'] 0 1 rfl).mp lev
  subst H'
  have inc' := Elementary.inclusionOfCodes (K := K) z ng hj el
  have tr' := HProof.tr data hl
  have real (x : A) : InH E θ x ↔ E x M :=
    (HProof.realH data ![x,θ] 0 1 rfl).trans (hl x).symm
  have pn := modP.1
  have rn := modP.2.1
  obtain ⟨xm,ym,fm⟩ := Quotient.quotientLevel z pr ac h.high ((real P).mpr (inc'.incl P pn))
  have fn := Quotient.quotientMapMem z tr' inc' pr pn rn ((real f).mp fm)
  have xn := Quotient.carrierMem z tr' inc' pr fn ((real X).mp xm)
  have yn := Quotient.orderMem z tr' inc' pr fn rn ((real Y).mp ym)
  have mb := Quotient.imageMaster z tr inc pr sub pn fn cor mr rb
  exact ⟨X,Y,f,t,b,pr,ot,rb,fn,fh,one t ot,h.reg,xh,h.high,h.level,
    ⟨xn,yn,modP.2.2⟩,h.params.1,mb⟩

namespace Translate
open Core.Reduction Elementary HProof
open private closureIff from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TransitiveClosure
open private two from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private Reduction.childName from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingConventions
open private NameProof.pairUp NameProof.pairReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
variable {x y f H M : A} {c : ClassRec.Rel 1}

omit [Nonempty A] in
theorem subwf (wf : WellFounded E) : WellFounded (subname E) := by
  apply Subrelation.wf _ wf.transGen
  rintro s t ⟨p,z,hz,l,hl,_,_,k⟩
  exact .tail (.tail (.single ((hl s).mpr (.inl rfl))) ((k l).mpr (.inl rfl))) hz

omit [Nonempty A] in
theorem child (nx : isName E P x) (p : A) (h : E p x) :
    ∃ s b, graphValue E x s b ∧ kuratowski E s b p := by
  obtain ⟨u,hu,g⟩ := nx
  obtain ⟨s,_,b,_,k⟩ := g x hu p h
  exact ⟨s,b,⟨p,h,k⟩,k⟩

theorem nameLevel (data : Data E k o) (hl : ∀ x, E x M ↔ HProof.good E k x)
    (wf : WellFounded E) (qh : E Q M)
    (push : translates E P Q (graphValue E f) (trName E c f)) (x : A) :
    ∀ y, E x M → isName E P x → trName E c f x y → E y M := by
  have tr := HProof.tr data hl
  induction x using (subwf wf).induction with
  | h x ih =>
    intro y xm nx xy
    obtain ⟨ny,law⟩ := push.2 x y nx xy
    obtain ⟨U,cl,su⟩ := (hl x).mp xm
    obtain ⟨⟨tu,xu⟩,_⟩ := (closureIff _ _).mp cl
    obtain ⟨g,⟨fn,gv⟩,_⟩ := exactGraph E data.z c (fun _ => f) U (fun a _ => push.1 a)
    obtain ⟨W,hw,_⟩ := existsRange E data.z g
    obtain ⟨Z,hz,sz⟩ := productSmall data (rangeSmall data fn su hw) (sm data hl qh)
    have elem (l) (ly : E l y) : ∃ t a, E t W ∧ E t M ∧ E a Q ∧ kuratowski E t a l := by
      obtain ⟨t,a,ta,k⟩ := child ny l ly
      obtain ⟨s,p,sp,st,_⟩ := (law t a).mp ta
      obtain ⟨_,ap⟩ := Reduction.childName data.z ny ta
      obtain ⟨sh,_⟩ := NameProof.graphDown tr (x := ⟨x,xm⟩) sp
      have tm := ih s ⟨p,sp⟩ t sh (Reduction.childName data.z nx sp).1 st
      obtain ⟨b,bx,bs⟩ := sp
      obtain ⟨us,_⟩ := NameProof.pairDown tu (z := ⟨b,xu b bx⟩) bs
      exact ⟨t,a,(hw t).mpr ⟨s,(gv s t).mpr ⟨us,st⟩⟩,tm,ap,k⟩
    refine close data hl (sub data (b := Z) ?_ sz) ?_
    · intro l ly
      obtain ⟨t,a,tw,_,aq,k⟩ := elem l ly
      exact (hz l).mpr ⟨t,tw,a,aq,k⟩
    intro l ly
    obtain ⟨t,a,_,tm,aq,i',i1,j',j1,k⟩ := elem l ly
    exact pairIn data hl (pairIn data hl tm tm i1)
      (pairIn data hl tm (tr _ qh _ aq) j1) k

def coherent (E : A → A → Prop) (f g : A) :=
  ∀ x y, graphValue E g x y →
    (∀ s p, graphValue E x s p → ∃ t, graphValue E g s t) ∧
    ∀ l, E l y ↔ ∃ s p t a, graphValue E x s p ∧ graphValue E g s t ∧
      graphValue E f p a ∧ kuratowski E t a l

theorem correct (z : modelsZF E) (wf : WellFounded E)
    (push : translates E P Q (graphValue E f) (trName E c f)) {g : A}
    (coh : coherent E f g) (x : A) :
    ∀ y, isName E P x → graphValue E g x y → trName E c f x y := by
  induction x using (subwf wf).induction with
  | h x ih =>
    intro y nx gy
    obtain ⟨b,xb,_⟩ := push.1 x
    obtain ⟨nb,law⟩ := push.2 x b nx xb
    obtain ⟨tot,cl⟩ := coh x y gy
    suffices y = b from this.symm ▸ xb
    apply extSet z
    intro l
    rw [cl]
    constructor
    · rintro ⟨s,p,t,a,sp,st,pa,k⟩
      obtain ⟨u,ub,ku⟩ := (law t a).mpr ⟨s,p,sp,
        ih s ⟨p,sp⟩ t (Reduction.childName z nx sp).1 st,pa⟩
      exact (pairEquality E z _ _ _ _ _ _ ku k).mpr ⟨rfl,rfl⟩ ▸ ub
    intro lb
    obtain ⟨t,a,ta,k⟩ := child nb l lb
    obtain ⟨s,p,sp,st,pa⟩ := (law t a).mp ta
    obtain ⟨u,su⟩ := tot s p sp
    have e := (push.1 s).unique (ih s ⟨p,sp⟩ u (Reduction.childName z nx sp).1 su) st
    subst u
    exact ⟨s,p,t,a,sp,su,pa,k⟩

theorem coherentAbs (data : Data E k o) (hl : ∀ x, E x M ↔ HProof.good E k x)
    (f g : Elementary.Part E M) :
    coherent (rel E M) f g ↔ coherent E f.val g.val := by
  have tr := HProof.tr data hl
  constructor
  · intro co x y xy
    obtain ⟨xm,ym,e⟩ := NameProof.graphDown tr (x := g) xy
    obtain ⟨tot,law⟩ := co _ _ e
    constructor
    · intro s p sp
      obtain ⟨_,_,m⟩ := NameProof.graphDown tr (x := ⟨x,xm⟩) sp
      obtain ⟨t,st⟩ := tot _ _ m
      exact ⟨t.val,NameProof.graphUp tr st⟩
    intro l
    constructor
    · intro ly
      obtain ⟨s,p,t,a,sp,st,pa,k⟩ := (law ⟨l,tr _ ym _ ly⟩).mp ly
      exact ⟨s.val,p.val,t.val,a.val,NameProof.graphUp tr sp,NameProof.graphUp tr st,
        NameProof.graphUp tr pa,NameProof.pairUp tr k⟩
    rintro ⟨s,p,t,a,sp,st,pa,k⟩
    obtain ⟨sm,pm,m⟩ := NameProof.graphDown tr (x := ⟨x,xm⟩) sp
    obtain ⟨_,tm,n⟩ := NameProof.graphDown tr (x := g) st
    obtain ⟨_,am,u⟩ := NameProof.graphDown tr (x := f) pa
    have lm : E l M := by
      obtain ⟨b,hb,c,hc,bc⟩ := k
      exact pairIn data hl (pairIn data hl tm tm hb) (pairIn data hl tm am hc) bc
    obtain ⟨_,_,o⟩ := NameProof.pairDown tr (z := ⟨l,lm⟩) k
    exact (law ⟨l,lm⟩).mpr ⟨⟨s,sm⟩,⟨p,pm⟩,⟨t,tm⟩,⟨a,am⟩,m,n,u,o⟩
  intro co x y xy
  obtain ⟨tot,law⟩ := co _ _ (NameProof.graphUp tr xy)
  constructor
  · intro s p sp
    obtain ⟨t,st⟩ := tot _ _ (NameProof.graphUp tr sp)
    obtain ⟨_,tm,h⟩ := NameProof.graphDown tr (x := g) st
    exact ⟨⟨t,tm⟩,h⟩
  intro l
  constructor
  · intro ly
    obtain ⟨s,p,t,a,sp,st,pa,k⟩ := (law l.val).mp ly
    obtain ⟨sm,pm,m⟩ := NameProof.graphDown tr (x := x) sp
    obtain ⟨_,tm,n⟩ := NameProof.graphDown tr (x := g) st
    obtain ⟨_,am,u⟩ := NameProof.graphDown tr (x := f) pa
    obtain ⟨_,_,o⟩ := NameProof.pairDown tr (z := l) k
    exact ⟨⟨s,sm⟩,⟨p,pm⟩,⟨t,tm⟩,⟨a,am⟩,m,n,u,o⟩
  rintro ⟨s,p,t,a,sp,st,pa,k⟩
  exact (law l.val).mpr ⟨s.val,p.val,t.val,a.val,NameProof.graphUp tr sp,NameProof.graphUp tr st,
    NameProof.graphUp tr pa,NameProof.pairUp tr k⟩

/-- A small graph containing the recursion on every subname of x. -/
theorem certificate (data : Data E k o) (hl : ∀ x, E x M ↔ HProof.good E k x)
    (wf : WellFounded E) (qh : E Q M)
    (push : translates E P Q (graphValue E f) (trName E c f))
    (xm : E x M) (nx : isName E P x) (xy : trName E c f x y) :
    ∃ g, E g M ∧ coherent E f g ∧ graphValue E g x y := by
  obtain ⟨D,xd,closed⟩ := nx
  obtain ⟨W,cl,sw⟩ := (hl x).mp xm
  obtain ⟨⟨tw,xw⟩,_⟩ := (closureIff _ _).mp cl
  obtain ⟨B,hb⟩ := cut data.z D (fun a => E a W ∨ a = x)
    (mem none (some (0 : Fin 2)) ⊔ Core.eq none (some 1)) ![W,x] (by
      intro a
      let _ := interpret E
      exact Formula.realize_sup)
  have nb (a) (ha : E a B) : isName E P a := ⟨D,((hb a).mp ha).1,closed⟩
  have bm (a) (ha : E a B) : E a M := by
    rcases ((hb a).mp ha).2 with aw|rfl
    · exact (hl a).mpr (covered data tw (tw _ aw) sw)
    exact xm
  have childB {a s p} (ha : E a B) (sp : graphValue E a s p) : E s B := by
    obtain ⟨ad,h⟩ := (hb a).mp ha
    obtain ⟨l,la,k⟩ := sp
    obtain ⟨t,td,b,_,m⟩ := closed a ad l la
    obtain ⟨rfl,_⟩ := (pairEquality E data.z _ _ _ _ _ _ k m).mp rfl
    have lw : E l W := h.elim (fun aw => tw _ aw _ la) (fun e => xw _ (e ▸ la))
    obtain ⟨hs,_⟩ := NameProof.pairDown tw (z := ⟨l,lw⟩) k
    exact (hb s).mpr ⟨td,.inl hs⟩
  obtain ⟨g,⟨fn,hg⟩,_⟩ := exactGraph E data.z c (fun _ => f) B (fun a _ => push.1 a)
  refine ⟨g,?_,?_,(hg x y).mpr ⟨(hb x).mpr ⟨xd,.inr rfl⟩,xy⟩⟩
  · obtain ⟨b,p⟩ := two data.z x x
    obtain ⟨u,hu,su⟩ := joinSmall data sw (pairSmall data p)
    have sb := sub data (a := B) (b := u) (fun t ht => (hu t).mpr
      (((hb t).mp ht).2.imp_right fun e => (p t).mpr (.inl e))) su
    apply close data hl (graphSmall data fn sb)
    intro l lg
    obtain ⟨s,bs,t,k⟩ := fn.2 l lg
    have st := ((hg s t).mp ⟨l,lg,k⟩).2
    have sm := bm s bs
    have tm := nameLevel data hl wf qh push s t sm (nb s bs) st
    obtain ⟨a,ha,b',hb',p⟩ := k
    exact pairIn data hl (pairIn data hl sm sm ha) (pairIn data hl sm tm hb') p
  intro a b ab
  obtain ⟨ba,h⟩ := (hg a b).mp ab
  obtain ⟨n,law⟩ := push.2 a b (nb a ba) h
  constructor
  · intro s p sp
    obtain ⟨t,st,_⟩ := push.1 s
    exact ⟨t,(hg s t).mpr ⟨childB ba sp,st⟩⟩
  intro l
  constructor
  · intro lb
    obtain ⟨t,u,tu,k⟩ := child n l lb
    obtain ⟨s,p,sp,st,pu⟩ := (law t u).mp tu
    exact ⟨s,p,t,u,sp,(hg s t).mpr ⟨childB ba sp,st⟩,pu,k⟩
  rintro ⟨s,p,t,u,sp,st,pu,k⟩
  obtain ⟨v,vb,j⟩ := (law t u).mpr ⟨s,p,sp,((hg s t).mp st).2,pu⟩
  exact (pairEquality E data.z _ _ _ _ _ _ j k).mpr ⟨rfl,rfl⟩ ▸ vb

open private Reduction.entryF Reduction.entryReal Reduction.item Reduction.label
  from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingConventions
local notation "v0" => none
local notation "v1" => (some none)
local notation "v2" => (some (some none))
local notation "v3" => (some (some (some none)))
local notation "s₂" x:max => some (some x)
local notation "s₃" x:max => some (some (some x))
local notation "s₅" x:max => some (some (some (some (some x))))

def coherentF {α : Type} (f g : α) : Form α :=
  univ (univ ((Core.eval (s₂ g) v1 v0).imp
    (univ (univ ((Core.eval v3 v1 v0).imp (exist (Core.eval (s₅ g) v2 v0)))) ⊓
      exactSet (Reduction.entryF false (s₃ f) v2 (s₃ g) v0) v0)))

private theorem coherentReal {α : Type} (f g : α) (v : α → A) :
    @Formula.Realize JointFoundations.FND02.L _ (interpret E) α (coherentF f g) v ↔
      coherent E (v f) (v g) := by
  let _ := interpret E
  simp only [coherentF,univClause,existClause,Formula.realize_imp,Formula.realize_inf,
    Formula.realize_iff,realEval,memReal,exactSet,Reduction.entryReal,Option.elim,
    coherent,Reduction.item,Reduction.label,Bool.false_eq_true,ite_false]

theorem nameMem (data : Data E k o) (hl : ∀ x, E x M ↔ HProof.good E k x)
    (inc : Inclusion E N M) (wf : WellFounded E) (qh : E Q M) (fn : E f N)
    (push : translates E P Q (graphValue E f) (trName E c f))
    (xn : E x N) (nx : isName E P x) (xy : trName E c f x y) : E y N := by
  have xm := inc.incl _ xn
  have tr := HProof.tr data hl
  obtain ⟨g,gm,co,gxy⟩ := certificate data hl wf qh push xm nx xy
  have ym := nameLevel data hl wf qh push x y xm nx xy
  let env : Fin 2 → Elementary.Part E N := ![⟨f,fn⟩,⟨x,xn⟩]
  let x' : Elementary.Part E M := ⟨x,xm⟩
  let ψ : Form (Option (Option (Fin 2))) :=
    coherentF (s₂ 0) v0 ⊓ Core.eval v0 (s₂ 1) v1
  let _ := interpret (rel E M)
  let _ : Nonempty (Elementary.Part E M) := ⟨x'⟩
  have test (b : Elementary.Part E M) :
      Core.truth (rel E M) (exist ψ) (fun j => j.elim b fun i => ⟨(env i).val,inc.incl _ (env i).property⟩) ↔
        ∃ a : Elementary.Part E M, coherent E f a.val ∧ graphValue E a.val x b.val := by
    simp only [Core.truth,existClause,ψ,Formula.realize_inf,realEval,coherentReal,
      coherentAbs data hl,Quotient.graphAbs tr,Option.elim]
    rfl
  obtain ⟨b,bn,e⟩ := witness inc (exist ψ) env ⟨y,ym⟩
    ((test ⟨y,ym⟩).mpr ⟨⟨g,gm⟩,co,gxy⟩)
  obtain ⟨a,ca,h⟩ := (test b).mp e
  exact (push.1 x).unique (correct data.z wf push ca x b.val nx h) xy ▸ bn

theorem smallTranslation (z : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (wf : WellFounded E) (reg : Core.satisfies E (regularUncountable 0) ![χ])
    (high : Core.satisfies E (regularUncountable 0) ![θ])
    (modQ : properModel E K Q S θ N) (qh : InH E χ Q) (fn : E f N)
    (push : translates E P Q (graphValue E f) (trName E c f))
    (xn : E x N) (nx : smallName E P χ x) (xy : trName E c f x y) :
    E y N ∧ smallName E Q χ y := by
  obtain ⟨H,G,J,lev,ng,hj,el⟩ := modQ.2.2.2
  obtain ⟨w,data⟩ := dataOfReg z ac high
  obtain ⟨M,hl⟩ := HProof.level data
  have e : H = M := (HProof.levelReal data hl ![θ,H] 0 1 rfl).mp lev
  subst H
  have inc := Elementary.inclusionOfCodes (K := K) z ng hj el
  refine ⟨nameMem data hl inc wf (inc.incl _ modQ.1) fn push xn nx.1 xy,
    (push.2 _ _ nx.1 xy).1,?_⟩
  obtain ⟨v,d⟩ := dataOfReg z ac reg
  obtain ⟨U,lu⟩ := HProof.level d
  have real (x : A) : InH E χ x ↔ E x U :=
    (HProof.realH d ![x,χ] 0 1 rfl).trans (lu x).symm
  exact (real y).mpr (nameLevel d lu wf ((real Q).mp qh) push x y ((real x).mp nx.2) nx.1 xy)

end Translate

namespace Translate
open Core.Reduction Core.ForcingSyntax
variable {f : A} {c : ClassRec.Rel 1}

/-- Translating a canonical name just replaces its top label. -/
theorem checkMap (z : modelsZF E) (wf : WellFounded E) (law : laws E L)
    (pr : Projection E P R X Y f) (ot : graphValue E f o t)
    (push : translates E P X (graphValue E f) (trName E c f)) (x : A) :
    ∀ a b, check E L o x a → check E L t x b → isName E P a ∧ trName E c f a b := by
  have op := (pr.fn.1.1 o).mpr ⟨t,ot⟩
  induction x using wf.induction with
  | h x ih =>
    intro a b ca cb
    have na := (law.1 P a).mp (NameProof.checkFacts z law P o P op op x a ca).1
    obtain ⟨u,au,_⟩ := push.1 a
    obtain ⟨nu,eq⟩ := push.2 a u na au
    refine ⟨na,?_⟩
    suffices u = b from this ▸ au
    apply extSet z
    intro p
    rw [(law.2.2.1 t).2 x b cb p]
    constructor
    · intro hp
      obtain ⟨v,l,g,k⟩ := child nu p hp
      obtain ⟨w,r,⟨d,da,kd⟩,wv,rl⟩ := (eq v l).mp g
      obtain ⟨y,yx,w',cw,kw⟩ := ((law.2.2.1 o).2 x a ca d).mp da
      obtain ⟨rfl,rfl⟩ := (pairEquality E z _ _ _ _ _ _ kd kw).mp rfl
      have el := (pr.fn.1.2 _ op).unique rl ot
      obtain ⟨s,cs,_⟩ := (law.2.2.1 t).1 y
      have ev := (push.1 _).unique wv (ih y yx _ _ cw cs).2
      exact ⟨y,yx,s,cs,ev ▸ el ▸ k⟩
    rintro ⟨y,yx,v,cv,k⟩
    obtain ⟨w,cw,_⟩ := (law.2.2.1 o).1 y
    obtain ⟨d,kd,_⟩ := pairExists E z w o
    have aw : graphValue E a w o :=
      ⟨d,((law.2.2.1 o).2 x a ca d).mpr ⟨y,yx,w,cw,kd⟩,kd⟩
    obtain ⟨l,lu,kl⟩ := (eq v t).mpr ⟨w,o,aw,(ih y yx w v cw cv).2,ot⟩
    exact (pairEquality E z _ _ _ _ _ _ kl k).mpr ⟨rfl,rfl⟩ ▸ lu

/-- The part of the lift needed for a preorder. The lifted model is a name
over the original stage. Its elements include the values of all small names
in N, even though the lift theorem is applied to the quotient. -/
structure Lift (E : A → A → Prop) (C : Atomic.Codes) (L : Names.Codes)
    (K : SyntaxPrograms.{w}) (P R o χ N r d : A) : Prop where
  named : isName E P d
  elem : ∀ k, check E L o χ k →
    forces E C P R Set.univ ![d,k] (parse (Specs.JointFoundations.FND02.LiftMaster.assertion K.val)) Fin.elim0 r
  contains : ∀ x, E x N → smallName E P χ x →
    ∀ p, E p P → Atomic.test E C.member P R x d p
  inter : ∀ S, E S N → InH E χ S →
    ∃ I s i, (∀ x, E x I ↔ E x N ∧ E x S) ∧ check E L o S s ∧ check E L o I i ∧
      forces E C P R Set.univ ![d,s,i] (parse intersection) Fin.elim0 r

open private Reduction.treeTransfer from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingConventions

theorem pullLift (z : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (wf : WellFounded E) (res : result E C L) (gl : groundLift E C L)
    (h : Setup E C L K a Q S T F χ θ N) (inn : E i N)
    (st : stage E F i P R B) (pre : isPreorder E P R) (top : greatest E P R o)
    (mr : master E P R N r) : ∃ d, Lift E C L K P R o χ N r d := by
  obtain ⟨X,Y,f,t,b,pr,ot,rb,fn,_,su⟩ := quotientSetup z ac h inn st pre top mr
  obtain ⟨_,D,k,ld,nd,ck,el,inter⟩ := gl K X Y t χ θ N b su
  obtain ⟨c,e,trans⟩ := Reduction.transport.{w}
  obtain ⟨maps',inv⟩ := trans E z P R X Y f pre pr
  obtain ⟨d,dd,_⟩ := maps'.2.1.1 D
  have dn := (maps'.2.1.2 D d nd dd).1
  have dt := maps'.2.2 D d nd dd
  have ckmap := checkMap z wf res.1 pr ot maps'.1
  refine ⟨d,dn,?_,?_,?_⟩
  · intro l cl
    apply (inv C (res.2.1 P R) (res.2.1 X Y) (Specs.JointFoundations.FND02.LiftMaster.assertion K.val) ![d,l] ![D,k] ?_ r b rb).mpr el
    intro j
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun i => Fin.elim0 i) j) j
    · exact ⟨dn,dt⟩
    · exact ckmap χ l k cl ck
  · intro x xn nx p hp
    obtain ⟨y,xy,_⟩ := maps'.1.1 x
    obtain ⟨yn,ny⟩ := smallTranslation z ac wf h.reg h.high su.2.2.2.2.2.1
      su.2.2.1 fn maps'.1 xn nx xy
    obtain ⟨v,pv⟩ := (pr.fn.1.1 p).mp hp
    have hv := (pr.onto v).mpr ⟨p,pv⟩
    have mem : Atomic.test E C.member X Y y D v := by
      obtain ⟨l,kl,_⟩ := pairExists E z y t
      have g : graphValue E D y t := ⟨l,(ld l).mpr ⟨y,yn,ny,kl⟩,kl⟩
      obtain ⟨m,_,eq⟩ := AtomicProof.regularity z pr.pos.1 C (res.2.1 X Y)
      have data : TwoStep.Data E C X Y := ⟨z,ac,pr.pos.1,res.2.1 X Y,m,eq⟩
      apply ((res.2.1 X Y).1 y D v).mpr
      intro q hq _
      exact ⟨q,hq,data.refl hq,y,t,g,su.1.2.2 q hq,data.selfEq hq y⟩
    have tr := Reduction.treeTransfer z pr maps' (res.2.1 P R) (res.2.1 X Y)
      (Tree.member (.inl (0 : Fin 2)) (.inl 1)) ![x,d] ![y,D]
      (fun j => Fin.cases (And.intro nx.1 xy)
        (fun j => Fin.cases (And.intro dn dt) (fun i => Fin.elim0 i) j) j)
      Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i) p v pv
    exact tr.mpr mem
  · intro W wn wh
    obtain ⟨I,s',i',hi,cs,ci,fr⟩ := inter W wn wh
    obtain ⟨s,ws,_⟩ := (res.1.2.2.1 o).1 W
    obtain ⟨l,il,_⟩ := (res.1.2.2.1 o).1 I
    refine ⟨I,s,l,hi,ws,il,(inv C (res.2.1 P R) (res.2.1 X Y) intersection ![d,s,l] ![D,s',i'] ?_ r b rb).mpr fr⟩
    intro j
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => Fin.cases ?_ (fun i => Fin.elim0 i) j) j) j
    · exact ⟨dn,dt⟩
    · exact ckmap W s s' ws cs
    · exact ckmap I l i' il ci

end Translate

namespace Slice

/-- Density of D/G expressed directly on representatives. The prefix
of the chosen member of D already forces the coordinate comparison. -/
def denseSlice (E : A → A → Prop) (C : Atomic.Codes) (i P R u s W : A) :=
  ∀ p y, E p P → isName E P y → Atomic.test E C.member P R y u p →
    ∃ x w z, E x W ∧ isRestriction E x i w ∧ graphValue E x i z ∧ E w P ∧
      stronger E R w p ∧ isName E P z ∧ Atomic.test E C.member P R z u w ∧
      below E C P R u s z y w

include d in
theorem denseSliceOfDense (st : stage E F i P R B) (sj : stage E F j U V D)
    (n : Omega.nextSet E i j) {u s W : A} (hu : graphValue E Q i u)
    (hs : graphValue E S i s) (den : dense E U V W) :
    denseSlice E C i P R u s W := by
  intro p y hp ny my
  have ij := (n i).mpr (.inr rfl)
  obtain ⟨_,_,_,u',s',top,st',hu',hs',ht,data,fac,_,names⟩ := d.get sj (d.earlier sj) ij
  obtain ⟨rfl,rfl,rfl⟩ := stageUnique d.H d.sys st st'
  have eu := (d.data.1.1.2 i (d.incl sj i ij)).unique hu hu'
  have es := (d.data.2.1.1.2 i (d.incl sj i ij)).unique hs hs'
  subst u' s'
  obtain ⟨l,hl,e⟩ := (d.sys.reps i P R B u s top st hu hs ht data.ord fac).2.2 p y hp ny my
  obtain ⟨b,⟨hb,ap⟩,_⟩ := d.append st sj n hu hp hl (data.substMem hp e my)
  obtain ⟨bp,bl⟩ := splitAppend d.H (d.fn st hp) ap
  obtain ⟨x,xw,xb⟩ := den.2 b hb
  have hx := den.1 x xw
  obtain ⟨z,w,xz,hz,rest,hw,mz⟩ := d.atCoordinate st sj ij hu hx
  have wp := d.restrictLE st sj (.inl ij) hx hb rest bp xb
  have zl := d.compareAt st sj ij hu hs hx hb xb xz bl rest
  exact ⟨x,w,z,xw,rest,xz,hw,wp,names z hz,mz,
    data.substLE hw (data.selfEq hw z) (data.symEq hw ((data.V.2.2 y l).2.1 p w hp hw wp e)) zl⟩

end Slice

/-- The second forcing and lifted model, common to all ground decisions.
The dense slices are indexed by actual successor conditions in W. -/
structure LiftedStage (E : A → A → Prop) (C : Atomic.Codes) (L : Names.Codes)
    (K : SyntaxPrograms.{w}) (χ θ N i P R o U V u s r l : A) : Prop where
  data : TwoStep.Data E C P R
  top : greatest E P R o
  proper : ∀ k, check E L o χ k →
    forces E C P R Set.univ ![u,s,k] (parse (localProper K.val)) Fin.elim0 o
  model : properModel E K P R θ N
  reg : Core.satisfies E (regularUncountable 0) ![χ]
  high : Core.satisfies E (regularUncountable 0) ![θ]
  level : ∃ H, Core.satisfies E (hLevel 0 1) ![χ,H] ∧ InH E θ H
  index : E i N
  small : InH E χ P
  lift : Translate.Lift E C L K P R o χ N r l
  carrier : E u N ∧ smallName E P χ u
  order : E s N ∧ smallName E P χ s
  factor : ∃ t, Factor E C P R u s t
  master : Core.Forcing.master E P R N r
  slices : ∀ W, E W N → openTest E U V W → InH E χ W ∧
    Slice.denseSlice E C i P R u s W ∧ ∀ x, E x W →
      ∃ w y, isRestriction E x i w ∧ E w P ∧ graphValue E x i y ∧
        (∀ y', graphValue E x i y' → y' = y) ∧ smallName E P χ y ∧
        Atomic.test E C.member P R y u w

def liftedChoice (E : A → A → Prop) (C : Atomic.Codes) (L : Names.Codes) :=
  ∀ K χ θ N i P R o U V u s r l,
    LiftedStage E C L K χ θ N i P R o U V u s r l →
    Slice.masterHits E C N i P R U V u s r l ∧
    ∀ b z, E b P → stronger E R b r → E z N → smallName E P χ z →
      Atomic.test E C.member P R z u b →
      ∃ v m, E v P ∧ stronger E R v b ∧ isName E P m ∧ Atomic.test E C.member P R m u v ∧
        Slice.forcedMaster E C P R u s l m v ∧ below E C P R u s m z v

theorem singleOfLifted (H : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (wf : WellFounded E) (res : result E C L) (gl : groundLift E C L)
    (choice : liftedChoice E C L) : singleStage E C L := by
  intro K a Q S T F χ θ N i j h inn jn n P R B U V D u s r st sj hu hs mr
  have valid : ∀ P R, isPreorder E P R → Core.Mixing.valid E C P R := by
    intro P R pre
    obtain ⟨m,_,e⟩ := AtomicProof.regularity H pre C (res.2.1 P R)
    exact ⟨res.2.1 P R,m,e⟩
  have ctx : Context E C true a Q S T F := ⟨H,ac,valid,h.ord,h.data,h.sys,h.fac⟩
  obtain ⟨pre,o,top,rest⟩ := ctx.good st
  obtain ⟨l,lift⟩ := Translate.pullLift H ac wf res gl h inn st pre top mr
  have ij := (n i).mpr (.inr rfl)
  obtain ⟨un,sn,coords⟩ := coordinateNames ctx h inn st sj ij hu hs
  obtain ⟨modP,_,ph,_,bh⟩ := stageModel H ac h inn st
  obtain ⟨_,_,uh,_⟩ := stageModel H ac h jn sj
  obtain ⟨_,_,_,u',s',t,st',hu',hs',_,data,fac,_,names⟩ := ctx.get sj (ctx.earlier sj) ij
  obtain ⟨rfl,rfl,rfl⟩ := stageUnique H h.sys st st'
  have eu := (h.data.1.1.2 i (ctx.incl sj i ij)).unique hu hu'
  have es := (h.data.2.1.1.2 i (ctx.incl sj i ij)).unique hs hs'
  subst u' s'
  have stageData : LiftedStage E C L K χ θ N i P R o U V u s r l := by
    refine ⟨data,top,(fun k => h.tests i P R B o u s k st top rest hu hs),modP,h.reg,h.high,
      h.level,inn,ph,lift,un,sn,⟨t,fac⟩,mr,?_⟩
    intro W _ den
    refine ⟨smallSubset H ac h.reg uh den.1.1,Slice.denseSliceOfDense ctx st sj n hu hs den.1,?_⟩
    intro y yw
    obtain ⟨v,p,yv,vb,yp,hp,mv⟩ := ctx.atCoordinate st sj ij hu (den.1.1 y yw)
    obtain ⟨o',d⟩ := dataOfReg H ac h.reg
    have uniq := (ctx.fn sj (den.1.1 y yw)).1.2 i ij
    exact ⟨p,v,yp,hp,yv,(fun _ e => uniq.unique e yv),⟨names _ vb,(HProof.realH d ![v,χ] 0 1 rfl).mpr
      (HProof.hereditary d ((HProof.realH d ![B,χ] 0 1 rfl).mp bh) vb)⟩,mv⟩
  obtain ⟨hit,choose⟩ := choice K χ θ N i P R o U V u s r l stageData
  refine ⟨l,hit,?_⟩
  intro x w z b xn xu xw xz hb br bw
  obtain ⟨z',w',xz',_,xw',hw,mz⟩ := ctx.atCoordinate st sj ij hu xu
  have ez := ((ctx.fn sj xu).1.2 i ij).unique xz xz'
  have ew := (existsRestriction E H x i).unique xw xw'
  subst z' w'
  obtain ⟨zn,nz⟩ := coords x z xu xn xz
  exact choose b z hb br zn nz (data.down hw hb bw mz)

namespace Logic
variable {α : Type} {n : ℕ} (dt : TwoStep.Data E C P R)
  {v : α → A} {b : Fin n → A} {p : A}
def imp (x y : Tree α n) : Tree α n := .neg (.conj x (.neg y))
def both (x y : Tree α n) : Tree α n := imp (imp x (imp y .bot)) .bot
local notation "Fr" => forces E C P R Set.univ v
include dt

theorem implication (x y : Tree α n) (hp : E p P) :
    Fr (imp x y) b p ↔ ∀ q, E q P → stronger E R q p → Fr x b q → Fr y b q := by
  simp only [imp,forces,negative]
  constructor
  · intro h q hq qp hx
    apply ((dt.goodF v y b).2.1 q hq).mp
    intro r hr rq
    by_contra! bad
    exact h r hr (dt.tr hr hq hp rq qp) ⟨(dt.goodF v x b).1 q r hq hr rq hx,bad⟩
  · rintro h q hq qp ⟨hx,hy⟩
    exact hy q hq (dt.refl hq) (h q hq qp hx)

theorem conjunction (x y : Tree α n) (hp : E p P) :
    Fr (both x y) b p ↔ Fr x b p ∧ Fr y b p := by
  rw [both,implication dt _ _ hp]
  constructor
  · intro h
    constructor
    · apply ((dt.goodF v x b).2.1 p hp).mp
      intro q hq qp
      by_contra! bad
      exact h q hq qp ((implication dt _ _ hq).mpr fun r hr rq hx => (bad r hr rq hx).elim)
    apply ((dt.goodF v y b).2.1 p hp).mp
    intro q hq qp
    by_contra! bad
    exact h q hq qp ((implication dt _ _ hq).mpr fun r hr rq _ =>
      (implication dt _ _ hr).mpr fun l hl lr hy => (bad l hl (dt.tr hl hr hq lr rq) hy).elim)
  rintro ⟨hx,hy⟩ q hq qp g
  have e := (implication dt _ _ hq).mp g q hq (dt.refl hq) ((dt.goodF v x b).1 p q hp hq qp hx)
  exact (implication dt _ _ hq).mp e q hq (dt.refl hq) ((dt.goodF v y b).1 p q hp hq qp hy)

theorem specialize (x : Tree α (n+1)) (hp : E p P)
    (h : Fr (.neg (.ex (.neg x))) b p) (t : A) (nt : isName E P t) :
    Fr x (Fin.snoc b t) p := by
  apply ((dt.goodF v x (Fin.snoc b t)).2.1 p hp).mp
  intro q hq qp
  by_contra! bad
  rw [forces] at h
  apply h q hq qp
  rw [forces]
  intro r hr rq
  refine ⟨r,hr,dt.refl hr,t,nt,Set.mem_univ _,?_⟩
  rw [forces]
  exact fun l hl lr => bad l hl (dt.tr hl hr hq lr rq)

theorem intersect {l s i x : A} (hp : E p P)
    (h : forces E C P R Set.univ ![l,s,i] (parse intersection) Fin.elim0 p)
    (nx : isName E P x) (xl : Atomic.test E C.member P R x l p)
    (xs : Atomic.test E C.member P R x s p) : Atomic.test E C.member P R x i p := by
  let a : Tree (Fin 3) 1 := both (.member (.inr 0) (.inl 0)) (.member (.inr 0) (.inl 1))
  let c : Tree (Fin 3) 1 := .member (.inr 0) (.inl 2)
  have hc := specialize dt (v := ![l,s,i]) (b := Fin.elim0)
    (both (imp a c) (imp c a)) hp h x nx
  have f := ((conjunction dt _ _ hp).mp hc).1
  apply (implication dt _ _ hp).mp f p hp (dt.refl hp)
  exact (conjunction dt _ _ hp).mpr ⟨xl,xs⟩

end Logic

/-- Refine a lifted witness in a checked ground set to a decision in N.
This uses only the intersection statement, so the name of the witness
itself need not belong to N. -/
theorem Translate.Lift.decideInModel {l W x p : A} (h : Translate.Lift E C L K P R o χ N r l)
    (d : TwoStep.Data E C P R) (law : laws E L) (hr : E r P) (hp : E p P)
    (pr : stronger E R p r) (wn : E W N) (wh : InH E χ W)
    (nx : isName E P x) (xl : Atomic.test E C.member P R x l p)
    {s : A} (cs : check E L o W s) (xs : Atomic.test E C.member P R x s p) :
    Atomic.denseAt E P R (fun q => ∃ y, E y N ∧ E y W ∧ decides E C L P R o x q y) p := by
  obtain ⟨I,t,i,hi,ct,ci,hf⟩ := h.inter W wn wh
  have st := ((law.2.2.1 o).1 W).unique cs ct
  subst t
  have low := (d.goodF ![l,s,i] (parse intersection) Fin.elim0).1 r p hr hp pr hf
  have xi := Logic.intersect d hp low nx xl xs
  intro q hq qp
  obtain ⟨v,hv,vq,y,b,⟨a,ai,ka⟩,_,eq⟩ := (d.V.1.1 x i p).mp xi q hq qp
  obtain ⟨w,wi,c,cw,kc⟩ := ((law.2.2.1 o).2 I i ci a).mp ai
  obtain ⟨rfl,_⟩ := (pairEquality E d.H _ _ _ _ _ _ ka kc).mp rfl
  exact ⟨v,hv,vq,w,((hi w).mp wi).1,((hi w).mp wi).2,y,cw,eq⟩

/-- A name for a ground witness in the lift suffices. On dense refinements
it labels a member of the slice above a common lower bound. -/
theorem Slice.ofLiftedWitness {l W p u s y a c h : A}
    (lift : Translate.Lift E C L K P R o χ N r l) (dt : TwoStep.Data E C P R)
    (wf : WellFounded E) (law : laws E L) (top : greatest E P R o)
    (hr : E r P) (hp : E p P) (pr : stronger E R p r)
    (wn : E W N) (wh : InH E χ W) (na : isName E P a)
    (al : Atomic.test E C.member P R a l p) (wc : check E L o W c)
    (ac : Atomic.test E C.member P R a c p)
    (nh : isName E P h) (mh : Atomic.test E C.member P R h u p)
    (hy : below E C P R u s h y p)
    (label : Atomic.denseAt E P R (fun v => ∃ x w z, decides E C L P R o a v x ∧
      isRestriction E x i w ∧ graphValue E x i z ∧ stronger E R v w ∧
      below E C P R u s h z v) p) :
    Slice.meet E C N i P R u s W p y := by
  obtain ⟨b,hb,bp,x,xn,xw,dx⟩ :=
    lift.decideInModel dt law hr hp pr wn wh na al wc ac p hp (dt.refl hp)
  obtain ⟨v,hv,vb,x',w,z,dx',xw',xz,vw,hz⟩ := label b hb bp
  have e := decidesUnique dt law top wf hv (decidesDown dt hb hv vb dx) dx'
  subst x'
  have vp := dt.tr hv hb hp vb bp
  exact ⟨x,w,z,v,h,xw,xn,xw',xz,hv,vp,vw,nh,dt.down hp hv vp mh,dt.lower hp hv vp hy,hz⟩

open Specs.JointFoundations.FND02.ForcedIterandMaster (support facts extract_type)
open Specs.JointFoundations.FND02.LiftedSliceWitness (liftedSliceWitness_type)

section
variable {G : Type (u+1)} [Nonempty G] {e : G → G → Prop}

/-- Apply mastery to each dense slice. The intersection identity supplies the
ground witness in N, and transitivity returns to the original test at p. -/
theorem hitsOfMaster (witness : liftedSliceWitness_type.{u})
    (sup : support.{u} C L) (localF : facts.{u} C L)
    (law : laws (M := ZFSet.{u}) Vmem L) (wf : WellFounded e) (res : result e C L)
    {K : SyntaxPrograms.{u+1}} {χ θ N i P R o U V u s r l : G}
    (st : LiftedStage e C L K χ θ N i P R o U V u s r l) :
    Slice.masterHits e C N i P R U V u s r l := by
  intro m nm mu fm W wn ow p y hp pr ny yu ym
  obtain ⟨wh,den,entries⟩ := st.slices W wn ow
  obtain ⟨t,ft⟩ := st.factor
  obtain ⟨k,ck,_⟩ := (res.1.2.2.1 o).1 χ
  have dt := st.data
  obtain ⟨q,a,c,h,hq,qp,na,al,wc,ac,nh,mh,hy,label⟩ :=
    witness e K P R o χ θ N i W u s t l r r m sup localF law dt.H dt.ac wf res dt.ord
      st.top st.reg st.high st.level st.model st.small st.index wn wh entries (by
        intro p' y' hp' ny' my'
        obtain ⟨x,w,z',xW,xw,xz,_,wp,_,_,zy⟩ := den p' y' hp' ny' my'
        exact ⟨x,w,z',xW,xw,xz,wp,zy⟩)
      ft st.carrier.1 st.carrier.2 st.order.1 st.order.2 st.lift.named st.master.1
      ⟨k,ck,st.lift.elem k ck⟩ st.lift.contains st.master.1 (dt.refl st.master.1)
      nm mu fm p y hp pr ny yu ym
  have qr := dt.tr hq hp st.master.1 qp pr
  obtain ⟨x,w,z',d,h',xW,xn,xw,xz,hd,dq,rest⟩ :=
    Slice.ofLiftedWitness (i := i) st.lift dt wf res.1 st.top st.master.1 hq qr wn wh
      na al wc ac nh mh hy (by
        intro b' hb' bq
        obtain ⟨d,hd,db,x,w,z',_,dx,hdx⟩ := label b' hb' bq
        exact ⟨d,hd,db,x,w,z',dx,hdx⟩)
  exact ⟨x,w,z',d,h',xW,xn,xw,xz,hd,dt.tr hd hq hp dq qp,rest⟩

/-- The local properness test holds at the top and the elementary lift
at r. At their common strengthening b the decided coordinate is in both
the iterand and the lifted model. -/
theorem chooseInLift (extract : extract_type.{u}) (witness : liftedSliceWitness_type.{u})
    (sup : support.{u} C L) (localF : facts.{u} C L)
    (law : laws (M := ZFSet.{u}) Vmem L) (wf : WellFounded e) (res : result e C L) :
    liftedChoice e C L := by
  intro K χ θ N i P R o U V u s r l st
  refine ⟨hitsOfMaster witness sup localF law wf res st,?_⟩
  intro b z hb br zn nz mz
  have dt := st.data
  obtain ⟨k,ck,_⟩ := (res.1.2.2.1 o).1 χ
  have nk := (res.1.1 P k).mp (NameProof.checkFacts dt.H res.1 P o P st.top.1 st.top.1 χ k ck).1
  have proper := (dt.goodF ![u,s,k] (parse (localProper K.val)) Fin.elim0).1
    o b st.top.1 hb (st.top.2 b hb) (st.proper k ck)
  have elem := (dt.goodF ![l,k] (parse (Specs.JointFoundations.FND02.LiftMaster.assertion K.val))
    Fin.elim0).1 r b st.master.1 hb br (st.lift.elem k ck)
  obtain ⟨v,m,hv,vb,nm,mu,mz,fm⟩ :=
    extract sup localF law wf dt.H dt.ac res dt.ord st.top hb K u s k l z
      st.carrier.2.1 st.order.2.1 nk st.lift.named nz.1 proper elem
      (st.lift.contains u st.carrier.1 st.carrier.2 b hb)
      (st.lift.contains s st.order.1 st.order.2 b hb)
      (st.lift.contains z zn nz b hb) mz
  exact ⟨v,m,hv,vb,nm,mu,fm,mz⟩

end

/-- Use the same name and forcing codes in V and in every transitive
ZFC set ground. Membership is well founded in both cases. -/
theorem buildChoices (extract : extract_type.{u}) (witness : liftedSliceWitness_type.{u}) :
    ∀ C L, remaining.{u} C L := by
  intro C L res _ sup gl ext
  have localF : facts.{u} C L := by
    intro M inst tr B H ac
    obtain ⟨r,ab,g,act,_⟩ := ext M tr H ac
    exact ⟨r,ab,g,act⟩
  have build {G : Type (u+1)} [Nonempty G] {e : G → G → Prop}
      (H : modelsZF e) (ac : Core.satisfies e choiceAx default)
      (wf : WellFounded e) (dec : result e C L) (gr : groundLift e C L) :
      localChoices e C L :=
    choicesOfSingle H ac wf dec (singleOfLifted H ac wf dec gr
      (chooseInLift extract witness sup localF res.1 wf dec))
  refine ⟨build ExtensionProof.ambient ambientChoice ZFSet.mem_wf res gl,?_⟩
  intro M inst tr B H ac
  obtain ⟨dec,_,_,_,gr,_⟩ := ext M tr H ac
  exact build H ac (InvImage.wf (fun x : ↥M => x.val) ZFSet.mem_wf) dec gr

end JointFoundations.FND02.MasterSuccessor

namespace JointFoundations.FND02

theorem masterSuccessor_conditional.{u}
    (extract : Specs.JointFoundations.FND02.ForcedIterandMaster.extract_type.{u})
    (witness : Specs.JointFoundations.FND02.LiftedSliceWitness.liftedSliceWitness_type.{u}) :
    Specs.JointFoundations.FND02.MasterSuccessor.masterSuccessor_type.{u} :=
  MasterSuccessor.assemble (MasterSuccessor.buildChoices extract witness) liftMaster

end JointFoundations.FND02

universe v8_closure_424a7268e1e2c63f_u0
theorem _root_.«JointFoundations».«FND02».«masterSuccessor» : _root_.«Specs».«JointFoundations».«FND02».«MasterSuccessor».«masterSuccessor_type».{v8_closure_424a7268e1e2c63f_u0} :=
  @_root_.«JointFoundations».«FND02».«masterSuccessor_conditional».{v8_closure_424a7268e1e2c63f_u0} (@_root_.«JointFoundations».«FND02».«ForcedIterandMaster».«extract».{v8_closure_424a7268e1e2c63f_u0}) (@_root_.«JointFoundations».«FND02».«liftedSliceWitness».{v8_closure_424a7268e1e2c63f_u0})
