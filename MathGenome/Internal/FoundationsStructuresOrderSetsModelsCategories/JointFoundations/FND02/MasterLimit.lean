import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MasterCriteria
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.IterationMembership
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.D03_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MasterLimit
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Iterations
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TopConvention
import Batteries.Tactic.OpenPrivate

universe w u
namespace JointFoundations.FND02.MasterLimit
open Core Core.Forcing Core.Names Core.Iterations Core.Atomic Core.MasterLimit
open Core.IterationMembership
open private Top.inter from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TopConvention

theorem localTests : Specs.JointFoundations.FND02.MasterLimit.local_type.{u} :=
  Iterations.localTests

variable {A : Type w} [Nonempty A] {E : A → A → Prop} {C : Atomic.Codes}
  {L : Names.Codes} {a Q S T F N δ i P R B o U V D q x r : A}

theorem diagonal (H : modelsZF E) (sys : System E C true a Q S T F)
    (st : stage E F δ U V D) :
    ∀ i, i = δ → ∀ P R B o, stage E F i P R B →
    ∀ q x, start E C L N i P R o U q x → ∃ r, finish E C L N i P R o U V q x r := by
  rintro _ rfl P R B o si q x ⟨m,_,h⟩
  obtain ⟨rfl,rfl,rfl⟩ := Iterations.stageUnique H sys st si
  have self (p) (hp : E p U) : isRestriction E p _ p :=
    fun z => ⟨fun hz => ⟨hz,((sys.carrier _ _ _ _ st p).mp hp).1.2 z hz⟩,And.left⟩
  refine ⟨q,m,self q m.1,?_⟩
  intro s hs le
  obtain ⟨v,hv,l,p,b,pn,hp,d,t,k⟩ := h s hs le
  have eq := (existsRestriction E H p _).unique t (self p hp)
  subst b
  exact ⟨v,hv,l,p,v,pn,hp,self v hv,d,k⟩

/-- After deciding p at t, arbitrarily far along N ∩ δ we can refine any
extension of t to see a stronger condition u through that stage. -/
def tracks (E : A → A → Prop) (F N δ U V p t : A) :=
  ∀ k, E k N → E k δ → ∀ w, E w U → stronger E V w t →
    ∃ j P R B z u v b, E k j ∧ (E j δ ∨ j = δ) ∧ stage E F j P R B ∧
      E z U ∧ stronger E V z w ∧ E u U ∧ stronger E V u p ∧
      isRestriction E z j v ∧ isRestriction E u j b ∧ stronger E R v b

theorem trackedPrefixes
    (d : Iterations.Verification.Context E C true a Q S T F)
    (st : stage E F δ U V D) {p t : A} (hp : E p U)
    (sub : ∀ k, support E T p k → E k N)
    (h : tracks E F N δ U V p t) : prefixForcing E U V T p t := by
  intro k hk l next w hw wt
  have kd : E k δ := ((d.fn st hp).1.1 k).mpr (by
    obtain ⟨x,hx,_⟩ := hk
    exact ⟨x,hx⟩)
  obtain ⟨j,P,R,B,z,u,v,b,kj,jd,sj,hz,zw,hu,up,zv,ub,vb⟩ :=
    h k (sub k hk) kd w hw wt
  have res := Iterations.verification E d.H d.ac C d.valid true a Q S T F d.ord d.data d.sys d.fac
  obtain ⟨f,g,pr,_,gr,_⟩ := res.project _ _ _ _ _ _ _ _ sj st jd
  obtain ⟨y,py⟩ := (pr.res.1.1 p).mp hp
  have by' := pr.mono u p b y ((gr u b).mpr ⟨hu,ub⟩) py up
  have vy := (res.pre _ _ _ _ sj).1.2.2.2 v b y
    (Iterations.stageRestrict d.H d.sys sj st jd hz zv)
    (Iterations.stageRestrict d.H d.sys sj st jd hu ub)
    ((pr.onto y).mpr ⟨p,py⟩) vb by'
  obtain ⟨c,yc⟩ := (pr.emb.1.1 y).mp ((pr.onto y).mpr ⟨p,py⟩)
  have zc := (pr.adj z v c y ((gr z v).mpr ⟨hz,zv⟩) yc).mp vy
  obtain ⟨m,pm,_⟩ := existsRestriction E d.H p l
  refine ⟨z,hz,zw,c,pr.into y c yc,zc,m,pm,?_⟩
  have lj : setIncl E l j := by
    intro i hi
    rcases (next i).mp hi with ik|rfl
    · exact (d.ordinal sj).1 k kj i ik
    exact kj
  have cy := ((gr c y).mp (pr.retract y c yc)).2
  have ym := Iterations.Verification.nested d.H lj ((gr p y).mp py).2 pm
  intro z'
  apply (ym z').trans
  constructor
  · exact fun ⟨e,h'⟩ => ⟨((cy z').mp e).1,h'⟩
  rintro ⟨e,i,hi,h'⟩
  exact ⟨(cy z').mpr ⟨e,i,lj i hi,h'⟩,i,hi,h'⟩

/-- The frozen support test is phrased at the final index a. Pad to a,
apply the test there and project common extensions back to δ. -/
theorem stageMembership
    (mem : Specs.JointFoundations.FND02.IterationMembership.ground_type.{w})
    (d : Iterations.Verification.Context E C true a Q S T F)
    (st : stage E F δ U V D) {p t : A} (hp : E p U) (ht : E t U)
    (h : prefixForcing E U V T p t) :
    denseAt E U V (fun s => stronger E V s p) t := by
  obtain ⟨X,Y,Z,sx⟩ := d.sys.full a (.inr rfl)
  have res := Iterations.verification E d.H d.ac C d.valid true a Q S T F d.ord d.data d.sys d.fac
  obtain ⟨f,g,pr,emb,gr,_⟩ := res.project _ _ _ _ _ _ _ _ st sx (Iterations.stageIndex d.sys st)
  obtain ⟨b,pb⟩ := (pr.emb.1.1 p).mp hp
  obtain ⟨c,tc⟩ := (pr.emb.1.1 t).mp ht
  have bp := ((gr b p).mp (pr.retract p b pb)).2
  have pref : prefixForcing E X Y T b c := by
    rintro k ⟨x,bx,nt⟩ j nj w hw wc
    have ka := ((d.fn sx (pr.into p b pb)).1.1 k).mpr ⟨x,bx⟩
    have kd : E k δ := by
      by_contra nk
      exact nt ((((emb p b).mp pb).2.2.2 k ka nk x).mp bx)
    have jd : setIncl E j δ := by
      intro l hl
      rcases (nj l).mp hl with lk|rfl
      · exact (d.ordinal st).1 k kd l lk
      exact kd
    obtain ⟨v,wv⟩ := (pr.res.1.1 w).mp hw
    have hv := (pr.onto v).mpr ⟨w,wv⟩
    obtain ⟨z,hz,zv,u,hu,zu,m,pm,um⟩ :=
      h k ⟨x,(Iterations.Verification.subValue d.H bp).mpr ⟨kd,bx⟩,nt⟩ j nj v hv
        ((pr.adj w v c t wv tc).mpr wc)
    obtain ⟨l,lz,lw⟩ := pr.lift w v z wv hz zv
    obtain ⟨e,ue⟩ := (pr.emb.1.1 u).mp hu
    have eu := ((gr e u).mp (pr.retract u e ue)).2
    exact ⟨l,((gr l z).mp lz).1,lw,e,pr.into u e ue,(pr.adj l z e u lz ue).mp zu,m,
      Iterations.Verification.through d.H jd bp pm,
      Iterations.Verification.through d.H jd eu um⟩
  have denseB := ((mem E d.H d.ac C d.valid a Q S T F X Y Z d.ord d.data d.sys d.fac sx
    b (pr.into p b pb)).1 c (pr.into t c tc) pref).2
  intro s hs st'
  obtain ⟨u,su⟩ := (pr.emb.1.1 s).mp hs
  obtain ⟨w,hw,wu,wb⟩ := denseB u (pr.into s u su) ((pr.order s t u c su tc).mp st')
  obtain ⟨v,wv⟩ := (pr.res.1.1 w).mp hw
  exact ⟨v,(pr.onto v).mpr ⟨w,wv⟩,(pr.adj w v u s wv su).mpr wu,
    (pr.adj w v b p wv pb).mpr wb⟩

/-- The support argument common to the original name and all dense demands. -/
theorem capture
    (mem : Specs.JointFoundations.FND02.IterationMembership.ground_type.{w})
    (d : Iterations.Verification.Context E C true a Q S T F)
    (st : stage E F δ U V D)
    (sub : ∀ p, E p N → E p U → ∀ k, support E T p k → E k N)
    {p t : A} (pn : E p N) (hp : E p U) (ht : E t U) (h : tracks E F N δ U V p t) :
    denseAt E U V (fun s => stronger E V s p) t :=
  stageMembership mem d st hp ht (trackedPrefixes d st hp (sub p pn hp) h)

theorem fusionConclusion
    (mem : Specs.JointFoundations.FND02.IterationMembership.ground_type.{w})
    (d : Iterations.Verification.Context E C true a Q S T F)
    (st : stage E F δ U V D) (si : stage E F i P R B) (idelta : E i δ ∨ i = δ)
    (hr : E r U) (rq : isRestriction E r i q)
    (sub : ∀ p, E p N → E p U → ∀ k, support E T p k → E k N)
    (initial : denseAt E U V (fun t => ∃ p v, E p N ∧ E p U ∧ isRestriction E t i v ∧
      decides E C L P R o x p v ∧ tracks E F N δ U V p t) r)
    (demands : ∀ W, E W N → openTest E U V W →
      denseAt E U V (fun t => ∃ p, E p N ∧ E p W ∧ tracks E F N δ U V p t) r) :
    finish E C L N i P R o U V q x r := by
  have res := Iterations.verification E d.H d.ac C d.valid true a Q S T F d.ord d.data d.sys d.fac
  have pre := (res.pre _ _ _ _ st).1
  refine ⟨⟨hr,?_⟩,rq,?_⟩
  · intro W wn den op
    obtain ⟨I,hI⟩ := Top.inter d.H W N
    refine ⟨I,hI,fun p hp => den.1 p ((hI p).mp hp).1,hr,?_⟩
    intro s hs sr
    obtain ⟨t,ht,ts,p,pn,pw,h⟩ := demands W wn ⟨den,op⟩ s hs sr
    obtain ⟨z,hz,zt,zp⟩ := capture mem d st sub pn (den.1 _ pw) ht h t ht (pre.2.2.1 _ ht)
    exact ⟨p,(hI p).mpr ⟨pw,pn⟩,z,hz,pre.2.2.2 z t s hz ht hs zt ts,zp⟩
  intro s hs sr
  obtain ⟨t,ht,ts,p,v,pn,hp,tv,⟨y,checkY,eq⟩,h⟩ := initial s hs sr
  obtain ⟨z,hz,zt,zp⟩ := capture mem d st sub pn hp ht h t ht (pre.2.2.1 _ ht)
  obtain ⟨b,zb,_⟩ := existsRestriction E d.H z i
  have reg := (d.valid P R (res.pre _ _ _ _ si).1).2.2
  exact ⟨z,hz,pre.2.2.2 z t s hz ht hs zt ts,p,b,pn,hp,zb,
    ⟨y,checkY,(reg x y).2.1 v b (Iterations.stageRestrict d.H d.sys si st idelta ht tv)
      (Iterations.stageRestrict d.H d.sys si st idelta hz zb)
      (d.restrictLE si st idelta hz ht zb tv zt) eq⟩,zp⟩

/-- The test in the smaller forcing, with the projected witness inlined. -/
def projectedTest (E : A → A → Prop) (P R V g W u b s : A) :=
  incompatible E P R s b ∨
    ∃ t c, E t W ∧ stronger E V t u ∧ graphValue E g t c ∧ stronger E R s c

omit [Nonempty A] in
theorem projectedOpen {f g W u b Z : A}
    (pre : isPreorder E P R) (big : isPreorder E U V)
    (pr : Projection E P R U V f g) (den : dense E U V W)
    (hu : E u U) (ub : graphValue E g u b)
    (testZ : ∀ s, E s Z ↔ E s P ∧ projectedTest E P R V g W u b s) :
    openTest E P R Z := by
  have sub : Omega.incl E Z P := fun s hs => ((testZ s).mp hs).1
  refine ⟨⟨sub,?_⟩,sub,?_⟩
  · intro s hs
    by_cases c : compatible E P R s b
    · obtain ⟨v,hv,vs,vb⟩ := c
      obtain ⟨y,yv,yu⟩ := pr.lift u b v ub hv vb
      have hy := (pr.res.1.1 y).mpr ⟨v,yv⟩
      obtain ⟨t,tw,ty⟩ := den.2 y hy
      have ht := den.1 t tw
      obtain ⟨z,tz⟩ := (pr.res.1.1 t).mp ht
      have hz := (pr.onto z).mpr ⟨t,tz⟩
      exact ⟨z,(testZ z).mpr ⟨hz,.inr ⟨t,z,tw,big.2.2.2 t y u ht hy hu ty yu,tz,
        pre.2.2.1 z hz⟩⟩,pre.2.2.2 z v s hz hv hs (pr.mono t y z v tz yv ty) vs⟩
    exact ⟨s,(testZ s).mpr ⟨hs,.inl c⟩,pre.2.2.1 s hs⟩
  intro s v sz hv vs
  obtain ⟨hs,h⟩ := (testZ s).mp sz
  refine (testZ v).mpr ⟨hv,?_⟩
  rcases h with bad|⟨t,c,tw,tu,tc,sc⟩
  · left
    rintro ⟨z,hz,zv,zb⟩
    exact bad ⟨z,hz,pre.2.2.2 z v s hz hv hs zv vs,zb⟩
  exact .inr ⟨t,c,tw,tu,tc,pre.2.2.2 v s c hv hs ((pr.onto c).mpr ⟨t,tc⟩) vs sc⟩

/- Once the projected test and its witnesses have been reflected into N,
mastery supplies the dense choices used for mixing. -/
omit [Nonempty A] in
theorem projectedChoice {f g W u b Z : A}
    (pre : isPreorder E P R) (big : isPreorder E U V)
    (pr : Projection E P R U V f g) (den : dense E U V W)
    (hu : E u U) (ub : graphValue E g u b)
    (testZ : ∀ s, E s Z ↔ E s P ∧ projectedTest E P R V g W u b s)
    (zn : E Z N)
    (reflect : ∀ s, E s N → E s Z → compatible E P R s b →
      ∃ t c, E t N ∧ E t W ∧ stronger E V t u ∧ graphValue E g t c ∧ stronger E R s c)
    (m : master E P R N q) {v : A} (hv : E v P) (vq : stronger E R v q)
    (vb : stronger E R v b) :
    ∃ z, E z P ∧ stronger E R z v ∧
      ∃ t c, E t N ∧ E t W ∧ stronger E V t u ∧ graphValue E g t c ∧ stronger E R z c := by
  have op := projectedOpen pre big pr den hu ub testZ
  obtain ⟨I,hI,pred⟩ := m.2 Z zn op.1 op.2
  obtain ⟨s,si,z,hz,zv,zs⟩ := pred.2.2 v hv vq
  obtain ⟨sz,sn⟩ := (hI s).mp si
  have zb := pre.2.2.2 z v b hz hv ((pr.onto b).mpr ⟨u,ub⟩) zv vb
  obtain ⟨t,c,tn,tw,tu,tc,sc⟩ := reflect s sn sz ⟨z,hz,zs,zb⟩
  exact ⟨z,hz,zv,t,c,tn,tw,tu,tc,pre.2.2.2 z s c hz (pred.1 s si)
    ((pr.onto c).mpr ⟨t,tc⟩) zs sc⟩

open TruthProof AtomicProof NameProof HierarchyProof
open private hitM hitS hitE facts useT useReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicTruth
open private conditionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicForcing
open private unfoldName graphDown graphUp from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private app appReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
open private cut realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private TwoStep.meetCone from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TwoStep

private theorem childInfo (H : modelsZF E) {s t : A} (n : isName E P x)
    (g : graphValue E x s t) : isName E P s ∧ E t P := by
  obtain ⟨z,hz,k⟩ := g
  obtain ⟨a,na,b,hb,j⟩ := (unfoldName H P x).mp n z hz
  obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ k j).mp rfl
  exact ⟨na,hb⟩

private theorem checkEdge (H : modelsZF E) (law : laws E L) {p y s t : A}
    (c : check E L o p y) :
    graphValue E y s t ↔ t = o ∧ ∃ b, E b p ∧ check E L o b s := by
  have h := (law.2.2.1 o).2 _ _ c
  constructor
  · rintro ⟨z,hz,k⟩
    obtain ⟨b,hb,a,ca,j⟩ := (h z).mp hz
    obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ k j).mp rfl
    exact ⟨rfl,b,hb,ca⟩
  rintro ⟨rfl,b,hb,cs⟩
  obtain ⟨z,k,_⟩ := pairExists E H s t
  exact ⟨z,(h z).mpr ⟨b,hb,s,cs,k⟩,k⟩

local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
section Actual
variable {M : ZFSet.{u}} [Nonempty ↥M]
local notation "W" => inner Vmem M
set_option maxHeartbeats 800000

/-- Equality to a check name is sound even before quotienting the preorder.
Induct on the ground value, using the generic inclusion and membership tests. -/
theorem decisionValue (tr : transSet Vmem M) (H : modelsZF W)
    (law : laws W L) {P R o : ↥M} (pre : isPreorder W P R) (top : greatest W P R o)
    (cl : clauses W C P R) {G : ZFSet.{u}}
    (g : genericOver W P R {p | p.val ∈ G}) {J : Names.Codes} (j : laws (M := ZFSet.{u}) Vmem J)
    (p : ↥M) : ∀ x v : ↥M, isName W P x → v.val ∈ G →
      decides W C L P R o x p v → val Vmem J G x.val p.val := by
  have f : facts W C P R := ⟨cl,conditionSet H _ P R,conditionSet H _ P R⟩
  have og : o.val ∈ G := by
    obtain ⟨z,hz⟩ := g.1.2.1
    exact g.1.2.2.1 z hz o top.1 (top.2 z (g.1.1 z hz))
  have vl := j.2.2.2.2.1 G
  suffices ∀ a : ZFSet.{u}, ∀ ha : a ∈ M, ∀ x v : ↥M, isName W P x → v.val ∈ G →
      decides W C L P R o x ⟨a,ha⟩ v → val Vmem J G x.val a from this p.val p.property
  intro a
  induction a using ZFSet.inductionOn with
  | _ a ih =>
    rintro ha x v nx vg ⟨y,cy,e⟩
    have validY : ∀ t s, graphValue W y t s → W s P := fun t s k =>
      ((checkEdge H law cy).mp k).1.symm ▸ top.1
    have validX := fun t s (k : graphValue W x t s) => (childInfo H nx k).2
    obtain ⟨xy,yx⟩ := (hitE cl pre.2.2 g x y).mp ⟨v,vg,e⟩
    obtain ⟨z,vz,_⟩ := vl.1 x.val
    suffices z = a by rw [← this]; exact vz
    apply ZFSet.ext
    intro b
    refine (vl.2 _ _ vz b).trans ?_
    constructor
    · rintro ⟨t,⟨s,sg,k⟩,vt⟩
      obtain ⟨tm,sm,h⟩ := graphDown tr (x := x) k
      have m := (hitS f pre.2.2 g x y validX).mp xy _ _ h sg
      obtain ⟨u,r,l,_,w,wg,eq⟩ := (hitM f pre.2.2 g _ y validY).mp m
      obtain ⟨_,c,hc,cu⟩ := (checkEdge H law cy).mp l
      have vc := ih c.val hc c.property ⟨t,tm⟩ w (childInfo H nx h).1 wg ⟨u,cu,eq⟩
      rw [(vl.1 t).unique vt vc]
      exact hc
    intro ba
    let c : ↥M := ⟨b,tr _ ha _ ba⟩
    obtain ⟨u,cu,_⟩ := (law.2.2.1 o).1 c
    have edge : graphValue W y u o := (checkEdge H law cy).mpr ⟨rfl,c,ba,cu⟩
    have m := (hitS f pre.2.2 g y x validY).mp yx u o edge og
    obtain ⟨t,s,k,sg,w,wg,eq⟩ := (hitM f pre.2.2 g _ x validX).mp m
    have both' := (cl.2.2 _ _ _ (g.1.1 w wg)).mp eq
    exact ⟨t.val,⟨s.val,sg,graphUp tr k⟩,ih b ba c.property t w (childInfo H nx k).1 wg
      ⟨u,cu,(cl.2.2 _ _ _ (g.1.1 w wg)).mpr ⟨both'.2,both'.1⟩⟩⟩
end Actual

open FirstOrder FirstOrder.Language
local notation "up4" x:max => some (some (some (some x)))
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))

set_option maxHeartbeats 800000 in
private theorem decisionSet (H : modelsZF E) (C : Atomic.Codes) (L : Names.Codes)
    (N U V g P R o x : A) :
    ∃ D, ∀ s, E s D ↔ E s U ∧
      ∃ p v y, E p N ∧ E p U ∧ graphValue E g s v ∧ check E L o p y ∧
        test E C.equal P R x y v ∧ stronger E V s p := by
  apply cut H U _ (k := 8)
    (exist (exist (exist (Core.mem v2 (up4 0) ⊓ (Core.mem v2 (up4 1) ⊓
      (Core.eval (up4 3) v3 v1 ⊓ (app L.checkF (fun _ => up4 6) v2 v0 ⊓
      (useT C.equal (up4 4) (up4 5) (up4 7) v0 v1 ⊓ Core.eval (up4 2) v3 v2))))))))
    ![N,U,V,g,P,R,o,x]
  intro s
  let _ := interpret E
  simp only [Core.satisfies,existClause,Formula.realize_inf,memReal,realEval,
    appReal,useReal,Option.elim,Function.comp_def]
  rfl

theorem actualOfGround
    (ground : Specs.JointFoundations.FND02.MasterLimit.ground_type.{u+1}) :
    Specs.JointFoundations.FND02.MasterLimit.actual_type.{u} := by
  intro M _ tr E H ac C ok L law a Q S T F N δ ctx ih i ni idelta P R B o U V D si top st q x beginAt
  obtain ⟨r,fin⟩ := ground E H ac C ok L law a Q S T F N δ ctx ih i ni idelta
    P R B o U V D si top st q x beginAt
  refine ⟨r,fin,?_⟩
  intro K gen rk
  have res := Iterations.verification E H ac C ok true a Q S T F ctx.ord ctx.data ctx.sys ctx.fac
  obtain ⟨f,g,pr,_,gr,_⟩ := res.project _ _ _ _ _ _ _ _ si st idelta
  have pre := (res.pre _ _ _ _ si).1
  have big := (res.pre _ _ _ _ st).1
  obtain ⟨_,_,_,proj⟩ := Iterations.actual.{u}
  obtain ⟨G,genG,eq,_⟩ := (proj M tr H P R U V f g pre big pr).2 K gen
  have kg := (ExternalGround.groundGeneric M tr U V K gen.1.1).mpr gen
  have gg := (ExternalGround.groundGeneric M tr P R G genG.1.1).mpr genG
  have image (b : ↥M) : b.val ∈ G ↔ ∃ s : ↥M, s.val ∈ K ∧ isRestriction E s i b := by
    refine (Set.ext_iff.mp eq b).trans ?_
    constructor
    · rintro ⟨s,sk,h⟩
      exact ⟨s,sk,((gr s b).mp h).2⟩
    rintro ⟨s,sk,h⟩
    exact ⟨s,sk,(gr s b).mpr ⟨kg.1.1 s sk,h⟩⟩
  refine ⟨G,genG,image,?_⟩
  intro J jl
  obtain ⟨Z,hZ⟩ := decisionSet H C L N U V g P R o x
  have den : denseBelow E U V Z r := by
    refine ⟨fun _ h => ((hZ _).mp h).1,fin.1.1,?_⟩
    intro t ht tr'
    obtain ⟨s,hs,l,p,v,pn,hp,sv,⟨y,cy,e⟩,sp⟩ := fin.2.2 t ht tr'
    exact ⟨s,(hZ s).mpr ⟨hs,p,v,y,pn,hp,(gr s v).mpr ⟨hs,sv⟩,cy,e,sp⟩,l⟩
  obtain ⟨s,sk,h⟩ := TwoStep.meetCone H big kg rk den
  obtain ⟨_,p,v,y,pn,hp,sv,cy,e,sp⟩ := (hZ s).mp h
  have vg := (image v).mpr ⟨s,sk,((gr s v).mp sv).2⟩
  exact ⟨p.val,kg.1.2.2.1 s sk p hp sp,pn,
    decisionValue tr H law pre top (ok P R pre).1 gg jl p x v beginAt.2.1 vg ⟨y,cy,e⟩⟩

section Union
open Codes.Grid Iterations.Verification.Support
open private Mixing.Context Mixing.Context.mk Mixing.Context.select from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Mixing
open private unionSet eqReal extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private pairReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
local notation "up5" x:max => some (up4 x)
local notation "up6" x:max => some (up5 x)
local notation "v4" => some v3
local notation "v5" => some v4

/- Use ground choice twice. Select an injection on each support, then
choose a pair of indices witnessing each coordinate of the union. -/
set_option maxHeartbeats 1200000 in
theorem unionSmall (H : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (pre : isPreorder E P R) (ok : Core.Mixing.valid E C P R)
    {Y p j : A} (cnt : atMostCountable E Y) (fn : graphOn E p j)
    (parts : ∀ u, E u Y → small E true T u)
    (cover : ∀ i, support E T p i → ∃ u, E u Y ∧ support E T u i) :
    small E true T p := by
  have d : Mixing.Context E C P R := Mixing.Context.mk H ((choiceEquivalences E H).2.2.mpr ac) pre ok
  obtain ⟨ω,ho,h,hf,hi,hinj⟩ := cnt
  obtain ⟨base⟩ := baseExists H ho
  obtain ⟨e⟩ := enumerate base
  let good := fun u f =>
    (∀ i, support E T u i → ∃ x, E x ω ∧ graphValue E f i x) ∧
    ∀ i j x, graphValue E f i x → graphValue E f j x → i = j
  have ex (u) (hu : E u Y) : ∃ f, good u f := by
    obtain ⟨X,o,n,f,hX,hO,hn,ff,fi,inj⟩ := parts u hu
    have eq : o = ω := extSet H fun i => ⟨hO.2 ω ho.1 i,ho.2 o hO.1 i⟩
    change n = o at hn
    subst n o
    refine ⟨f,?_,inj⟩
    intro i off
    obtain ⟨x,ix⟩ := (ff.1.1 i).mp ((hX i).mpr off)
    exact ⟨x,fi _ _ ix,ix⟩
  let φ : ClassRec.Rel 2 :=
    univ ((exist (Core.eval v3 v1 v0 ⊓ (Core.eval (up4 0) v1 v0).not)).imp
      (bex (some (some (some 1))) (Core.eval v2 v1 v0))) ⊓
    univ (univ (univ ((Core.eval v3 v2 v0).imp ((Core.eval v3 v1 v0).imp (Core.eq v2 v1)))))
  have law (u f) : instanceRel E φ ![T,ω] u f ↔ good u f := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,φ,good,support,univClause,existClause,
      Core.bex,Formula.realize_imp,Formula.realize_inf,Formula.realize_not,realEval,
      memReal,eqReal,Option.elim]
    rfl
  obtain ⟨l,lf,gl⟩ := Mixing.Context.select d ⟨2,φ,![T,ω],law⟩ Y ex
  obtain ⟨Z,hZ⟩ := supportSet H fn T
  let tag := fun i k => ∃ u f x b, graphValue E h u b ∧ graphValue E l u f ∧
    graphValue E f i x ∧ code E e.f k x b
  have total (i) (iz : E i Z) : ∃ k, tag i k := by
    obtain ⟨u,uy,ui⟩ := cover i ((hZ i).mp iz)
    obtain ⟨b,ub⟩ := (hf.1.1 u).mp uy
    obtain ⟨f,uf⟩ := (lf.1.1 u).mp uy
    obtain ⟨x,hx,ix⟩ := (gl u f uf).1 i ui
    obtain ⟨k,c,_⟩ := Iterations.Verification.Support.unique e ⟨x,hx⟩ ⟨b,hi u b ub⟩
    exact ⟨k,u,f,x,b,ub,uf,ix,c⟩
  let ψ : ClassRec.Rel 3 := exist (exist (exist (exist
    (Core.eval (up6 0) v3 v0 ⊓ (Core.eval (up6 1) v3 v2 ⊓
      (Core.eval v2 v5 v1 ⊓ Codes.Grid.coords (up6 2) v4 v1 v0))))))
  have tags (i k) : instanceRel E ψ ![h,l,e.f] i k ↔ tag i k := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,ψ,tag,existClause,Formula.realize_inf,
      Codes.Grid.coords,realEval,pairReal,Option.elim]
    rfl
  obtain ⟨g,gf,gt⟩ := Mixing.Context.select d ⟨3,ψ,![h,l,e.f],tags⟩ Z total
  refine ⟨Z,ω,ω,g,hZ,ho,rfl,gf,?_,?_⟩
  · intro i k ik
    obtain ⟨_,_,_,_,_,_,_,y,ky,_⟩ := gt i k ik
    exact (e.hist.1.1.1 k).mpr ⟨y,ky⟩
  intro i j k ik jk
  obtain ⟨u,f,x,b,ub,uf,ix,c⟩ := gt i k ik
  obtain ⟨v,g,y,a,va,vg,jy,c'⟩ := gt j k jk
  obtain ⟨rfl,rfl⟩ := decode e c c'
  have uv := hinj u v b ub va
  subst v
  have fg := (lf.1.2 u ((lf.1.1 u).mpr ⟨_,uf⟩)).unique uf vg
  subst g
  exact (gl u f uf).2 i j x ix jy

/-- Y is the ground set of successive master conditions, with domains
cofinal in σ. No equality between σ and δ is needed. -/
theorem paddedUnion
    (d : Iterations.Verification.Context E C true a Q S T F)
    (st : stage E F δ U V D) {σ Y : A} (ss : stage E F σ P R B)
    (sd : E σ δ ∨ σ = δ) (cnt : atMostCountable E Y)
    (parts : ∀ u, E u Y → ∃ j X Z W, setIncl E j σ ∧ stage E F j X Z W ∧ E u X)
    (cofinal : ∀ i, E i σ → ∃ u, E u Y ∧ ∃ x, graphValue E u i x)
    (coherent : ∀ u, E u Y → ∀ v, E v Y → ∀ i x y,
      graphValue E u i x → graphValue E v i y → x = y) :
    ∃ p r, (∀ z, E z p ↔ ∃ u, E u Y ∧ E z u) ∧ E p P ∧ E r U ∧ pad E T σ δ p r ∧
      ∀ u, E u Y → ∀ j, graphOn E u j → isRestriction E r j u := by
  obtain ⟨p,hp⟩ := unionSet d.H Y
  have val (i x) : graphValue E p i x ↔ ∃ u, E u Y ∧ graphValue E u i x := by
    constructor
    · rintro ⟨z,hz,k⟩
      obtain ⟨u,hu,zu⟩ := (hp z).mp hz
      exact ⟨u,hu,z,zu,k⟩
    rintro ⟨u,hu,z,zu,k⟩
    exact ⟨z,(hp z).mpr ⟨u,hu,zu⟩,k⟩
  have dom (i) : E i σ ↔ ∃ x, graphValue E p i x := by
    constructor
    · intro hi
      obtain ⟨u,hu,x,ux⟩ := cofinal i hi
      exact ⟨x,(val i x).mpr ⟨u,hu,ux⟩⟩
    rintro ⟨x,px⟩
    obtain ⟨u,hu,ux⟩ := (val i x).mp px
    obtain ⟨j,X,Z,W,js,sj,h⟩ := parts u hu
    exact js i (((d.fn sj h).1.1 i).mpr ⟨x,ux⟩)
  have fn : graphOn E p σ := by
    refine ⟨⟨dom,?_⟩,?_⟩
    · intro i hi
      obtain ⟨x,px⟩ := (dom i).mp hi
      refine ⟨x,px,?_⟩
      intro y py
      obtain ⟨u,hu,ux⟩ := (val i x).mp px
      obtain ⟨v,hv,vy⟩ := (val i y).mp py
      exact coherent v hv u hu i y x vy ux
    intro z hz
    obtain ⟨u,hu,zu⟩ := (hp z).mp hz
    obtain ⟨j,X,Z,W,js,sj,h⟩ := parts u hu
    obtain ⟨i,hi,k⟩ := (d.fn sj h).2 z zu
    exact ⟨i,js i hi,k⟩
  have sub {u j} (hu : E u Y) (g : graphOn E u j) : setIncl E j σ := by
    intro i hi
    obtain ⟨x,ux⟩ := (g.1.1 i).mp hi
    exact (dom i).mpr ⟨x,(val i x).mpr ⟨u,hu,ux⟩⟩
  have restrict {u j} (hu : E u Y) (g : graphOn E u j) : isRestriction E p j u := by
    apply Iterations.Verification.restrictBy d.H fn g (sub hu g)
    intro i x hi
    refine ⟨?_,fun ux => (val i x).mpr ⟨u,hu,ux⟩⟩
    intro px
    obtain ⟨y,uy⟩ := (g.1.1 i).mp hi
    have eq := (fn.1.2 i (sub hu g i hi)).unique px ((val i y).mpr ⟨u,hu,uy⟩)
    exact eq.symm ▸ uy
  have pre := (d.good ss).1
  have sm : small E true T p := by
    apply unionSmall d.H d.ac pre (d.valid P R pre) cnt fn
    · intro u hu
      obtain ⟨j,X,Z,W,js,sj,h⟩ := parts u hu
      exact ((d.sys.carrier _ _ _ _ sj u).mp h).2.1
    rintro i ⟨x,px,n⟩
    obtain ⟨u,hu,ux⟩ := (val i x).mp px
    exact ⟨u,hu,x,ux,n⟩
  have legalP : E p P := by
    refine (d.sys.carrier _ _ _ _ ss p).mpr ⟨fn,sm,?_⟩
    intro i hi
    obtain ⟨u,hu,x,ux⟩ := cofinal i hi
    obtain ⟨j,X,Z,W,js,sj,h⟩ := parts u hu
    have g := d.fn sj h
    have ij := (g.1.1 i).mpr ⟨x,ux⟩
    obtain ⟨A',R',B',q',y,v,si,qi,uy,yb,uv,hv,t⟩ :=
      ((d.sys.carrier _ _ _ _ sj u).mp h).2.2 i ij
    exact ⟨A',R',B',q',y,v,si,qi,(val i y).mpr ⟨u,hu,uy⟩,yb,
      Iterations.Verification.through d.H ((d.ordinal sj).1 i ij) (restrict hu g) uv,hv,t⟩
  obtain ⟨r,⟨hr,padR⟩,_⟩ := d.padding ss st sd legalP
  exact ⟨p,r,hp,legalP,hr,padR,fun _ hu _ g =>
    Iterations.Verification.through d.H (sub hu g) padR.1 (restrict hu g)⟩

end Union

section Advance
open private Mixing.Context Mixing.Context.mk Mixing.Context.decide from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Mixing
open private checkFacts from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
local notation "up5" x:max => some (up4 x)
local notation "up6" x:max => some (up5 x)
local notation "v4" => some v3
local notation "v5" => some v4

/-- A name for a ground choice, together with the dense simultaneous
decisions retaining the original relation. -/
theorem mixChoices (H : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (pre : isPreorder E P R) (top : greatest E P R o) (ok : Core.Mixing.valid E C P R)
    (law : laws E L) (rel : A → A → Prop)
    {n : ℕ} (φ : ClassRec.Rel n) (params : Fin n → A)
    (real : ∀ a p, instanceRel E φ params a p ↔ rel a p)
    (den : denseAt E P R (fun a => ∃ p, rel a p) q) :
    ∃ y, isName E P y ∧ denseAt E P R (fun v =>
      ∃ a p, E a P ∧ stronger E R v a ∧ rel a p ∧ decides E C L P R o y p v) q := by
  have d : Mixing.Context E C P R := Mixing.Context.mk H ((choiceEquivalences E H).2.2.mpr ac) pre ok
  obtain ⟨B,f,anti,fn,hf,hit⟩ :=
    Mixing.Context.decide d (F := rel) ⟨n,φ,params,real⟩ den
  let ψ : ClassRec.Rel 2 := exist (Core.eval (some (some (some 0))) v2 v0 ⊓
    app L.checkF (fun _ => some (some (some 1))) v0 v1)
  have hψ (a x) : instanceRel E ψ ![f,o] a x ↔
      ∃ p, graphValue E f a p ∧ check E L o p x := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,ψ,existClause,Formula.realize_inf,realEval,
      appReal,Function.comp_def,Option.elim]
    rfl
  obtain ⟨g,⟨gf,gg⟩,_⟩ := exactGraph E H ψ ![f,o] B (by
    intro a ha
    obtain ⟨p,ap,un⟩ := fn.1.2 a ha
    obtain ⟨x,c,v⟩ := (law.2.2.1 o).1 p
    refine ⟨x,(hψ a x).mpr ⟨p,ap,c⟩,?_⟩
    intro y hy
    obtain ⟨b,ab,cy⟩ := (hψ a y).mp hy
    exact v y (un b ab ▸ cy))
  have ass : Core.Mixing.assignment E P R B g := by
    refine ⟨anti,gf,?_⟩
    intro a x ax
    obtain ⟨p,_,c⟩ := (hψ a x).mp ((gg a x).mp ax).2
    exact (law.1 _ _).mp (checkFacts H law P o P top.1 top.1 p x c).1
  obtain ⟨y,ny,_,mix⟩ := (Mixing.ground E H ac C P R pre ok).1 B g ass
  refine ⟨y,ny,?_⟩
  intro s hs sq
  obtain ⟨v,hv,vs,a,ha,va⟩ := hit s hs sq
  obtain ⟨x,ax⟩ := (gf.1.1 a).mp ha
  obtain ⟨p,ap,c⟩ := (hψ a x).mp ((gg a x).mp ax).2
  exact ⟨v,hv,vs,a,p,anti.1 a ha,va,hf a p ap,x,c,
    (ok.2.2 y x).2.1 a v (anti.1 a ha) hv va (mix a x ax)⟩

open private D03.reflects from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.D03_03
open private Mixing.Context.compose from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Mixing
open private TwoStep.Data.ctx from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TwoStep

theorem decisionUnique (d : TwoStep.Data E C P R) (law : laws E L)
    (top : greatest E P R o) {a b v : A} (hv : E v P)
    (da : decides E C L P R o x a v) (db : decides E C L P R o x b v) : a = b := by
  obtain ⟨y,cy,xy⟩ := da
  obtain ⟨z,cz,xz⟩ := db
  exact D03.reflects d law top a b y z v hv cy cz
    (Mixing.Context.compose (TwoStep.Data.ctx d) x y z v hv (d.symEq hv xy) xz)

theorem decisionDown (ok : Core.Mixing.valid E C P R)
    {p a v : A} (ha : E a P) (hv : E v P) (va : stronger E R v a)
    (dec : decides E C L P R o x p a) : decides E C L P R o x p v := by
  obtain ⟨y,cy,e⟩ := dec
  exact ⟨y,cy,(ok.2.2 x y).2.1 a v ha hv va e⟩

/-- Mix the restrictions of the choices to j, apply the earlier-end
assertion and mix again in the larger forcing. This avoids translating
arbitrary names along a complete embedding. -/
theorem liftChoices
    (d : Iterations.Verification.Context E C true a Q S T F)
    (law : laws E L) (si : stage E F i P R B) (top : greatest E P R o)
    {j X Y Z m g : A} (sj : stage E F j X Y Z) (mx : greatest E X Y m)
    (ij : E i j) (ni : E i N) (ih : assertion E C L F N j)
    (masterQ : master E P R N q)
    (rel : A → A → Prop) {n : ℕ} (φ : ClassRec.Rel n) (params : Fin n → A)
    (real : ∀ a t, instanceRel E φ params a t ↔ rel a t)
    (den : denseAt E P R (fun a => ∃ t, rel a t) q)
    (resJ : ∀ t b, graphValue E g t b ↔ E t U ∧ isRestriction E t j b)
    (good : ∀ a t, E a P → rel a t → E t N ∧ E t U ∧
      ∀ b, graphValue E g t b → E b N ∧ E b X ∧
        ∃ c, E c P ∧ isRestriction E b i c ∧ stronger E R a c) :
    ∃ r y, isRestriction E r i q ∧ start E C L N j X Y m U r y ∧
      denseAt E X Y (fun w => ∃ t a v b, E a P ∧ rel a t ∧ isRestriction E w i v ∧
        stronger E R v a ∧ graphValue E g t b ∧ stronger E Y w b ∧
        decides E C L X Y m y t w) r := by
  have pre := (d.good si).1
  have big := (d.good sj).1
  have ok := d.valid P R pre
  have ok' := d.valid X Y big
  let relB := fun a b => ∃ t, rel a t ∧ graphValue E g t b
  let ψ : ClassRec.Rel (n+1) := exist
    (app φ (fun i => some (some (some i.succ))) v2 v0 ⊓
      Core.eval (some (some (some 0))) v0 v1)
  have realB (a b) : instanceRel E ψ (Fin.cons g params) a b ↔ relB a b := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,ψ,existClause,Formula.realize_inf,appReal,
      realEval,Option.elim,Function.comp_def,Fin.cons_succ,Fin.cons_zero]
    exact exists_congr fun t => and_congr_left' (real a t)
  have denB : denseAt E P R (fun a => ∃ b, relB a b) q := by
    intro s hs sq
    obtain ⟨a,ha,l,t,h⟩ := den s hs sq
    obtain ⟨b,tb,_⟩ := existsRestriction E d.H t j
    exact ⟨a,ha,l,b,t,h,(resJ t b).mpr ⟨(good a t ha h).2.1,tb⟩⟩
  obtain ⟨z,nz,dz⟩ := mixChoices d.H d.ac pre top ok law relB ψ _ realB denB
  have startZ : start E C L N i P R o X q z := by
    refine ⟨masterQ,nz,?_⟩
    intro s hs sq
    obtain ⟨v,hv,vs,a,b,ha,va,⟨t,h,tb⟩,dec⟩ := dz s hs sq
    obtain ⟨bn,hb,c,hc,bc,ac⟩ := (good a t ha h).2.2 b tb
    exact ⟨v,hv,vs,b,c,bn,hb,dec,bc,pre.2.2.2 v a c hv ha hc va ac⟩
  obtain ⟨r,mr,rq,dr⟩ := ih i ni (.inl ij) P R B o X Y Z si top sj q z startZ
  obtain ⟨f,l,pr,_,gl,_⟩ := d.project si sj (.inl ij)
  let link := fun w t => ∃ a v b, E a P ∧ rel a t ∧ graphValue E l w v ∧
    stronger E R v a ∧ graphValue E g t b ∧ stronger E Y w b
  let χ : ClassRec.Rel (n+5) := exist (exist (exist
    (Core.mem v2 (up5 0) ⊓ (app φ (fun i => up5 (i.succ.succ.succ.succ.succ)) v2 v3 ⊓
      (Core.eval (up5 1) v4 v1 ⊓ (Core.eval (up5 2) v1 v2 ⊓
      (Core.eval (up5 3) v3 v0 ⊓ Core.eval (up5 4) v4 v0)))))))
  have denseLink : denseAt E X Y (fun w => ∃ t, link w t) r := by
    intro s hs sr
    obtain ⟨w,hw,ws,b,v,bn,hb,wv,dec,wb⟩ := dr s hs sr
    have hv := Iterations.stageRestrict d.H d.sys si sj (.inl ij) hw wv
    have vr := d.restrictLE si sj (.inl ij) hw mr.1 wv rq
      (big.2.2.2 w s r hw hs mr.1 ws sr)
    obtain ⟨v',hv',lv,a,b',ha,va,⟨t,h,tb⟩,dec'⟩ := dz v hv vr
    have dat : TwoStep.Data E C P R := ⟨d.H,d.ac,pre,ok⟩
    have eq := decisionUnique dat law top hv' (decisionDown ok hv hv' lv dec) dec'
    subst b'
    obtain ⟨w',m',le⟩ := pr.lift w v v' ((gl w v).mpr ⟨hw,wv⟩) hv' lv
    have hw' := ((gl w' v').mp m').1
    exact ⟨w',hw',big.2.2.2 w' w s hw' hw hs le ws,t,a,v',b,ha,h,m',va,tb,
      big.2.2.2 w' w b hw' hw hb le wb⟩
  let env : Fin (n+5) → A := Fin.cons P (Fin.cons l (Fin.cons R (Fin.cons g (Fin.cons Y params))))
  have realLink (w t) : instanceRel E χ env w t ↔ link w t := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,χ,existClause,Formula.realize_inf,appReal,
      realEval,memReal,Option.elim,Function.comp_def,env,Fin.cons_succ,Fin.cons_zero]
    exact exists_congr fun a => exists_congr fun v => exists_congr fun b =>
      and_congr_right' (and_congr_left' (real a t))
  obtain ⟨y,ny,dy⟩ := mixChoices d.H d.ac big mx ok' law link χ env realLink denseLink
  have out : denseAt E X Y (fun w => ∃ t a v b, E a P ∧ rel a t ∧ isRestriction E w i v ∧
        stronger E R v a ∧ graphValue E g t b ∧ stronger E Y w b ∧
        decides E C L X Y m y t w) r := by
    intro s hs sr
    obtain ⟨u,hu,us,w,t,hw,uw,⟨a,v,b,ha,h,wv,va,tb,wb⟩,dec⟩ := dy s hs sr
    obtain ⟨v',uv⟩ := (pr.res.1.1 u).mp hu
    have va' := pre.2.2.2 v' v a ((pr.onto v').mpr ⟨u,uv⟩) ((pr.onto v).mpr ⟨w,wv⟩)
      ha (pr.mono u w v' v uv wv uw) va
    have hb := ((good a t ha h).2.2 b tb).2.1
    exact ⟨u,hu,us,t,a,v',b,ha,h,((gl u v').mp uv).2,va',tb,big.2.2.2 u w b hu hw hb uw wb,dec⟩
  refine ⟨r,y,rq,⟨mr,ny,?_⟩,out⟩
  intro s hs sr
  obtain ⟨w,hw,ws,t,a,v,b,ha,h,_,_,tb,wb,dec⟩ := out s hs sr
  exact ⟨w,hw,ws,t,b,(good a t ha h).1,(good a t ha h).2.1,dec,((resJ t b).mp tb).2,wb⟩

/- A single dense demand at the current prefix. The reflected test
hypothesis is separated from the order and mixing arguments. -/
set_option maxHeartbeats 1200000 in
theorem advance
    (d : Iterations.Verification.Context E C true a Q S T F)
    (law : laws E L) (si : stage E F i P R B) (top : greatest E P R o)
    {j X Y Z m : A} (sj : stage E F j X Y Z) (mx : greatest E X Y m)
    (ij : E i j) (ni : E i N) (ih : assertion E C L F N j)
    (st : stage E F δ U V D) (idelta : E i δ) (jdelta : E j δ)
    (closed : ∀ t b, E t N → E t U → isRestriction E t j b → E b N)
    {W : A} (den : dense E U V W)
    (reflection : ∀ g, (∀ u b, graphValue E g u b ↔ E u U ∧ isRestriction E u i b) →
      ∀ u b, E u N → E u U → graphValue E g u b →
      ∃ Z, (∀ s, E s Z ↔ E s P ∧ projectedTest E P R V g W u b s) ∧ E Z N ∧
        ∀ s, E s N → E s Z → compatible E P R s b →
          ∃ t c, E t N ∧ E t W ∧ stronger E V t u ∧ graphValue E g t c ∧ stronger E R s c)
    (h : start E C L N i P R o U q x) :
    ∃ r y, isRestriction E r i q ∧ start E C L N j X Y m U r y ∧
      denseAt E X Y (fun w => ∃ u t v b, E u N ∧ E u U ∧ E t N ∧ E t W ∧
        stronger E V t u ∧ isRestriction E w i v ∧ isRestriction E t j b ∧
        stronger E Y w b ∧ decides E C L P R o x u v ∧ decides E C L X Y m y t w) r := by
  obtain ⟨f,g,pr,_,gr,_⟩ := d.project si st (.inl idelta)
  obtain ⟨_,k,_,_,kr,_⟩ := d.project sj st (.inl jdelta)
  have reflected := reflection g gr
  have pre := (d.good si).1
  have big := (d.good st).1
  have ok := d.valid P R pre
  let rel := fun a t => E t N ∧ E t W ∧ ∃ u b z, E u N ∧ E u U ∧ stronger E V t u ∧
    graphValue E g t b ∧ stronger E R a b ∧ check E L o u z ∧ test E C.equal P R x z a
  let φ : ClassRec.Rel 9 :=
    Core.mem v0 (some (some 0)) ⊓ (Core.mem v0 (some (some 1)) ⊓
      exist (exist (exist (Core.mem v2 (up5 0) ⊓ (Core.mem v2 (up5 2) ⊓
        (Core.eval (up5 3) v3 v2 ⊓ (Core.eval (up5 4) v3 v1 ⊓
        (Core.eval (up5 5) v4 v1 ⊓ (app L.checkF (fun _ => up5 6) v2 v0 ⊓
          useT C.equal (up5 7) (up5 5) (up5 8) v0 v4)))))))))
  let params := ![N,W,U,V,g,R,o,P,x]
  have real (a t) : instanceRel E φ params a t ↔ rel a t := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,φ,existClause,Formula.realize_inf,memReal,
      realEval,appReal,useReal,Function.comp_def,Option.elim]
    rfl
  have denseRel : denseAt E P R (fun a => ∃ t, rel a t) q := by
    intro s hs sq
    obtain ⟨v,hv,vs,u,b,un,hu,⟨z,cz,eq⟩,ub,vb⟩ := h.2.2 s hs sq
    have m := (gr u b).mpr ⟨hu,ub⟩
    obtain ⟨Z,hZ,zn,wit⟩ := reflected u b un hu m
    obtain ⟨a,ha,av,t,c,tn,tw,tu,tc,al⟩ := projectedChoice pre big pr den hu m hZ zn wit
      h.1 hv (pre.2.2.2 v s q hv hs h.1.1 vs sq) vb
    exact ⟨a,ha,pre.2.2.2 a v s ha hv hs av vs,t,tn,tw,u,c,z,un,hu,tu,tc,al,cz,
      (ok.2.2 x z).2.1 v a hv ha av eq⟩
  have good : ∀ a t, E a P → rel a t → E t N ∧ E t U ∧
      ∀ b, graphValue E k t b → E b N ∧ E b X ∧
        ∃ c, E c P ∧ isRestriction E b i c ∧ stronger E R a c := by
    rintro a t _ ⟨tn,tw,u,c,z,_,_,_,tc,ac,_⟩
    have ht := den.1 t tw
    refine ⟨tn,ht,?_⟩
    intro b kb
    have tb := ((kr t b).mp kb).2
    have rest := Iterations.Verification.nested d.H ((d.ordinal sj).1 i ij) tb ((gr t c).mp tc).2
    exact ⟨closed t b tn ht tb,Iterations.stageRestrict d.H d.sys sj st (.inl jdelta) ht tb,
      c,(pr.onto c).mpr ⟨t,tc⟩,rest,ac⟩
  obtain ⟨r,y,rq,sy,dy⟩ := liftChoices d law si top sj mx ij ni ih h.1 rel φ params real denseRel kr good
  refine ⟨r,y,rq,sy,?_⟩
  intro s hs sr
  obtain ⟨w,hw,ws,t,a,v,b,ha,⟨tn,tw,u,c,z,un,hu,tu,_,_,cz,eq⟩,wv,va,tb,wb,dec⟩ := dy s hs sr
  have hv := Iterations.stageRestrict d.H d.sys si sj (.inl ij) hw wv
  exact ⟨w,hw,ws,u,t,v,b,un,hu,tn,tw,tu,wv,((kr t b).mp tb).2,wb,
    ⟨z,cz,(ok.2.2 x z).2.1 a v ha hv va eq⟩,dec⟩

end Advance

/-- Lift a dense family of prefix decisions to the final order. -/
theorem liftDense
    (d : Iterations.Verification.Context E C true a Q S T F)
    (si : stage E F i P R B) (st : stage E F δ U V D) (idelta : E i δ)
    (hr : E r U) (rq : isRestriction E r i q)
    {testD : A → Prop} (den : denseAt E P R testD q) :
    denseAt E U V (fun t => ∃ v, isRestriction E t i v ∧ testD v) r := by
  obtain ⟨_,g,pr,_,gr,_⟩ := d.project si st (.inl idelta)
  intro s hs sr
  obtain ⟨u,su⟩ := (pr.res.1.1 s).mp hs
  have uq := pr.mono s r u q su ((gr r q).mpr ⟨hr,rq⟩) sr
  obtain ⟨v,hv,vu,h⟩ := den u ((pr.onto u).mpr ⟨s,su⟩) uq
  obtain ⟨t,tv,ts⟩ := pr.lift s u v su hv vu
  exact ⟨t,((gr t v).mp tv).1,ts,v,((gr t v).mp tv).2,h⟩

/-- Every decision of x persists as an upper bound for later choices.
The statement is made on the whole cone of the current exact prefix. -/
def descends (E : A → A → Prop) (C : Atomic.Codes) (L : Names.Codes)
    (U V i P R o x j X Y m y q' : A) :=
  ∀ t v p, E t U → isRestriction E t i v → decides E C L P R o x p v →
    ∀ w b, E w U → stronger E V w t → isRestriction E w j b → stronger E Y b q' →
      ∃ z u c e, E z U ∧ stronger E V z w ∧ E u U ∧ stronger E V u p ∧
        isRestriction E z j c ∧ isRestriction E u j e ∧ stronger E Y c e ∧
        decides E C L X Y m y u c

variable {j X Y Z m y q' : A}

theorem consecutive
    (d : Iterations.Verification.Context E C true a Q S T F) (law : laws E L)
    (si : stage E F i P R B) (top : greatest E P R o)
    (sj : stage E F j X Y Z) (st : stage E F δ U V D)
    (ij : E i j) (idelta : E i δ) (jd : E j δ) {W : A} (sub : Omega.incl E W U)
    (step : denseAt E X Y (fun w => ∃ u t v b, E u N ∧ E u U ∧ E t N ∧ E t W ∧
        stronger E V t u ∧ isRestriction E w i v ∧ isRestriction E t j b ∧
        stronger E Y w b ∧ decides E C L P R o x u v ∧ decides E C L X Y m y t w) q') :
    descends E C L U V i P R o x j X Y m y q' := by
  intro t v p ht tv dec w b hw wt wb bq
  obtain ⟨c,hc,cb,u,s,v',e,_,_,_,sw,su,cv,se,ce,du,ds⟩ :=
    step b (Iterations.stageRestrict d.H d.sys sj st (.inl jd) hw wb) bq
  obtain ⟨_,g,pr,_,gr,_⟩ := d.project sj st (.inl jd)
  obtain ⟨z,zc,zw⟩ := pr.lift w b c ((gr w b).mpr ⟨hw,wb⟩) hc cb
  obtain ⟨hz,rz⟩ := (gr z c).mp zc
  have zv := Iterations.Verification.through d.H ((d.ordinal sj).1 i ij) rz cv
  have pre := (d.good si).1
  have dat : TwoStep.Data E C P R := ⟨d.H,d.ac,pre,d.valid P R pre⟩
  have zt := (d.good st).1.2.2.2 z w t hz hw ht zw wt
  have hv' := Iterations.stageRestrict d.H d.sys si sj (.inl ij) hc cv
  have dp := decisionDown dat.V (Iterations.stageRestrict d.H d.sys si st (.inl idelta) ht tv)
    hv' (d.restrictLE si st (.inl idelta) hz ht zv tv zt) dec
  have eq := decisionUnique dat law top hv' du dp
  subst u
  exact ⟨z,s,c,e,hz,zw,sub s sw,su,rz,se,ce,ds⟩

theorem descendsTrans
    (d : Iterations.Verification.Context E C true a Q S T F)
    (sj : stage E F j X Y Z) (st : stage E F δ U V D)
    {k A' B' D' l z q'' : A} (sk : stage E F k A' B' D')
    (jk : E j k) (kd : E k δ) (qq : isRestriction E q'' j q') (hq : E q'' A')
    (left : descends E C L U V i P R o x j X Y m y q')
    (right : descends E C L U V j X Y m y k A' B' l z q'') :
    descends E C L U V i P R o x k A' B' l z q'' := by
  intro t v p ht tv dec w b hw wt wb bq
  obtain ⟨b',bb,_⟩ := existsRestriction E d.H b j
  have wj := Iterations.Verification.through d.H ((d.ordinal sk).1 j jk) wb bb
  have hb := Iterations.stageRestrict d.H d.sys sk st (.inl kd) hw wb
  have le := d.restrictLE sj sk (.inl jk) hb hq bb qq bq
  obtain ⟨u,s,c,e,hu,uw,hs,sp,uc,_,_,ds⟩ := left t v p ht tv dec w b' hw wt wj le
  obtain ⟨a',ua,_⟩ := existsRestriction E d.H u k
  have ha := Iterations.stageRestrict d.H d.sys sk st (.inl kd) hu ua
  have aq := (d.good sk).1.2.2.2 a' b q'' ha hb hq
    (d.restrictLE sk st (.inl kd) hu hw ua wb uw) bq
  have pre := (d.good st).1
  obtain ⟨r',s',c',e',hr,ru,hs',ss',rc,se,ce,ds'⟩ :=
    right u c s hu uc ds u a' hu (pre.2.2.1 u hu) ua aq
  have hp : E p U := by
    obtain ⟨b,hb',k⟩ := sp
    obtain ⟨i,_,j,hj,k'⟩ := pre.2.1 b hb'
    obtain ⟨rfl,rfl⟩ := (pairEquality E d.H _ _ _ _ _ _ k k').mp rfl
    exact hj
  exact ⟨r',s',c',e',hr,pre.2.2.2 r' u w hr hu hw ru uw,hs',
    pre.2.2.2 s' s p hs' hs hp ss' sp,rc,se,ce,ds'⟩

/-- Only cofinality in N ∩ δ is required. -/
theorem cofinalTracks
    (d : Iterations.Verification.Context E C true a Q S T F)
    (st : stage E F δ U V D) (hr : E r U)
    (later : ∀ k, E k N → E k δ → ∃ j X Y Z m y q', E k j ∧ E j δ ∧
      stage E F j X Y Z ∧ isRestriction E r j q' ∧
      descends E C L U V i P R o x j X Y m y q')
    {t v p : A} (ht : E t U) (tr : stronger E V t r) (tv : isRestriction E t i v)
    (dec : decides E C L P R o x p v) : tracks E F N δ U V p t := by
  intro k kn kd w hw wt
  obtain ⟨j,X,Y,Z,m,y,q',kj,jd,sj,rq,h⟩ := later k kn kd
  obtain ⟨b,wb,_⟩ := existsRestriction E d.H w j
  have wr := (d.good st).1.2.2.2 w t r hw ht hr wt tr
  have bq := d.restrictLE sj st (.inl jd) hw hr wb rq wr
  obtain ⟨z,u,c,e,hz,zw,hu,up,zc,ue,ce,_⟩ := h t v p ht tv dec w b hw wt wb bq
  exact ⟨j,X,Y,Z,z,u,c,e,kj,.inl jd,sj,hz,zw,hu,up,zc,ue,ce⟩


/-- A node of the construction and the requirements it has met. -/
structure Node (A : Type w) where
  idx : A
  carrier : A
  order : A
  reps : A
  one : A
  cond : A
  name : A

namespace Node
variable (E : A → A → Prop) (C : Atomic.Codes) (L : Names.Codes)
  (F N δ U V : A)

def valid (b : Node A) :=
  E b.idx δ ∧ E b.idx N ∧ stage E F b.idx b.carrier b.order b.reps ∧
    greatest E b.carrier b.order b.one ∧
    start E C L N b.idx b.carrier b.order b.one U b.cond b.name

def precedes (b c : Node A) :=
  E b.idx c.idx ∧ isRestriction E c.cond b.idx b.cond ∧
    descends E C L U V b.idx b.carrier b.order b.one b.name
      c.idx c.carrier c.order c.one c.name c.cond

def meets (b : Node A) (W : A) :=
  denseAt E b.carrier b.order (fun v => ∃ p, E p N ∧ E p W ∧
    decides E C L b.carrier b.order b.one b.name p v) b.cond
end Node

/-- The sequence can be indexed by the internal natural numbers. The
external predicate on nodes only exposes the invariants needed for fusion.
The range of the prefixes must be a countable *ground set*. -/
theorem closeChain
    (mem : Specs.JointFoundations.FND02.IterationMembership.ground_type.{w})
    (d : Iterations.Verification.Context E C true a Q S T F)
    (st : stage E F δ U V D)
    (sub : ∀ p, E p N → E p U → ∀ k, support E T p k → E k N)
    (nodes : Node A → Prop)
    (valid : ∀ b, nodes b → Node.valid E C L F N δ U b)
    (linear : ∀ b c, nodes b → nodes c → b = c ∨
      Node.precedes E C L U V b c ∨ Node.precedes E C L U V c b)
    (cof : ∀ b, nodes b → ∀ k, E k N → E k δ →
      ∃ c, nodes c ∧ E k c.idx ∧ Node.precedes E C L U V b c)
    (demands : ∀ W, E W N → openTest E U V W → ∃ b, nodes b ∧ Node.meets E C L N b W)
    {σ P' R' B' Y' : A} (ss : stage E F σ P' R' B')
    (sd : E σ δ ∨ σ = δ) (sup : ∀ k, E k σ ↔ ∃ b, nodes b ∧ E k b.idx)
    (cnt : atMostCountable E Y') (range : ∀ u, E u Y' ↔ ∃ b, nodes b ∧ b.cond = u)
    (first : nodes ⟨i,P,R,B,o,q,x⟩) :
    ∃ r, finish E C L N i P R o U V q x r := by
  have fn (b) (hb : nodes b) : graphOn E b.cond b.idx :=
    d.fn (valid b hb).2.2.1 (valid b hb).2.2.2.2.1.1
  have parts : ∀ u, E u Y' → ∃ j X Z W, setIncl E j σ ∧ stage E F j X Z W ∧ E u X := by
    intro u hu
    obtain ⟨b,hb,rfl⟩ := (range u).mp hu
    exact ⟨_,_,_,_,fun k hk => (sup k).mpr ⟨b,hb,hk⟩,(valid b hb).2.2.1,
      (valid b hb).2.2.2.2.1.1⟩
  have cover : ∀ k, E k σ → ∃ u, E u Y' ∧ ∃ x, graphValue E u k x := by
    intro k hk
    obtain ⟨b,hb,kb⟩ := (sup k).mp hk
    exact ⟨b.cond,(range _).mpr ⟨b,hb,rfl⟩,((fn b hb).1.1 k).mp kb⟩
  have coh : ∀ u, E u Y' → ∀ v, E v Y' → ∀ k x y,
      graphValue E u k x → graphValue E v k y → x = y := by
    intro u hu v hv k x y ux vy
    obtain ⟨b,hb,rfl⟩ := (range u).mp hu
    obtain ⟨c,hc,rfl⟩ := (range v).mp hv
    have one (b) (hb : nodes b) {x y} (h : graphValue E b.cond k x)
        (g : graphValue E b.cond k y) :=
      ((fn b hb).1.2 k (((fn b hb).1.1 k).mpr ⟨x,h⟩)).unique h g
    rcases linear b c hb hc with rfl|bc|cb
    · exact one _ hb ux vy
    · exact one c hc ((Iterations.Verification.subValue d.H bc.2.1).mp ux).2 vy
    exact one b hb ux ((Iterations.Verification.subValue d.H cb.2.1).mp vy).2
  obtain ⟨_,r,_,_,hr,_,pref⟩ := paddedUnion d st ss sd cnt parts cover coh
  have exactAt (b) (hb : nodes b) := pref b.cond ((range _).mpr ⟨b,hb,rfl⟩) _ (fn b hb)
  have tracked (b) (hb : nodes b) {t v p} (ht : E t U) (tr : stronger E V t r)
      (tv : isRestriction E t b.idx v)
      (dec : decides E C L b.carrier b.order b.one b.name p v) : tracks E F N δ U V p t := by
    refine cofinalTracks d st hr ?_ ht tr tv dec
    intro k kn kd
    obtain ⟨c,hc,kc,bc⟩ := cof b hb k kn kd
    exact ⟨_,_,_,_,_,_,_,kc,(valid c hc).1,(valid c hc).2.2.1,exactAt c hc,bc.2.2⟩
  obtain ⟨idelta,_,si,_,_,_,den⟩ := valid _ first
  have rq := exactAt _ first
  refine ⟨r,fusionConclusion mem d st si (.inl idelta) hr rq sub ?_ ?_⟩
  · intro s hs sr
    obtain ⟨t,ht,ts,v,tv,p,b,pn,hp,dec,_,_⟩ := liftDense d si st idelta hr rq den s hs sr
    exact ⟨t,ht,ts,p,v,pn,hp,tv,dec,tracked _ first ht
      ((d.good st).1.2.2.2 t s r ht hs hr ts sr) tv dec⟩
  intro W wn op s hs sr
  obtain ⟨b,hb,met⟩ := demands W wn op
  obtain ⟨t,ht,ts,v,tv,p,pn,pw,dec⟩ :=
    liftDense d (valid b hb).2.2.1 st (valid b hb).1 hr (exactAt b hb) met s hs sr
  exact ⟨t,ht,ts,p,pn,pw,tracked b hb ht ((d.good st).1.2.2.2 t s r ht hs hr ts sr) tv dec⟩


namespace Elementary
open HProof MasterProof Codes Codes.Grid Core.Truth Core.Omega
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realRestr from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
variable {k ω H : A} {α : Type}
local notation "J" => ed E H
local notation "M" => Part E H
local notation "s2" x:max => some (some x)
local notation "s3" x:max => some (some (some x))
set_option maxHeartbeats 1000000

theorem levelModel (z : modelsZF E) (ac : satisfies E choiceAx default)
    (c : Core.MasterLimit.Context E C a Q S T F N δ) :
    ∃ k ω H, Data E k ω ∧ (∀ x, E x H ↔ good E k x) ∧ incl E N H ∧
      ∃ _ : Nonempty (Part E H), Reflects E N H := by
  obtain ⟨K,o,t,ho,ot,reg,_,_,_,h,f,g,hh,nf,hg,el⟩ := c.model
  obtain ⟨inf,cf⟩ := (cofinalRealize E ![t] 0 0).2.2.mp reg
  have d : Data E t o := ⟨z,ac,((sizeRealize E ![t] 0 0).2.2.2.mp inf).1,ho,ot,cf⟩
  obtain ⟨l,lh⟩ := level d
  have e : h = l := (levelReal d lh ![t,h] 0 1 rfl).mp hh
  subst h
  let ne : Nonempty (Part E l) := ⟨⟨o,omegaH d lh⟩⟩
  obtain ⟨up,rf⟩ := reflectModel z ho K f g nf hg el
  exact ⟨t,o,l,d,lh,up,ne,rf⟩

variable (d : Data E k ω) (lh : ∀ x, E x H ↔ good E k x)
include d lh

theorem restrictAbs (p i b : M) :
    isRestriction J p i b ↔ isRestriction E p.val i.val b.val := by
  simp only [isRestriction,pairIff d lh]
  constructor
  · intro h z
    constructor
    · intro hz
      obtain ⟨zp,x,hx,y,hy⟩ := (h ⟨z,tr d lh _ b.property _ hz⟩).mp hz
      exact ⟨zp,x.val,hx,y.val,hy⟩
    rintro ⟨zp,x,hx,y,hy⟩
    have zh := tr d lh _ p.property _ zp
    exact (h ⟨z,zh⟩).mpr ⟨zp,⟨x,tr d lh _ i.property _ hx⟩,hx,
      ⟨y,(components d lh zh hy).2⟩,hy⟩
  intro h z
  constructor
  · intro hz
    obtain ⟨zp,x,hx,y,hy⟩ := (h z.val).mp hz
    exact ⟨zp,⟨x,tr d lh _ i.property _ hx⟩,hx,⟨y,(components d lh z.property hy).2⟩,hy⟩
  rintro ⟨zp,x,hx,y,hy⟩
  exact (h z.val).mpr ⟨zp,x.val,hx,y.val,hy⟩

variable [Nonempty (Part E H)]
theorem satRestr (v : α → M) (p i b : α) :
    satisfies J (Core.restriction p i b) v ↔ isRestriction E (v p).val (v i).val (v b).val :=
  (realRestr (E := J) p i b v).trans (restrictAbs d lh ..)

omit [Nonempty (Part E H)] in
theorem exactAbs (b : M) (pred : A → Prop) (small : ∀ x, pred x → E x H) :
    (∀ x : M, J x b ↔ pred x.val) ↔ ∀ x, E x b.val ↔ pred x := by
  refine ⟨fun h x => ⟨fun hx => (h ⟨x,tr d lh _ b.property _ hx⟩).mp hx,
    fun hx => (h ⟨x,small x hx⟩).mpr hx⟩,fun h x => h x.val⟩

variable (up : incl E N H) (rf : Reflects E N H)
include up rf
theorem restrictIn {p b : A} (pn : E p N) (ni : E i N) (pb : isRestriction E p i b) :
    E b N := by
  have bh := subH d lh (up _ pn) (B := b) fun z hz => ((pb z).mp hz).1
  obtain ⟨x,xn,hx⟩ := witness up rf ![p,i]
    (Fin.cases pn (Fin.cases ni (fun j => j.elim0)))
    (Core.restriction (some 0) (some 1) v0) (isRestriction E p i)
    (fun _ => satRestr d lh ..) bh pb
  exact (existsRestriction E d.z p i).unique hx pb ▸ xn

theorem supportIn {p : A} (tn : E T N) (pn : E p N) (hp : Core.Iterations.small E true T p) :
    ∀ j, support E T p j → E j N := by
  obtain ⟨X,o,n,f,hX,ho,hn,hf,ran,inj⟩ := hp
  change n = o at hn
  subst n
  have sh (j) (h : support E T p j) : E j H := by
    obtain ⟨x,hx,_⟩ := h
    exact (values d lh (up _ pn) hx).1
  have xh : E X H := by
    refine close d lh ?_ (fun j hj => sh j ((hX j).mp hj))
    have e : o = ω := extSet d.z fun j => ⟨ho.2 _ d.ho.1 j,d.ho.2 _ ho.1 j⟩
    subst o
    exact HProof.down d ⟨f,hf,ran,inj⟩ (sm d lh (omegaH d lh))
  let φ : Form (Option (Fin 2)) := Core.univ ((mem v0 v1).iff
    (exist (Core.eval (s3 0) v1 v0 ⊓ (Core.eval (s3 1) v1 v0).not)))
  obtain ⟨Y,yn,hy⟩ : ∃ Y, E Y N ∧ ∀ j, E j Y ↔ support E T p j := by
    refine witness up rf ![p,T] (Fin.cases pn (Fin.cases tn (fun j => j.elim0))) φ _ ?_ xh hX
    intro b
    simp only [φ,sat_all,sat_iff,memClause,sat_ex,sat_inf,sat_eval,sat_not,Option.elim,valueIff d lh]
    rw [← exactAbs d lh b _ sh]
    refine forall_congr' fun j => iff_congr Iff.rfl ?_
    constructor
    · rintro ⟨x,g,h⟩
      exact ⟨x.val,g,h⟩
    rintro ⟨x,g,h⟩
    exact ⟨⟨x,(values d lh (up _ pn) g).2⟩,g,h⟩
  have e : Y = X := extSet d.z fun j => (hy j).trans (hX j).symm
  subst Y
  exact fun j hj => countableIn d lh up rf yn ⟨o,ho,f,hf,ran,inj⟩ j ((hX j).mpr hj)

theorem pairInN {b x y : A} (bn : E b N) (p : kuratowski E x y b) : E x N ∧ E y N := by
  obtain ⟨xh,yh⟩ := components d lh (up _ bn) p
  have hv : ∀ j, E (![b] j) N := Fin.cases bn (fun j => j.elim0)
  constructor
  · obtain ⟨u,un,v,t⟩ := witness up rf ![b] hv
      (exist (Core.pair v1 v0 (s2 0))) (fun u => ∃ v, kuratowski E u v b) (by
        intro u
        simp only [sat_ex,sat_pair,Option.elim,pairIff d lh]
        exact ⟨fun ⟨v,h⟩ => ⟨v.val,h⟩,fun ⟨v,h⟩ => ⟨⟨v,(components d lh (up _ bn) h).2⟩,h⟩⟩)
      xh ⟨y,p⟩
    exact ((pairEquality E d.z _ _ _ _ _ _ t p).mp rfl).1 ▸ un
  obtain ⟨v,vn,u,t⟩ := witness up rf ![b] hv
    (exist (Core.pair v0 v1 (s2 0))) (fun v => ∃ u, kuratowski E u v b) (by
      intro v
      simp only [sat_ex,sat_pair,Option.elim,pairIff d lh]
      exact ⟨fun ⟨u,h⟩ => ⟨u.val,h⟩,fun ⟨u,h⟩ => ⟨⟨u,(components d lh (up _ bn) h).1⟩,h⟩⟩)
    yh ⟨x,p⟩
  exact ((pairEquality E d.z _ _ _ _ _ _ t p).mp rfl).2 ▸ vn

theorem stageIn (sys : System E C true a Q S T F) (fn : E F N) (ni : E i N)
    (st : stage E F i P R B) : E P N ∧ E R N := by
  obtain ⟨_,_,g⟩ := sys.dom
  obtain ⟨z,b,hz,p,t⟩ := st
  obtain ⟨u,un,hu⟩ := witness up rf ![F,i] (Fin.cases fn (Fin.cases ni (fun j => j.elim0)))
    (Core.eval (some 0) (some 1) v0) (graphValue E F i)
    (fun _ => (sat_eval ..).trans (valueIff d lh ..)) (values d lh (up _ fn) hz).2 hz
  have e := (g.1.2 i ((g.1.1 i).mpr ⟨z,hz⟩)).unique hu hz
  subst u
  exact pairInN d lh up rf (pairInN d lh up rf un t).1 p

def candidateF (r v i w u s t : α) : Form α :=
  mem t w ⊓ (Core.eval v t u ⊓ exist (Core.restriction (some t) (some i) v0 ⊓
    Core.eval (some r) (some s) v0))

def candidate (E : A → A → Prop) (r v i w u s t : A) :=
  E t w ∧ stronger E v t u ∧ ∃ b, isRestriction E t i b ∧ stronger E r s b

omit up rf in
theorem candAbs (v : α → M) (r l i w u s t : α) :
    satisfies J (candidateF r l i w u s t) v ↔
      candidate E (v r).val (v l).val (v i).val (v w).val (v u).val (v s).val (v t).val := by
  simp only [candidateF,sat_inf,memClause,sat_eval,valueIff d lh,sat_ex,satRestr d lh,Option.elim]
  constructor
  · rintro ⟨tw,tu,b,tb,sb⟩
    exact ⟨tw,tu,b.val,tb,sb⟩
  rintro ⟨tw,tu,b,tb,sb⟩
  exact ⟨tw,tu,⟨b,(values d lh (v r).property sb).2⟩,tb,sb⟩

def projF (p r v i w u b s : α) : Form α :=
  (compF p r s b).not ⊔ exist (candidateF (some r) (some v) (some i) (some w)
    (some u) (some s) v0)

def proj (E : A → A → Prop) (p r v i w u b s : A) :=
  incompatible E p r s b ∨ ∃ t, candidate E r v i w u s t

omit up rf in
theorem projAbs (v : α → M) (p r l i w u b s : α) :
    satisfies J (projF p r l i w u b s) v ↔
      proj E (v p).val (v r).val (v l).val (v i).val (v w).val (v u).val (v b).val (v s).val := by
  have cmp : satisfies J (compF p r s b) v ↔ compatible J (v p) (v r) (v s) (v b) := by
    simp only [compF,sat_bex,sat_inf,sat_eval,Option.elim,compatible,stronger]
  simp only [projF,sat_or,sat_not,cmp,compH d lh,sat_ex,candAbs d lh,Option.elim]
  refine or_congr Iff.rfl ?_
  exact ⟨fun ⟨t,h⟩ => ⟨t.val,h⟩,fun ⟨t,h⟩ => ⟨⟨t,tr d lh _ (v w).property _ h.1⟩,h⟩⟩

theorem reflectTest {W u b g : A} (pn : E P N) (rn : E R N) (vn : E V N) (ni : E i N)
    (wn : E W N) (un : E u N) (bn : E b N) (den : dense E U V W)
    (gr : ∀ t c, graphValue E g t c ↔ E t U ∧ isRestriction E t i c) :
    ∃ Z, (∀ s, E s Z ↔ E s P ∧ projectedTest E P R V g W u b s) ∧ E Z N ∧
      ∀ s, E s N → E s Z → compatible E P R s b →
        ∃ t c, E t N ∧ E t W ∧ stronger E V t u ∧ graphValue E g t c ∧ stronger E R s c := by
  let params := ![P,R,V,i,W,u,b]
  have nv : ∀ j, E (params j) N := Fin.cases pn (Fin.cases rn (Fin.cases vn (Fin.cases ni
    (Fin.cases wn (Fin.cases un (Fin.cases bn (fun j => j.elim0)))))))
  obtain ⟨Z,hZ⟩ := cut d.z P (proj E P R V i W u b)
    (projF (some 0) (some 1) (some 2) (some 3) (some 4) (some 5) (some 6) v0) params (by
      intro s
      simp only [projF,compF,candidateF,sat_or,sat_not,sat_bex,sat_inf,sat_eval,sat_ex,
        memClause,Option.elim]
      have rs {β : Type} (v : β → A) (p i b : β) :
          satisfies E (Core.restriction p i b) v ↔ isRestriction E (v p) (v i) (v b) :=
        realRestr (E := E) p i b v
      simp only [rs]
      rfl)
  have zh := subH d lh (up _ pn) (B := Z) fun s hs => ((hZ s).mp hs).1
  obtain ⟨Y,yn,hy⟩ := witness up rf params nv (Core.univ ((mem v0 v1).iff
    (mem v0 (s2 0) ⊓ projF (s2 0) (s2 1) (s2 2) (s2 3) (s2 4) (s2 5) (s2 6) v0)))
    (fun Y => ∀ s, E s Y ↔ E s P ∧ proj E P R V i W u b s) (by
      intro Y
      simp only [sat_all,sat_iff,sat_inf,memClause,projAbs d lh,Option.elim]
      exact exactAbs d lh Y (fun s => E s P ∧ proj E P R V i W u b s) (fun s h => tr d lh _ (up _ pn) _ h.1)) zh hZ
  refine ⟨Y,?_,yn,?_⟩
  · intro s
    rw [hy]
    refine and_congr Iff.rfl (or_congr Iff.rfl ?_)
    constructor
    · rintro ⟨t,tw,tu,c,tc,sc⟩
      exact ⟨t,c,tw,tu,(gr t c).mpr ⟨den.1 t tw,tc⟩,sc⟩
    rintro ⟨t,c,tw,tu,tc,sc⟩
    exact ⟨t,tw,tu,c,((gr t c).mp tc).2,sc⟩
  intro s sn sy cp
  obtain ⟨t,ht⟩ := ((hy s).mp sy).2.resolve_left (fun h => h cp)
  obtain ⟨x,xn,xw,xu,c,xc,sc⟩ := witness up rf ![R,V,i,W,u,s]
    (Fin.cases rn (Fin.cases vn (Fin.cases ni (Fin.cases wn (Fin.cases un
      (Fin.cases sn (fun j => j.elim0)))))))
    (candidateF (some 0) (some 1) (some 2) (some 3) (some 4) (some 5) v0)
    (candidate E R V i W u s) (fun _ => candAbs d lh ..) (tr d lh _ (up _ wn) _ ht.1) ht
  exact ⟨x,c,xn,xw,xu,(gr x c).mpr ⟨den.1 x xw,xc⟩,sc⟩

end Elementary

namespace Sequence
open Reflection Core.Omega Codes Codes.Grid
open private dcReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_02
open private indBy from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private realizeMember realizeEqual from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder
variable {α : Type}
set_option maxHeartbeats 1200000

theorem sep (z : modelsZF E) (a : A) (p : A → Prop)
    (hp : Reflection.D E (fun s : Unit → A => p (s ()))) :
    ∃ b, ∀ x, E x b ↔ E x a ∧ p x := by
  obtain ⟨n,f,v,h⟩ := Reflection.one (P := p) hp
  exact cut z a p f v h

theorem inductionOn (z : modelsZF E) (ho : leastInductive E o) (p : A → Prop)
    (hp : Reflection.D E (fun s : Unit → A => p (s ())))
    (base : ∀ a, voidSet E a → p a)
    (step : ∀ a b, E a o → nextSet E a b → p a → p b) : ∀ a, E a o → p a := by
  obtain ⟨n,f,v,h⟩ := Reflection.one (P := p) hp
  exact indBy z ho p f v h base step

theorem pairD (x y t : α) : Reflection.D E (fun s => kuratowski E (s x) (s y) (s t)) :=
  ⟨Fin 3,inferInstance,Core.pair 0 1 2,![.inl x,.inl y,.inl t],fun _ => sat_pair ..⟩

/-- Reflect one-step witnesses into a rank level containing the initial state. -/
theorem closedUnder (z : modelsZF E) (p : A → A → Prop) (dp : Def₂ E p) (x : A) :
    ∃ t, E x t ∧ ∀ u, E u t → (∃ y, p u y) → ∃ y, E y t ∧ p u y := by
  obtain ⟨r,q,h⟩ := cumulativeHierarchy.{w}
  have hq := h E z Fin.elim0
  let G := instanceRel E q Fin.elim0
  have tw : Tower E Set.univ G := by
    refine ⟨?_,hq.2.2.1,fun a b s t _ _ ab g h => (hq.2.2.2.1 a s g).2.2.2.2.1 b t h ab,?_,?_⟩
    · intro β u v
      refine ⟨Option (Option (Fin 0)),inferInstance,q,
        fun i => i.elim (.inl v) (fun j => j.elim (.inl u) (Sum.inr ∘ Fin.elim0)),fun s => ?_⟩
      unfold G instanceRel Core.satisfies
      apply iff_of_eq
      congr 1
      funext j
      cases j with
      | none => rfl
      | some j => cases j <;> rfl
    · intro b t lim g y
      have l : OrdinalRec.limitAt E b := by
        let _ := interpret E
        unfold truth at lim
        simp only [Core.nonzeroLimit,Core.ordinalZero,Core.ordinalSucc,Core.empty,Core.successor,
          Core.bex,Formula.realize_inf,Formula.realize_not,existClause,univClause,Formula.realize_iff,
          Formula.realize_sup,realizeMember,realizeEqual,Option.elim] at lim
        exact ⟨lim.1.2,fun ⟨i,hi⟩ => lim.2 ⟨i,(hi i).mpr (.inr rfl),hi⟩⟩
      rw [(hq.2.2.2.1 b t g).2.2.2.1 l]
      exact ⟨fun ⟨a,ab,s,m,n⟩ => ⟨a,s,ab,m,n⟩,fun ⟨a,s,ab,m,n⟩ => ⟨a,ab,s,m,n⟩⟩
    intro y
    obtain ⟨a,s,m,n⟩ := hq.2.2.2.2 y
    exact ⟨fun _ => ⟨a,s,hq.2.1 a s m,m,n⟩,fun _ => trivial⟩
  have dw : ∀ {β : Type} (i : β), Reflection.D E (fun s => s i ∈ (Set.univ : Set A)) :=
    fun i => ((Reflection.D.mem E i i).imp (Reflection.D.mem E i i)).cong (fun _ => iff_of_true id trivial)
  obtain ⟨S,b,hb⟩ := Reflection.witness z tw dw (fun u : Unit → A => p (u ())) (fun f j => dp (f ()) j)
  obtain ⟨a,s,oa,gs,xs⟩ := (tw.cover x).mp trivial
  obtain ⟨η,t,_,oη,lt,gt,cl⟩ := closedStage z tw b oa
  exact ⟨t,tw.mono a η s t oa oη lt gs gt x xs,fun u hu ⟨y,h⟩ =>
    hb t cl (fun _ => u) (fun _ => hu) ⟨y,trivial,h⟩⟩

/-- Internal dependent choice for a definable class relation whose successors can always continue. -/
theorem path (z : modelsZF E) (ac : satisfies E Core.choiceAx default)
    (ho : leastInductive E o) (p : A → A → Prop) (dp : Def₂ E p)
    (x : A) (start : ∃ y, p x y) (more : ∀ a b, p a b → ∃ c, p b c) :
    ∃ f, graphOn E f o ∧ (∃ n, E n o ∧ voidSet E n ∧ graphValue E f n x) ∧
      ∀ n, E n o → ∃ m, E m o ∧ nextSet E n m ∧
        ∃ u v, graphValue E f n u ∧ graphValue E f m v ∧ p u v := by
  obtain ⟨t,xt,cl⟩ := closedUnder z p dp x
  obtain ⟨X,hX⟩ := sep z t (fun u => ∃ v, p u v) (by apply Reflection.D.ex; apply dp)
  have xx := (hX x).mpr ⟨xt,start⟩
  obtain ⟨Y,hY,_⟩ := existsProduct E z X X
  obtain ⟨R,hR⟩ := sep z Y (fun a => ∃ u v, kuratowski E u v a ∧ p u v) (by
    apply Reflection.D.ex
    apply Reflection.D.ex
    exact Reflection.D.and (pairD ..) (dp ..))
  have serial : ∀ u, E u X → ∃ v, E v X ∧ graphValue E R u v := by
    intro u hu
    obtain ⟨ut,h⟩ := (hX u).mp hu
    obtain ⟨v,vt,k⟩ := cl u ut h
    have vx := (hX v).mpr ⟨vt,more u v k⟩
    obtain ⟨b,hb,_⟩ := pairExists E z u v
    exact ⟨v,vx,b,(hR b).mpr ⟨(hY b).mpr ⟨u,hu,v,vx,hb⟩,u,v,hb,k⟩,hb⟩
  obtain ⟨f,hf,h0,h⟩ := dcReal.mp (acImpliesDC E z ac) o ho X R
    ⟨⟨x,xx⟩,fun b hb => (hY b).mp ((hR b).mp hb).1,serial⟩ x xx
  refine ⟨f,hf,h0,?_⟩
  intro n hn
  obtain ⟨m,hm,nm,u,_,v,_,fu,fv,b,br,uv⟩ := h n hn
  obtain ⟨a,c,k,l⟩ := ((hR b).mp br).2
  obtain ⟨rfl,rfl⟩ := (pairEquality E z _ _ _ _ _ _ uv k).mp rfl
  exact ⟨m,hm,nm,u,v,fu,fv,l⟩

open private realRestr from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
theorem restrictD (x y z : α) :
    Reflection.D E (fun s => isRestriction E (s x) (s y) (s z)) :=
  ⟨Fin 3,inferInstance,Core.restriction 0 1 2,![.inl x,.inl y,.inl z],fun _ => realRestr 0 1 2 _⟩

theorem checkD (o x y : α) :
    Reflection.D E (fun s => check E L (s o) (s x) (s y)) := by
  refine ⟨Option (Option (Fin 1)),inferInstance,L.checkF,
    fun i => .inl (i.elim y (fun j => j.elim x (fun _ => o))),fun s => ?_⟩
  unfold check instanceRel satisfies
  apply iff_of_eq
  congr 1
  funext i
  cases i with
  | none => rfl
  | some j => cases j <;> rfl

theorem testD (p r x y v : α) :
    Reflection.D E (fun s => test E C.equal (s p) (s r) (s x) (s y) (s v)) := by
  refine ⟨Fin 5,inferInstance,C.equal,![.inl p,.inl r,.inl x,.inl y,.inl v],fun s => ?_⟩
  unfold test satisfies
  apply iff_of_eq
  congr 1
  funext i
  fin_cases i <;> rfl

theorem iffD {p q : (α → A) → Prop} (h : Reflection.D E p) (k : Reflection.D E q) :
    Reflection.D E (fun s => p s ↔ q s) :=
  ((h.imp k).and (k.imp h)).cong fun _ => iff_iff_implies_and_implies.symm

theorem orD {p q : (α → A) → Prop} (h : Reflection.D E p) (k : Reflection.D E q) :
    Reflection.D E (fun s => p s ∨ q s) :=
  (h.neg.imp k).cong fun _ => by tauto

theorem eqD (x y : α) : Reflection.D E (fun s => s x = s y) :=
  ⟨Fin 2,inferInstance,Core.eq 0 1,![.inl x,.inl y],fun _ => sat_eq ..⟩

theorem nodeEx {r : (α → A) → Node A → Prop}
    (h : Reflection.D E (fun s => ∃ i P R B o q x, r s ⟨i,P,R,B,o,q,x⟩)) :
    Reflection.D E (fun s => ∃ b, r s b) :=
  h.cong fun _ => ⟨fun ⟨i,P,R,B,o,q,x,h⟩ => ⟨⟨i,P,R,B,o,q,x⟩,h⟩,
    fun ⟨_,h⟩ => ⟨_,_,_,_,_,_,_,h⟩⟩

local macro "definable" : tactic => `(tactic|
  repeat' first
    | apply Reflection.D.mem
    | apply graphD
    | apply pairD
    | apply restrictD
    | apply eqD
    | apply checkD
    | apply testD
    | apply Reflection.D.and
    | apply iffD
    | apply orD
    | apply Reflection.D.imp
    | apply Reflection.D.all
    | apply Reflection.D.ex)

theorem validD (F N δ U i P R B o q x : α) :
    Reflection.D E (fun s => Node.valid E C L (s F) (s N) (s δ) (s U)
      ⟨s i,s P,s R,s B,s o,s q,s x⟩) := by
  unfold Node.valid stage greatest start master dense isOpen predenseBelow Omega.incl
    compatible isName denseAt decides
  definable

theorem beforeD (U V i P R B o q x j X Y Z m r y : α) :
    Reflection.D E (fun s => Node.precedes E C L (s U) (s V)
      ⟨s i,s P,s R,s B,s o,s q,s x⟩ ⟨s j,s X,s Y,s Z,s m,s r,s y⟩) := by
  unfold Node.precedes descends decides
  definable

/-- The ground state records an internal clock and the seven fields of a node. -/
def packed (E : A → A → Prop) (z n : A) (b : Node A) :=
  ∃ a c d e f g, kuratowski E n b.idx a ∧ kuratowski E b.carrier b.order c ∧
    kuratowski E b.reps b.one d ∧ kuratowski E b.cond b.name e ∧
    kuratowski E a c f ∧ kuratowski E d e g ∧ kuratowski E f g z

theorem pack (z : modelsZF E) (n : A) (b : Node A) : ∃ x, packed E x n b := by
  obtain ⟨a,ha,_⟩ := pairExists E z n b.idx
  obtain ⟨c,hc,_⟩ := pairExists E z b.carrier b.order
  obtain ⟨d,hd,_⟩ := pairExists E z b.reps b.one
  obtain ⟨e,he,_⟩ := pairExists E z b.cond b.name
  obtain ⟨f,hf,_⟩ := pairExists E z a c
  obtain ⟨g,hg,_⟩ := pairExists E z d e
  obtain ⟨x,hx,_⟩ := pairExists E z f g
  exact ⟨x,_,_,_,_,_,_,ha,hc,hd,he,hf,hg,hx⟩

theorem unique (z : modelsZF E) {n m : A} {b c : Node A}
    (h : packed E x n b) (k : packed E x m c) : n = m ∧ b = c := by
  obtain ⟨a,c₁,d,e,f,g,ha,hc,hd,he,hf,hg,hx⟩ := h
  obtain ⟨a',c',d',e',f',g',ka,kc,kd,ke,kf,kg,kx⟩ := k
  have same {a b c d u : A} (h : kuratowski E a b u) (k : kuratowski E c d u) :=
    (pairEquality E z _ _ _ _ _ _ h k).mp rfl
  obtain ⟨rfl,rfl⟩ := same hx kx
  obtain ⟨rfl,rfl⟩ := same hf kf
  obtain ⟨rfl,rfl⟩ := same hg kg
  cases b
  cases c
  exact ⟨(same ha ka).1, by
    simp only [Node.mk.injEq]
    exact ⟨(same ha ka).2,(same hc kc).1,(same hc kc).2,(same hd kd).1,
      (same hd kd).2,(same he ke).1,(same he ke).2⟩⟩

theorem packedD (x n i P R B o q y : α) :
    Reflection.D E (fun s => packed E (s x) (s n) ⟨s i,s P,s R,s B,s o,s q,s y⟩) := by
  unfold packed
  definable

variable (E C L) in
def request (N δ U V h n : A) (c : Node A) :=
  ∀ k, graphValue E h k n →
    (E k δ → E k c.idx) ∧ (openTest E U V k → Node.meets E C L N c k)

variable (E C L) in
def edge (F N δ U V h ω x y : A) :=
  ∃ n m, ∃ b c : Node A, packed E x n b ∧ packed E y m c ∧
    E n ω ∧ E m ω ∧ nextSet E n m ∧
    Node.valid E C L F N δ U b ∧ Node.valid E C L F N δ U c ∧
    Node.precedes E C L U V b c ∧ request E C L N δ U V h n c

theorem requestD (N δ U V h n i P R B o q x : α) :
    Reflection.D E (fun s => request E C L (s N) (s δ) (s U) (s V) (s h) (s n)
      ⟨s i,s P,s R,s B,s o,s q,s x⟩) := by
  unfold request openTest dense isOpen Omega.incl Node.meets denseAt decides
  definable

set_option maxRecDepth 4000 in
theorem edgeD (F N δ U V h ω : A) : Def₂ E (edge E C L F N δ U V h ω) := by
  intro β x y
  have base (f n d u v h w a b : Fin 9) :
      Reflection.D E (fun s => edge E C L (s f) (s n) (s d) (s u) (s v) (s h) (s w) (s a) (s b)) := by
    unfold edge
    apply Reflection.D.ex
    apply Reflection.D.ex
    apply nodeEx
    iterate 7 apply Reflection.D.ex
    apply nodeEx
    iterate 7 apply Reflection.D.ex
    unfold nextSet
    repeat' first
      | apply packedD
      | apply validD
      | apply beforeD
      | apply requestD
      | apply Reflection.D.and
      | apply Reflection.D.mem
      | apply Reflection.D.all
      | apply iffD
      | apply orD
      | apply eqD
  exact (base 0 1 2 3 4 5 6 7 8).sub (β := β)
    ![.inr F,.inr N,.inr δ,.inr U,.inr V,.inr h,.inr ω,.inl x,.inl y]

def readNode (E : A → A → Prop) (f n : A) (b : Node A) :=
  ∃ x, graphValue E f n x ∧ packed E x n b

theorem readD (f n i P R B o q x : α) :
    Reflection.D E (fun s => readNode E (s f) (s n) ⟨s i,s P,s R,s B,s o,s q,s x⟩) := by
  unfold readNode
  apply Reflection.D.ex
  apply Reflection.D.and
  · apply graphD
  apply packedD

theorem existsReadD (f : A) :
    Reflection.D E (fun s : Unit → A => ∃ b, readNode E f (s ()) b) := by
  have h : Reflection.D E (fun s : Bool → A => ∃ b, readNode E (s true) (s false) b) := by
    apply nodeEx
    iterate 7 apply Reflection.D.ex
    apply readD
  exact h.sub (β := Unit) (fun i => if i then .inr f else .inl ())

theorem laterD (f n U V : A) (b : Node A) :
    Reflection.D E (fun s : Unit → A => E n (s ()) →
      ∃ c, readNode E f (s ()) c ∧ Node.precedes E C L U V b c) := by
  have h (f n U V i P R B o q x m : Fin 12) :
      Reflection.D E (fun s => E (s n) (s m) → ∃ c, readNode E (s f) (s m) c ∧
        Node.precedes E C L (s U) (s V) ⟨s i,s P,s R,s B,s o,s q,s x⟩ c) := by
    apply Reflection.D.imp
    · apply Reflection.D.mem
    apply nodeEx
    iterate 7 apply Reflection.D.ex
    apply Reflection.D.and
    · apply readD
    apply beforeD
  exact (h 0 1 2 3 4 5 6 7 8 9 10 11).sub (β := Unit)
    ![.inr f,.inr n,.inr U,.inr V,.inr b.idx,.inr b.carrier,.inr b.order,.inr b.reps,
      .inr b.one,.inr b.cond,.inr b.name,.inl ()]

theorem condD (f : A) :
    Def₂ E (fun n q => ∃ b, readNode E f n b ∧ b.cond = q) := by
  intro β i j
  have h (f n q : Fin 3) :
      Reflection.D E (fun s => ∃ b, readNode E (s f) (s n) b ∧ b.cond = s q) := by
    apply nodeEx
    iterate 7 apply Reflection.D.ex
    apply Reflection.D.and
    · apply readD
    apply eqD
  exact (h 0 1 2).sub (β := β) ![.inr f,.inl i,.inl j]

open private Mixing.Context Mixing.Context.mk Mixing.Context.select from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Mixing
theorem smallImage (z : modelsZF E) (ac : satisfies E Core.choiceAx default)
    (pre : isPreorder E U V) (ok : Core.Mixing.valid E C U V)
    (ho : leastInductive E o) (p : A → A → Prop) (dp : Def₂ E p)
    (total : ∀ n, E n o → ∃! q, p n q) :
    ∃ Y, atMostCountable E Y ∧ ∀ q, E q Y ↔ ∃ n, E n o ∧ p n q := by
  obtain ⟨_,φ,v,hφ⟩ := Reflection.D.binary (R := p) (dp true false)
  obtain ⟨Y,hY,_⟩ := exactImage E z φ v o (by simp_rw [hφ]; exact total)
  simp_rw [hφ] at hY
  have ctx : Mixing.Context E C U V := Mixing.Context.mk z ((choiceEquivalences E z).2.2.mpr ac) pre ok
  let rel := fun q n => E n o ∧ p n q
  have hd : Reflection.D E (fun s : Bool → A => rel (s true) (s false)) := by
    apply Reflection.D.and
    · exact (Reflection.D.mem E true false).sub (β := Bool) (fun i => if i then .inl false else .inr o)
    exact dp false true
  obtain ⟨f,hf,h⟩ := Mixing.Context.select ctx (Reflection.D.binary (R := rel) hd) Y (fun q hq => (hY q).mp hq)
  refine ⟨Y,⟨o,ho,f,hf,fun _ _ g => (h _ _ g).1,?_⟩,hY⟩
  intro x y n g k
  exact (total n (h x n g).1).unique (h x n g).2 (h y n k).2

theorem transitive (d : Iterations.Verification.Context E C true a Q S T F)
    (st : stage E F δ U V D) {b c e : Node A}
    (vc : Node.valid E C L F N δ U c) (ve : Node.valid E C L F N δ U e)
    (bc : Node.precedes E C L U V b c) (ce : Node.precedes E C L U V c e) :
    Node.precedes E C L U V b e :=
  ⟨(d.ordinal ve.2.2.1).1 _ ce.1 _ bc.1,
    Iterations.Verification.through d.H ((d.ordinal vc.2.2.1).1 _ bc.1) ce.2.1 bc.2.1,
    descendsTrans d vc.2.2.1 st ve.2.2.1 ce.1 ve.1 ce.2.1 ve.2.2.2.2.1.1 bc.2.2 ce.2.2⟩

open private voidEq nextEq closeNext from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

/-- Run the internal path, propagate descent by internal induction, and fuse at the supremum of the model indices. -/
theorem construct (d : Iterations.Verification.Context E C true a Q S T F)
    (st : stage E F δ U V D) (sub : ∀ p, E p N → E p U → ∀ k, support E T p k → E k N)
    {ω h : A} (ho : leastInductive E ω) (fn : graphOn E h N)
    (ran : ∀ k n, graphValue E h k n → E n ω)
    (first : Node.valid E C L F N δ U ⟨i,P,R,B,o,q,x⟩)
    (step : ∀ n, E n ω → ∀ b, Node.valid E C L F N δ U b →
      ∃ c, Node.valid E C L F N δ U c ∧ Node.precedes E C L U V b c ∧ request E C L N δ U V h n c) :
    ∃ r, finish E C L N i P R o U V q x r := by
  obtain ⟨zero,hz,empty⟩ := ho.1.1
  obtain ⟨x₀,h₀⟩ := pack d.H zero ⟨i,P,R,B,o,q,x⟩
  let rel := edge E C L F N δ U V h ω
  have more {n y b} (hn : E n ω) (p : packed E y n b) (v : Node.valid E C L F N δ U b) :
      ∃ z, rel y z := by
    obtain ⟨m,hm,nm⟩ := ho.1.2 n hn
    obtain ⟨c,vc,bc,rc⟩ := step n hn b v
    obtain ⟨z,k⟩ := pack d.H m c
    exact ⟨z,n,m,b,c,p,k,hn,hm,nm,v,vc,bc,rc⟩
  obtain ⟨f,hf,⟨z,_,ez,fz⟩,pathStep⟩ := path d.H d.ac ho rel (edgeD F N δ U V h ω) x₀ (more hz h₀ first)
    (by rintro _ _ ⟨_,_,_,_,_,p,_,hm,_,_,v,_⟩; exact more hm p v)
  have ez' := voidEq d.H ez empty
  subst z
  have init : readNode E f zero ⟨i,P,R,B,o,q,x⟩ := ⟨x₀,fz,h₀⟩
  have uniq {n b c} (hn : E n ω) (hb : readNode E f n b) (hc : readNode E f n c) : b = c := by
    obtain ⟨u,g,p⟩ := hb
    obtain ⟨v,k,t⟩ := hc
    have eq := (hf.1.2 n hn).unique g k
    subst v
    exact (unique d.H p t).2
  have next {n b} (hn : E n ω) (hb : readNode E f n b) :
      Node.valid E C L F N δ U b ∧ ∀ m, nextSet E n m → ∃ c, readNode E f m c ∧
        Node.precedes E C L U V b c ∧ request E C L N δ U V h n c := by
    obtain ⟨u,g,p⟩ := hb
    obtain ⟨m,_,nm,y,v,fy,fv,l,t,e,c,k,vc,_,_,lt,ve,_,ec,rc⟩ := pathStep n hn
    have eq := (hf.1.2 n hn).unique g fy
    subst y
    obtain ⟨rfl,rfl⟩ := unique d.H p k
    have eq' := nextEq d.H lt nm
    subst t
    refine ⟨ve,fun w nw => ?_⟩
    have eq'' := nextEq d.H nm nw
    subst w
    exact ⟨c,⟨v,fv,vc⟩,ec,rc⟩
  have total : ∀ n, E n ω → ∃ b, readNode E f n b := by
    refine inductionOn d.H ho _ (existsReadD f) ?_ ?_
    · intro a ha
      exact voidEq d.H empty ha ▸ (show ∃ b, readNode E f zero b from ⟨_,init⟩)
    rintro n m hn nm ⟨b,hb⟩
    obtain ⟨c,hc,_⟩ := (next hn hb).2 m nm
    exact ⟨c,hc⟩
  have later {n b} (hn : E n ω) (hb : readNode E f n b) :
      ∀ m, E m ω → E n m → ∃ c, readNode E f m c ∧ Node.precedes E C L U V b c := by
    refine inductionOn d.H ho _ (laterD f n U V b) (fun _ e h => (e n h).elim) ?_
    intro l m hl lm ih nm
    have hm := closeNext d.H ho.1 hl lm
    rcases (lm n).mp nm with nl|rfl
    · obtain ⟨c,hc,bc⟩ := ih nl
      obtain ⟨e,he,ce,_⟩ := (next hl hc).2 m lm
      exact ⟨e,he,transitive d st (next hl hc).1 (next hm he).1 bc ce⟩
    obtain ⟨c,hc,bc,_⟩ := (next hl hb).2 m lm
    exact ⟨c,hc,bc⟩
  let nodes := fun b => ∃ n, E n ω ∧ readNode E f n b
  have valid : ∀ b, nodes b → Node.valid E C L F N δ U b := by
    rintro b ⟨_,hn,hb⟩
    exact (next hn hb).1
  have lin : ∀ b c, nodes b → nodes c → b = c ∨
      Node.precedes E C L U V b c ∨ Node.precedes E C L U V c b := by
    rintro b c ⟨n,hn,hb⟩ ⟨m,hm,hc⟩
    rcases (omegaOrder E d.H ω ho).2 n hn |>.2.2.2.1 m hm with mn|rfl|nm
    · obtain ⟨e,he,ce⟩ := later hm hc n hn mn
      exact .inr (.inr (uniq hn he hb ▸ ce))
    · exact .inl (uniq hn hb hc)
    obtain ⟨e,he,be⟩ := later hn hb m hm nm
    exact .inr (.inl (uniq hm he hc ▸ be))
  have serve (k) (kn : E k N) : ∃ c, nodes c ∧
      (E k δ → E k c.idx) ∧ (openTest E U V k → Node.meets E C L N c k) := by
    obtain ⟨n,g⟩ := (fn.1.1 k).mp kn
    have hn := ran k n g
    obtain ⟨m,hm,nm⟩ := ho.1.2 n hn
    obtain ⟨b,hb⟩ := total n hn
    obtain ⟨c,hc,_,rc⟩ := (next hn hb).2 m nm
    exact ⟨c,⟨m,hm,hc⟩,rc k g⟩
  have cof : ∀ b, nodes b → ∀ k, E k N → E k δ →
      ∃ c, nodes c ∧ E k c.idx ∧ Node.precedes E C L U V b c := by
    intro b hb k kn kd
    obtain ⟨c,hc,g,_⟩ := serve k kn
    have kc := g kd
    have after : ∃ e, nodes e ∧ Node.precedes E C L U V b e := by
      obtain ⟨n,hn,t⟩ := hb
      obtain ⟨m,hm,nm⟩ := ho.1.2 n hn
      obtain ⟨e,he,be,_⟩ := (next hn t).2 m nm
      exact ⟨e,⟨m,hm,he⟩,be⟩
    obtain ⟨e,he,be⟩ := after
    have lift (kb : E k b.idx) := (d.ordinal (valid e he).2.2.1).1 _ be.1 _ kb
    rcases lin b c hb hc with rfl|bc|cb
    · exact ⟨e,he,lift kc,be⟩
    · exact ⟨c,hc,kc,bc⟩
    exact ⟨e,he,lift ((d.ordinal (valid b hb).2.2.1).1 _ cb.1 _ kc),be⟩
  obtain ⟨I,hI⟩ := cut d.H δ (fun k => E k N) (mem v0 (some 0)) ![N] (fun _ => Iff.rfl)
  obtain ⟨_,σ,sup,_,_,least,_⟩ := ordinalFamily E d.H I
    (fun k hk => ordMember (d.ordinal st) ((hI k).mp hk).1)
  have sd := least δ (d.ordinal st) (fun k hk => .inl ((hI k).mp hk).1)
  have sa : E σ a ∨ σ = a := by
    rcases sd with h|rfl
    · exact .inl (d.incl st σ h)
    exact Iterations.stageIndex d.sys st
  obtain ⟨P',R',B',ss⟩ := d.sys.full σ sa
  have sup' : ∀ k, E k σ ↔ ∃ b, nodes b ∧ E k b.idx := by
    intro k
    rw [sup]
    constructor
    · rintro ⟨j,hj,kj⟩
      obtain ⟨jd,jn⟩ := (hI j).mp hj
      obtain ⟨b,hb,p,_⟩ := serve j jn
      exact ⟨b,hb,(d.ordinal (valid b hb).2.2.1).1 _ (p jd) _ kj⟩
    rintro ⟨b,hb,kb⟩
    exact ⟨_,(hI _).mpr ⟨(valid b hb).1,(valid b hb).2.1⟩,kb⟩
  have pre := (d.good st).1
  obtain ⟨Y,cnt,hy⟩ := smallImage d.H d.ac pre (d.valid _ _ pre) ho
    (fun n q => ∃ b, readNode E f n b ∧ b.cond = q) (condD f) (by
      intro n hn
      obtain ⟨b,hb⟩ := total n hn
      refine ⟨b.cond,⟨b,hb,rfl⟩,?_⟩
      rintro _ ⟨c,hc,rfl⟩
      exact congrArg Node.cond (uniq hn hc hb))
  refine closeChain IterationMembership.ground d st sub nodes valid lin cof ?_ ss sd sup' cnt ?_
    ⟨zero,hz,init⟩
  · intro W wn op
    obtain ⟨c,hc,_,g⟩ := serve W wn
    exact ⟨c,hc,g op⟩
  intro u
  rw [hy]
  exact ⟨fun ⟨n,hn,b,hb,e⟩ => ⟨b,⟨n,hn,hb⟩,e⟩,fun ⟨b,⟨n,hn,hb⟩,e⟩ => ⟨n,hn,b,hb,e⟩⟩

end Sequence

open Elementary
theorem largerIndex (z : modelsZF E) (ac : satisfies E Core.choiceAx default)
    (ctx : Core.MasterLimit.Context E C a Q S T F N δ)
    (od : isOrdSet E δ) (ni : E i N) (id : E i δ) :
    ∃ j, E j N ∧ E j δ ∧ E i j := by
  obtain ⟨k,ω,H,d,lh,up,ne,rf⟩ := levelModel z ac ctx
  have ex : ∃ j, E j δ ∧ E i j := by
    by_contra bad
    apply ctx.ending.2.2.2
    refine ⟨i,fun t => ⟨fun ht => ?_,fun h => h.elim (od.1 i id t) (fun e => e.symm ▸ id)⟩⟩
    rcases od.2.2.2.1 t ht i id with e|l|l
    · exact .inr e
    · exact .inl l
    exact (bad ⟨t,ht,l⟩).elim
  obtain ⟨j,jd,ij⟩ := ex
  have dn := ctx.ending.2.1
  refine MasterProof.witness up rf ![δ,i] (Fin.cases dn (Fin.cases ni (fun j => j.elim0)))
    (mem v0 (some 0) ⊓ mem (some 1) v0) _ ?_ (HProof.tr d lh _ (up _ dn) _ jd) ⟨jd,ij⟩
  intro b
  exact Codes.sat_inf ..

set_option maxHeartbeats 1000000 in
theorem scheduled (d : Iterations.Verification.Context E C true a Q S T F)
    (ctx : Core.MasterLimit.Context E C a Q S T F N δ)
    (law : laws E L) (ih : earlier E C L F N δ) (st : stage E F δ U V D)
    {h : A} (fn : graphOn E h N)
    (inj : ∀ k j n, graphValue E h k n → graphValue E h j n → k = j)
    (n : A) (b : Node A) (vb : Node.valid E C L F N δ U b) :
    ∃ c, Node.valid E C L F N δ U c ∧ Node.precedes E C L U V b c ∧
      Sequence.request E C L N δ U V h n c := by
  obtain ⟨k,ω,H,dh,lh,up,ne,rf⟩ := levelModel d.H d.ac ctx
  obtain ⟨id,ni,si,top,startAt⟩ := vb
  have od := d.ordinal st
  obtain ⟨_,_,_,_tn,fnN⟩ := ctx.params
  obtain ⟨pn,rn⟩ := stageIn dh lh up rf ctx.sys fnN ni si
  obtain ⟨un,vn⟩ := stageIn dh lh up rf ctx.sys fnN ctx.ending.2.1 st
  have index : ∃ j, E j N ∧ E j δ ∧ E b.idx j ∧
      ∀ t, graphValue E h t n → E t δ → E t j := by
    by_cases ex : ∃ t, graphValue E h t n ∧ E t δ
    · obtain ⟨t,g,td⟩ := ex
      have nt := (fn.1.1 t).mpr ⟨n,g⟩
      have both : ∃ j, E j N ∧ E j δ ∧ E b.idx j ∧ E t j := by
        rcases od.2.2.2.1 t td _ id with rfl|l|l
        · obtain ⟨j,jn,jd,ij⟩ := largerIndex d.H d.ac ctx od ni id
          exact ⟨j,jn,jd,ij,ij⟩
        · obtain ⟨j,jn,jd,ij⟩ := largerIndex d.H d.ac ctx od ni id
          exact ⟨j,jn,jd,ij,(ordMember od jd).1 _ ij _ l⟩
        obtain ⟨j,jn,jd,tj⟩ := largerIndex d.H d.ac ctx od nt td
        exact ⟨j,jn,jd,(ordMember od jd).1 _ tj _ l,tj⟩
      obtain ⟨j,jn,jd,ij,tj⟩ := both
      exact ⟨j,jn,jd,ij,fun u gu _ => inj t u n g gu ▸ tj⟩
    obtain ⟨j,jn,jd,ij⟩ := largerIndex d.H d.ac ctx od ni id
    exact ⟨j,jn,jd,ij,fun t g td => (ex ⟨t,g,td⟩).elim⟩
  obtain ⟨j,jn,jd,ij,above⟩ := index
  obtain ⟨X,Y,Z,sj⟩ := d.sys.full j (.inl (d.incl st j jd))
  obtain ⟨m,mx,_⟩ := (d.good sj).2
  have demand : ∃ W, E W N ∧ dense E U V W ∧
      ∀ t, graphValue E h t n → openTest E U V t → W = t := by
    by_cases ex : ∃ t, graphValue E h t n ∧ openTest E U V t
    · obtain ⟨t,g,op⟩ := ex
      exact ⟨t,(fn.1.1 t).mpr ⟨n,g⟩,op.1,fun u gu _ => inj t u n g gu⟩
    exact ⟨U,un,⟨fun _ h => h,fun u hu => ⟨u,hu,(d.good st).1.2.2.1 u hu⟩⟩,
      fun t g op => (ex ⟨t,g,op⟩).elim⟩
  obtain ⟨W,wn,den,eq⟩ := demand
  obtain ⟨r,y,rq,sy,step⟩ := advance d law si top sj mx ij ni (ih j jn jd) st id jd
    (fun _ _ nt _ tb => restrictIn dh lh up rf nt jn tb) den
    (fun _ gr _ _ nu _ g => reflectTest dh lh up rf pn rn vn ni wn nu
      (restrictIn dh lh up rf nu ni ((gr _ _).mp g).2) den gr) startAt
  refine ⟨⟨j,X,Y,Z,m,r,y⟩,⟨jd,jn,sj,mx,sy⟩,⟨ij,rq,
    consecutive d law si top sj st ij id jd den.1 step⟩,?_⟩
  intro t g
  refine ⟨above t g,fun op => ?_⟩
  rw [← eq t g op]
  intro s hs sr
  obtain ⟨w,hw,ws,_,p,_,_,_,_,np,pw,_,_,_,_,_,dec⟩ := step s hs sr
  exact ⟨w,hw,ws,p,np,pw,dec⟩

theorem ground : Specs.JointFoundations.FND02.MasterLimit.ground_type.{w} := by
  intro A _ E z ac C ok L law a Q S T F N δ ctx ih i ni id P R B o U V D si top st q x h
  rcases id with id|e
  · have d : Iterations.Verification.Context E C true a Q S T F :=
      ⟨z,ac,ok,ctx.ord,ctx.data,ctx.sys,ctx.fac⟩
    obtain ⟨k,ω,H,dh,lh,up,ne,rf⟩ := levelModel z ac ctx
    obtain ⟨_,_,_,_,_,_,_,_,⟨w,ho,f,fn,ran,inj⟩,_⟩ := ctx.model
    refine Sequence.construct d st ?_ ho fn ran ⟨id,ni,si,top,h⟩
      (fun n _ => scheduled d ctx law ih st fn inj n)
    intro p pn hp
    exact supportIn dh lh up rf ctx.params.2.2.2.1 pn ((ctx.sys.carrier _ _ _ _ st p).mp hp).2.1
  exact diagonal z ctx.sys st i e P R B o si q x h

theorem actual : Specs.JointFoundations.FND02.MasterLimit.actual_type.{u} :=
  actualOfGround ground

end JointFoundations.FND02.MasterLimit
