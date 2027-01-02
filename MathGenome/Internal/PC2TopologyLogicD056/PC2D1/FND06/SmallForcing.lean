import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.SmallForcing
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Antichains
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Forcing
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
open JointFoundations.FND02 JointFoundations.FND02.Core Core.Forcing Core.Names
open NameProof SyntaxProof ExtensionProof TruthProof FormulaTruth AtomicProof DecisionProof CoverProof
open Specs.JointFoundations.FND02.Decisions Specs.JointFoundations.FND02.Cover
open PC2D1.FND06.ForceAtomic
open private cut realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private memReal eqReal power extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private Hartogs.rp from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_01
open private Arithmetic.uniform from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02
open private byInj from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.RankSizes
open private selfCard from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
open private subsetBound from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SmallUnions
open private code CodesFor from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalDecisions
open private potF potReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CccCover
open private choiceGround pick liftDecisions from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Antichains

universe u
namespace PC2D1.FND06.SmallForcing
set_option maxHeartbeats 600000
variable {A : Type (u+1)} [Nonempty A] {E : A → A → Prop}
  {k a P R o p f d s : A} {C : Atomic.Codes} {N : Names.Codes}

local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))
local notation "↑₄" x:max => some (some (some (some x)))

private theorem smallOrdinal (H : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    (hk : Inaccessible E k) (ha : E a k) : Small E k a :=
  byInj H ac hk.1.1.1 ha (inclusionInjection H fun _ h => h)

private theorem smallPower (H : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    (hk : Inaccessible E k) (ha : Small E k a) (hs : ∀ t, E t s ↔ setIncl E t a) :
    Small E k s := by
  obtain ⟨m,cm,hm⟩ := ha
  obtain ⟨b,hb⟩ := power H m
  obtain ⟨l,cl,hl⟩ := hk.2 m hm b hb
  obtain ⟨g,gg,into,j⟩ := (sizeInjections H cm.2.1).1
  let D := fun t r => ∀ y, E y r ↔ E y m ∧ ∃ x, E x t ∧ graphValue E g x y
  let F : Form (Option (Option (Fin 2))) :=
    Core.univ ((Core.mem v0 v1).iff (Core.mem v0 (↑₃ 0) ⊓
      Core.bex v2 (Core.eval (↑₄ 1) v0 v1)))
  have spec (t r) : instanceRel E F ![m,g] t r ↔ D t r := by
    let _ := Core.interpret E
    simp only [instanceRel,Core.satisfies,F,univClause,Formula.realize_iff,Formula.realize_inf,
      memReal,Core.bex,existClause,realEval,Option.elim]
    rfl
  have ex (t) (_ : E t s) : ∃ r, E r b ∧ D t r := by
    obtain ⟨r,hr⟩ := cut H m (fun y => ∃ x, E x t ∧ graphValue E g x y) (k := 2)
      (Core.bex (some 0) (Core.eval (↑₂ 1) v0 v1)) ![t,g] (by
        intro y
        let _ := Core.interpret E
        simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,memReal,realEval,Option.elim]
        rfl)
    exact ⟨r,(hb r).mpr fun y hy => ((hr y).mp hy).1,hr⟩
  obtain ⟨h,gh,rh⟩ := Arithmetic.uniform H ac s b D F ![m,g] spec ex
  have back (t r x) (v : graphValue E h t r) : E x t ↔ ∃ y, E y r ∧ graphValue E g x y := by
    constructor
    · intro hx
      obtain ⟨y,hy⟩ := (gg.1.1 x).mp (((hs t).mp ((gh.1.1 t).mpr ⟨r,v⟩)) x hx)
      exact ⟨y,((rh t r v).2 y).mpr ⟨into x y hy,x,hx,hy⟩,hy⟩
    rintro ⟨y,hy,xy⟩
    obtain ⟨z,hz,zy⟩ := (((rh t r v).2 y).mp hy).2
    rwa [j x z y xy zy]
  refine byInj H ac hk.1.1.1 hl (injectionTrans H ?_ (sizeInjections H cl.2.1).1)
  exact ⟨h,gh,fun t r v => (rh t r v).1,fun t u r v w =>
    extSet H fun x => (back t r x v).trans (back u r x w).symm⟩

private theorem tables (H : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    (hk : Inaccessible E k) (ha : Small E k a) (hP : Small E k P) :
    ∃ d s, Tables E k P a d s := by
  let F : Form (Option (Option (Fin 1))) := Core.eq v0 (↑₂ 0)
  obtain ⟨g,⟨gg,vg⟩,_⟩ := exactGraph E H F ![P] a (fun x _ =>
    show ∃! y, y = P from ⟨P,rfl,fun _ e => e⟩)
  change ∀ x y, graphValue E g x y ↔ E x a ∧ y = P at vg
  obtain ⟨w,hw,wk⟩ := hk.1.2.2
  obtain ⟨d,hd,sd⟩ := (smallUnions E H ac k w hk.1.1 hw (hk.1.1.1.1 w wk)
    hk.1.2.1 a g gg ha (fun x y v => ((vg x y).mp v).2.symm ▸ hP)).1
  obtain ⟨s,hs⟩ := power H d
  refine ⟨d,s,?_,hs,smallPower H ac hk sd hs⟩
  intro z
  rw [hd]
  constructor
  · rintro ⟨x,y,q,v,hq,e⟩
    obtain ⟨hx,rfl⟩ := (vg x y).mp v
    exact ⟨x,hx,q,hq,e⟩
  rintro ⟨x,hx,q,hq,e⟩
  exact ⟨x,P,q,(vg x P).mpr ⟨hx,rfl⟩,hq,e⟩

/-- Simultaneously code the truth sets of a ternary formula for every
ground index y. The input x and the witnessing condition are the two
coordinates of a table. -/
private theorem tabulate (H : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    (tab : Tables E k P a d s) (C : Atomic.Codes) (N : Names.Codes)
    (φ : TupleForm 3) (R o p f : A) :
    ∃ g, graphOn E g k ∧ ∀ y t, graphValue E g y t → E t s ∧
      ∀ x q, E x a → E q P → (graphValue E t x q ↔ possible E C N φ P R o p f x y q) := by
  obtain ⟨l,hl⟩ := code.{u+1} C φ
  let D := possible E C N φ P R o p f
  let v : Fin 6 → A := ![P,R,o,p,f,a]
  let F : Form (Option (Option (Fin 6))) :=
    Core.ball (↑₂ 5) (Core.ball (↑₃ 0) ((Core.eval v2 v1 v0).iff
      (potF N l (↑₄ 0) (↑₄ 1) (↑₄ 2) (↑₄ 3) (↑₄ 4) v1 v3 v0)))
  refine Arithmetic.uniform H ac k s _ F v ?_ ?_
  · intro y t
    let _ := Core.interpret E
    simp only [instanceRel,Core.satisfies,F,Core.ball,univClause,Formula.realize_imp,
      Formula.realize_iff,realEval,memReal,potReal hl,Option.elim]
    exact ⟨fun h x q hx hq => h x hx q hq,fun h x hx q hq => h x q hx hq⟩
  intro y _
  obtain ⟨t,ht⟩ := cut H d (fun z => ∃ x q, kuratowski E x q z ∧ D x y q) (k := 6)
    (Core.exist (Core.exist (Core.pair v1 v0 v2 ⊓
      potF N l (↑₃ 0) (↑₃ 1) (↑₃ 2) (↑₃ 3) (↑₃ 4) v1 (↑₃ 5) v0))) ![P,R,o,p,f,y] (by
        intro z
        let _ := Core.interpret E
        simp only [Core.satisfies,existClause,Formula.realize_inf,Hartogs.rp,potReal hl,Option.elim]
        rfl)
  refine ⟨t,(tab.2.1 t).mpr fun z hz => ((ht z).mp hz).1,?_⟩
  intro x q hx hq
  constructor
  · rintro ⟨z,hz,b⟩
    obtain ⟨x',q',b',u'⟩ := ((ht z).mp hz).2
    obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ b b').mp rfl
    exact u'
  intro h
  obtain ⟨z,b,_⟩ := pairExists E H x q
  exact ⟨z,(ht z).mpr ⟨(tab.1 z).mpr ⟨x,hx,q,hq,b⟩,x,q,b,h⟩,b⟩

/-- Indices whose table occurs only once are bounded, by regularity.
This also works if several different tables have the same interpretation. -/
private theorem uniqueBound (H : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    (hk : Inaccessible E k) (hs : Small E k s) {g : A} (gg : graphOn E g k)
    (into : ∀ y t, graphValue E g y t → E t s) :
    ∃ b, E b k ∧ ∀ y t, graphValue E g y t →
      (∀ z, graphValue E g z t → y = z) → E y b := by
  obtain ⟨i,hi⟩ := cut H k (fun y => ∃ t, graphValue E g y t ∧
      ∀ z, graphValue E g z t → y = z) (k := 1)
    (Core.exist (Core.eval (↑₂ 0) v1 v0 ⊓ Core.univ
      ((Core.eval (↑₃ 0) v0 v1).imp (Core.eq v2 v0)))) ![g] (by
        intro y
        let _ := Core.interpret E
        simp only [Core.satisfies,existClause,Formula.realize_inf,univClause,Formula.realize_imp,
          realEval,eqReal,Option.elim]
        rfl)
  have sub : setIncl E i k := fun y hy => ((hi y).mp hy).1
  obtain ⟨h,gh,vh⟩ := Arithmetic.uniform H ac i s (graphValue E g) (n := 1)
    (Core.eval (↑₂ 0) v1 v0) ![g] (fun _ _ => realEval _ _ _ _) (by
      intro y hy
      obtain ⟨t,v⟩ := (gg.1.1 y).mp (sub y hy)
      exact ⟨t,into y t v,v⟩)
  have j : injectsInto E i s := by
    refine ⟨h,gh,fun x y v => (vh x y v).1,?_⟩
    intro x y t vx vy
    obtain ⟨hx,r,vr,u⟩ := (hi x).mp ((gh.1.1 x).mpr ⟨t,vx⟩)
    obtain rfl := (gg.1.2 x hx).unique vr (vh x t vx).2
    exact u y (vh y _ vy).2
  obtain ⟨m,cm,hm⟩ := hs
  obtain ⟨b,hb,ib⟩ := subsetBound H ac hk.1.1.1 hk.1.2.1 sub hm
    (injectionTrans H j (sizeInjections H cm.2.1).1)
  exact ⟨b,hb,fun y t v u => ib y ((hi y).mpr ⟨(gg.1.1 y).mpr ⟨t,v⟩,t,v,u⟩)⟩

private theorem boundPossible (H : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    (l : laws E N) (r : rule E C N mapping valueAt)
    (sel : Antichains.picking E C N mapping valueAt) {ca ck : A}
    (po : isForcing E P R o) (hp : E p P) (nf : isName E P f)
    (hk : Inaccessible E k) (hP : Small E k P) (ha : Small E k a)
    (c : check E N o a ca) (c' : check E N o k ck)
    (m : forced E C mapping P R f ca ck p) :
    ∃ b, E b k ∧ ∀ x y q, E x a → E y k →
      possible E C N valueAt P R o p f x y q → E y b := by
  obtain ⟨d,s,tab⟩ := tables H ac hk ha hP
  obtain ⟨g,gg,h⟩ := tabulate H ac tab C N valueAt R o p f
  obtain ⟨b,hb,u⟩ := uniqueBound H ac hk tab.2.2 gg (fun y t v => (h y t v).1)
  refine ⟨b,hb,?_⟩
  intro x y q hx hy v
  obtain ⟨t,vt⟩ := (gg.1.1 y).mp hy
  apply u y t vt
  intro z vz
  obtain ⟨hq,qp,cx,cy,ix,iy,fy⟩ := v
  obtain ⟨_,_,cx',cz,ix',iz,fz⟩ := ((h z t vz).2 x q hx hq).mp
    (((h y t vt).2 x q hx hq).mpr ⟨hq,qp,cx,cy,ix,iy,fy⟩)
  obtain rfl := ((l.2.2.1 o).1 x).unique ix ix'
  obtain ⟨D,B,hd,_,sub,_,pred,_⟩ := sel P R o p f a k x ca ck cx po hp nf hx c c' ix m
  obtain ⟨w,hw,co⟩ := pred.2.2 q hq qp
  obtain ⟨wp,le,i,_,ci,ic,fi⟩ := (hd w).mp (sub w hw)
  have sep := (r P R o p f a k x ca ck cx po hp nf hx c c' ix m).2 q hq qp w wp le
  have yi : y = i := Classical.byContradiction fun ne =>
    sep y i ⟨cy,iy,fy⟩ ⟨ci,ic,fi⟩ ne co
  have zi : z = i := Classical.byContradiction fun ne =>
    sep z i ⟨cz,iz,fz⟩ ⟨ci,ic,fi⟩ ne co
  exact yi.trans zi.symm

open LocalTest Core.ForcingSyntax
open private ambient buildExtension from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_01
open private Base Base.mk bothRules mapSem from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalDecisions

theorem values : Expected.values.{u} := by
  classical
  obtain ⟨C,pc⟩ := programs.{u}
  obtain ⟨N,t,hn⟩ := JointFoundations.FND02.names.{u+1}
  refine ⟨C,N,pc,?_⟩
  obtain ⟨_,_,atom⟩ := pc
  have cl : ∀ {B : Type (u+1)} [Nonempty B] (e : B → B → Prop), modelsZF e →
      ∀ P R, Atomic.clauses e C P R := fun e h P R => (atom e h P R).2.1
  obtain ⟨l,ev,ab⟩ := (hn (fun x y : ZFSet.{u} => x ∈ y)).2 ambient
  have base : Supported.{u} fun M _ => Base C N M := by
    have ns := sentence.{u} t (fun e h =>
      (hn e).1.mpr ⟨((hn e).2 h).1,fun x y => (pairExists e h x y).exists⟩)
    obtain ⟨s,sz,atS⟩ := atomicTruth.{u} C cl
    obtain ⟨b,bz,hb⟩ := join ns (lawSupport C cl)
    refine ⟨b ∪ s,?_,?_⟩
    · intro σ hs
      exact (Finset.mem_union.mp hs).elim (fun h => bz h) (fun h => sz h)
    intro M _ tr h
    obtain ⟨st,c,law⟩ := hb M tr (fun σ e => h σ (Finset.mem_union.mpr (.inl e)))
    have m := ((hn _).1.mp st).1
    have a := ab M tr st
    have eq := (atS M tr).2 (fun σ e => h σ (Finset.mem_union.mpr (.inr e)))
    exact Base.mk m a (buildExtension l ev M tr m a) c law eq
  intro W _ h
  have H := (groundZF W h).2
  have ac := choiceGround h
  have r := liftDecisions h (bothRules l ev base mapSem).2
  have law := ((hn _).2 H).1
  have sel := pick H ac law r
  exact ⟨law,r,sel,fun _ _ _ _ _ _ _ _ _ => boundPossible H ac law r sel⟩

open ForceData (Vmem extension forcing generic)
open private inclLift from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ForceAtomic

variable {W U : Set ZFSet.{u}} [Nonempty W]
private def up (i : W ⊆ U) (x : W) : U := ⟨x.val,i x.property⟩

private theorem profiles {P R o k a d s : W} {G : ZFSet.{u}} [Nonempty (extension W P.val G)]
    (pos : forcing W P.val R.val o.val) (gen : ForceData.generic W P.val R.val G)
    (hk : Inaccessible (rel W) k) (tab : Tables (rel W) k P a d s)
    (i : W ⊆ extension W P.val G) (v : extension W P.val G) (φ : TupleForm 3) :
    let D := fun x y : W => Core.satisfies (rel (extension W P.val G)) φ ![v,up i x,up i y]
    (∀ y, rel W y k → ∃ t, rel W t s ∧ ∀ x, rel W x a →
      (D x y ↔ ∃ q : W, q.val ∈ G ∧ graphValue (rel W) t x q)) ∧
    ∃ b, rel W b k ∧ ∀ y, rel W y k →
      (∀ z, rel W z k → (∀ x, rel W x a → (D x y ↔ D x z)) → y = z) → rel W y b := by
  intro D
  obtain ⟨tr,H⟩ := groundZF W pos.1
  obtain ⟨C,N,hc,all⟩ := values.{u}
  have l := (all W pos.1).1
  have chk := (namesAgree (rel W) Subtype.val Subtype.val_injective (fun _ _ => Iff.rfl)
    (fun y z hz => ⟨⟨z,tr _ _ hz y.property⟩,rfl⟩) H N l).2.1
  have reads (x c : W) (h : check (rel W) N o x c) :
      ForceData.name P.val c.val ∧ ForceData.valuation G c.val (up i x).val := by
    have hy := (chk o x c).mp h
    exact ⟨(ForceData.API.nameLaws.1 ..).mp
      (ForceAtomic.evaluations.1 P.val o.val pos.2.2.2.2.1 x.val c.val hy),
      (ForceAtomic.evaluations.2.2.1 P.val R.val o.val G pos.2.2.2 gen.1).1 _ _ hy⟩
  obtain ⟨f,hf,nf,vf⟩ := v.property
  let F : W := ⟨f,hf⟩
  obtain ⟨g,gg,hg⟩ := tabulate H (choiceGround pos.1) tab C N φ R o o F
  have decode (y t) (vt : graphValue (rel W) g y t) (x) (hx : rel W x a) :
      D x y ↔ ∃ q : W, q.val ∈ G ∧ graphValue (rel W) t x q := by
    obtain ⟨cx,ix,_⟩ := (l.2.2.1 o).1 x
    obtain ⟨cy,iy,_⟩ := (l.2.2.1 o).1 y
    have truth : D x y ↔ ∃ q : W, q.val ∈ G ∧ forced (rel W) C φ P R F cx cy q := by
      apply ForceTruth.truth W P R o.val G pos gen C hc φ ![F,cx,cy] ![v,up i x,up i y]
      intro j
      fin_cases j
      · exact ⟨nf,vf⟩
      · exact reads x cx ix
      · exact reads y cy iy
    rw [truth]
    apply exists_congr
    intro q
    apply and_congr_right
    intro hq
    have qp : rel W q P := gen.1.1 _ hq
    rw [(hg y t vt).2 x q hx qp]
    constructor
    · intro h
      exact ⟨qp,((inclLift tr).graph ..).mpr (pos.2.2.2.2.2 _ qp),cx,cy,ix,iy,h⟩
    rintro ⟨_,_,c,e,j,r,b⟩
    obtain rfl := ((l.2.2.1 o).1 x).unique ix j
    obtain rfl := ((l.2.2.1 o).1 y).unique iy r
    exact b
  constructor
  · intro y hy
    obtain ⟨t,vt⟩ := (gg.1.1 y).mp hy
    exact ⟨t,(hg y t vt).1,decode y t vt⟩
  obtain ⟨b,hb,h⟩ := uniqueBound H (choiceGround pos.1) hk tab.2.2 gg
    (fun y t v => (hg y t v).1)
  refine ⟨b,hb,?_⟩
  intro y hy unique
  obtain ⟨t,vt⟩ := (gg.1.1 y).mp hy
  exact h y t vt fun z vz => unique z ((gg.1.1 z).mpr ⟨t,vz⟩) fun x hx =>
    (decode y t vt x hx).trans (decode z t vz x hx).symm

/-- An internal criterion. An injection from a cofinal subset into a
smaller ordinal would isolate each index in its domain. An injection
into a power set would isolate every index. -/
private theorem sufficient (H : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    (ok : isOrdSet E k) (unc : ∃ w, Omega.leastInductive E w ∧ E w k)
    (bound : ∀ a, E a k → ∀ v (φ : TupleForm 3),
      let D := fun x y => Core.satisfies E φ ![v,x,y]
      ∃ b, E b k ∧ ∀ y, E y k →
        (∀ z, E z k → (∀ x, E x a → (D x y ↔ D x z)) → y = z) → E y b) :
    Inaccessible E k := by
  have no (t) (ht : E t k) (s) (co : isCofinalIn E k s) : ¬ injectsInto E s t := by
    rintro ⟨f,g,r,j⟩
    obtain ⟨b,hb,h⟩ := bound t ht f (Core.eval 0 2 1)
    obtain ⟨y,hy,by'⟩ := co.2.2 b hb
    obtain ⟨x,v⟩ := (g.1.1 y).mp hy
    have yb := h y (co.2.1 y hy) fun z _ eq => j y z x v
      ((graphFormulas E ![f,x,z] 0 2 1).2.1.mp ((eq x (r y x v)).mp
        ((graphFormulas E ![f,x,y] 0 2 1).2.1.mpr v)))
    rcases by' with e|e
    · exact (ordMember ok hb).2.2.1 y yb ((ordMember ok (co.2.1 y hy)).1 b e y yb)
    exact ok.2.2.1 b hb (e.symm ▸ yb)
  have self : isCofinalIn E k k := ⟨ok,fun _ h => h,fun y hy => ⟨y,hy,.inr rfl⟩⟩
  have init : isInitial E k := ⟨ok,fun t ht eq => no t ht k self (sizeInjections H eq).1⟩
  refine ⟨⟨init,⟨⟨k,self,selfCard H init⟩,?_⟩,unc⟩,?_⟩
  · rintro t ht ⟨s,co,c⟩
    exact no t ht s co (sizeInjections H c.2.1).1
  intro a ha s hs
  obtain ⟨m,⟨cm,_⟩,_⟩ := cardinalExists E H ac s
  refine ⟨m,cm,?_⟩
  by_contra bad
  have le : setIncl E k m := by
    rcases (ordinalComparison E H k m ok cm.1).1 with h|h|h
    · exact cm.1.1 k h
    · exact h ▸ (show setIncl E k k from fun _ e => e)
    exact (bad h).elim
  obtain ⟨f,g,r,j⟩ := injectionTrans H (inclusionInjection H le) (sizeInjections H cm.2.1).2
  let φ : TupleForm 3 := Core.exist (Core.eval (some 0) (some 2) v0 ⊓ Core.mem (some 1) v0)
  have valAt (x y) : Core.satisfies E φ ![f,x,y] ↔ ∃ t, graphValue E f y t ∧ E x t := by
    let _ := Core.interpret E
    simp only [Core.satisfies,φ,existClause,Formula.realize_inf,realEval,memReal,Option.elim]
    rfl
  obtain ⟨b,hb,h⟩ := bound a ha f φ
  apply ok.2.2.1 b hb
  apply h b hb
  intro z hz eq
  obtain ⟨t,vt⟩ := (g.1.1 b).mp hb
  obtain ⟨u,vu⟩ := (g.1.1 z).mp hz
  have e : t = u := by
    apply extSet H
    intro x
    constructor
    · intro hx
      obtain ⟨w,vw,hw⟩ := (valAt x z).mp ((eq x (((hs t).mp (r b t vt)) x hx)).mp
        ((valAt x b).mpr ⟨t,vt,hx⟩))
      rwa [(g.1.2 z hz).unique vu vw]
    intro hx
    obtain ⟨w,vw,hw⟩ := (valAt x b).mp ((eq x (((hs u).mp (r z u vu)) x hx)).mpr
      ((valAt x z).mpr ⟨u,vu,hx⟩))
    rwa [(g.1.2 b hb).unique vt vw]
  exact j b z t vt (e.symm ▸ vu)

omit [Nonempty W] in
private theorem down (tr : Core.transitiveClass Vmem W) (i : W ⊆ U) {a : W} {x : U}
    (h : rel U x (up i a)) : ∃ y : W, up i y = x :=
  ⟨⟨x.val,tr _ _ h a.property⟩,Subtype.ext rfl⟩

omit [Nonempty W] in
private theorem liftOrd [Nonempty U] (H : modelsZF (rel U))
    (tr : Core.transitiveClass Vmem W) (i : W ⊆ U) {k : W}
    (ok : isOrdSet (rel W) k) : isOrdSet (rel U) (up i k) := by
  have liftTrans {a : W} (t : transSet (rel W) a) : transSet (rel U) (up i a) := by
    intro x hx y hy
    obtain ⟨x,rfl⟩ := down tr i hx
    obtain ⟨y,rfl⟩ := down tr i hy
    exact t x hx y hy
  apply ordOfTransitiveMembers H (liftTrans ok.1)
  intro x hx
  obtain ⟨x,rfl⟩ := down tr i hx
  exact liftTrans (ordMember ok (i := x) hx).1

omit [Nonempty W] in
private theorem uncountable [Nonempty U] (H : modelsZF (rel U))
    (tr : Core.transitiveClass Vmem W) (i : W ⊆ U) {k : W}
    (hk : Inaccessible (rel W) k) :
    ∃ w, Omega.leastInductive (rel U) w ∧ rel U w (up i k) := by
  obtain ⟨a,ha,ak⟩ := hk.1.2.2
  have ind : Omega.inductiveSet (rel U) (up i a) := by
    constructor
    · obtain ⟨z,hz,v⟩ := ha.1.1
      refine ⟨up i z,hz,?_⟩
      intro x hx
      obtain ⟨x,rfl⟩ := down tr i hx
      exact v x hx
    intro x hx
    obtain ⟨x,rfl⟩ := down tr i hx
    obtain ⟨y,hy,ny⟩ := ha.1.2 x hx
    refine ⟨up i y,hy,?_⟩
    intro t
    constructor
    · intro ht
      obtain ⟨t,rfl⟩ := down tr i ht
      exact ((ny t).mp ht).imp id (congrArg (up i))
    rintro (h|rfl)
    · obtain ⟨t,rfl⟩ := down tr i h
      exact (ny t).mpr (.inl h)
    exact (ny x).mpr (.inr rfl)
  obtain ⟨w,⟨hw,_⟩,_⟩ := omegaExists _ H
  have ord := omegaOrder _ H w hw
  have ow := ordOfTransitiveMembers H ord.1 (fun x hx => (ord.2 x hx).1)
  have ok := liftOrd H tr i hk.1.1.1
  have oa := ordMember ok (i := up i a) ak
  refine ⟨w,hw,?_⟩
  rcases (ordinalComparison _ H w (up i a) ow oa).2.2.2.1.mp (hw.2 _ ind) with h|h
  · exact ok.1 (up i a) ak w h
  rw [h]
  exact ak

theorem preservation : Expected.preservation.{u} := by
  intro W _ P R o k G pos gen hk hp U
  obtain ⟨model,i,_⟩ := Forcing.preservation W _ _ _ _ pos gen
  have : Nonempty U := ⟨up i k⟩
  have H : modelsZF (rel U) := fun σ hs => model.2.2 σ (Set.mem_insert_of_mem _ hs)
  have ac : Core.satisfies (rel U) Core.choiceAx default := model.2.2 _ (Set.mem_insert _ _)
  obtain ⟨tr,Z⟩ := groundZF W pos.1
  have tab (a : W) (ha : rel W a k) :=
    tables Z (choiceGround pos.1) hk (smallOrdinal Z (choiceGround pos.1) hk ha) hp
  refine ⟨i,?_,?_⟩
  · apply sufficient H ac (liftOrd H tr i hk.1.1.1) (uncountable H tr i hk)
    intro a ha v φ D
    obtain ⟨a,rfl⟩ := down tr i (a := k) ha
    obtain ⟨d,s,t⟩ := tab a ha
    obtain ⟨b,hb,bound⟩ := (profiles pos gen hk t i v φ).2
    refine ⟨up i b,hb,?_⟩
    intro y hy unique
    obtain ⟨y,rfl⟩ := down tr i (a := k) hy
    apply bound y hy
    intro z hz same
    have eq : up i y = up i z := by
      apply unique (up i z) hz
      intro x hx
      obtain ⟨x,rfl⟩ := down tr i hx
      exact same x hx
    exact Subtype.ext (congrArg (fun t : U => t.val) eq)
  intro a ha
  obtain ⟨d,s,t⟩ := tab a ha
  refine ⟨d,s,t,?_⟩
  intro z _
  obtain ⟨w,_,hw⟩ := hk.1.2.2
  obtain ⟨r,hr,e⟩ := (profiles pos gen hk t i z (Core.mem 1 0)).1 w hw
  exact ⟨r,hr,fun x hx => (memReal (rel U) 1 0 ![z,up i x,up i w]).symm.trans (e x hx)⟩


open private useOne oneReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names

/-- The bound by the full power set of a × P applies to the actual
Kuratowski names with checked first coordinates. We allow arbitrary
positive sections, including the antichains of Nice.result. -/
theorem niceNameInjection (H : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    (tab : Tables E k P a d s) (l : laws E N) (o X : A)
    (shape : ∀ n, E n X → ∀ z, E z n →
      ∃ x, E x a ∧ ∃ c, check E N o x c ∧ ∃ q, E q P ∧ kuratowski E c q z) :
    injectsInto E X s := by
  let D := fun n x q => ∃ c, check E N o x c ∧ graphValue E n c q
  let entry := fun {α : Type} (w n x q : α) =>
    Core.exist (useOne N.checkF (some w) (some x) v0 ⊓ Core.eval (some n) v0 (some q))
  have real {α : Type} (w n x q : α) (v : α → A) :
      @Formula.Realize L A (Core.interpret E) α (entry w n x q) v ↔
        ∃ c, check E N (v w) (v x) c ∧ graphValue E (v n) c (v q) := by
    let _ := Core.interpret E
    simp only [entry,existClause,Formula.realize_inf,oneReal,realEval,Option.elim,check]
  let F : Form (Option (Option (Fin 3))) :=
    Core.ball (↑₂ 0) (Core.ball (↑₃ 1) ((Core.eval v2 v1 v0).iff
      (entry (↑₄ 2) v3 v1 v0)))
  let R' := fun n t => ∀ x, E x a → ∀ q, E q P → (graphValue E t x q ↔ D n x q)
  have spec (n t) : instanceRel E F ![a,P,o] n t ↔ R' n t := by
    let _ := Core.interpret E
    simp only [instanceRel,Core.satisfies,F,Core.ball,univClause,Formula.realize_imp,
      Formula.realize_iff,memReal,realEval,real,Option.elim]
    rfl
  have ex (n) (_ : E n X) : ∃ t, E t s ∧ R' n t := by
    obtain ⟨t,ht⟩ := cut H d (fun z => ∃ x q, kuratowski E x q z ∧ D n x q) (k := 2)
      (Core.exist (Core.exist (Core.pair v1 v0 v2 ⊓ entry (↑₃ 0) (↑₃ 1) v1 v0))) ![o,n] (by
        intro z
        let _ := Core.interpret E
        simp only [Core.satisfies,existClause,Formula.realize_inf,Hartogs.rp,real,Option.elim]
        rfl)
    refine ⟨t,(tab.2.1 t).mpr fun z hz => ((ht z).mp hz).1,?_⟩
    intro x hx q hq
    constructor
    · rintro ⟨z,hz,b⟩
      obtain ⟨x',q',b',u'⟩ := ((ht z).mp hz).2
      obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ b b').mp rfl
      exact u'
    intro h
    obtain ⟨z,b,_⟩ := pairExists E H x q
    exact ⟨z,(ht z).mpr ⟨(tab.1 z).mpr ⟨x,hx,q,hq,b⟩,x,q,b,h⟩,b⟩
  obtain ⟨g,gg,hg⟩ := Arithmetic.uniform H ac X s R' F ![a,P,o] spec ex
  have sub (n m t) (v : graphValue E g n t) (w : graphValue E g m t) : setIncl E n m := by
    intro z hz
    obtain ⟨x,hx,c,hc,q,hq,b⟩ := shape n ((gg.1.1 n).mpr ⟨t,v⟩) z hz
    obtain ⟨c',hc',r,hr,b'⟩ := ((hg m t w).2 x hx q hq).mp
      (((hg n t v).2 x hx q hq).mpr ⟨c,hc,z,hz,b⟩)
    obtain rfl := ((l.2.2.1 o).1 x).unique hc hc'
    rwa [(pairExists E H c q).unique b b']
  exact ⟨g,gg,fun n t v => (hg n t v).1,fun n m t v w =>
    extSet H fun z => ⟨sub n m t v w z,sub m n t w v z⟩⟩

end PC2D1.FND06.SmallForcing
