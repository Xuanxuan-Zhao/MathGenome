import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MASecondNames
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Iterations
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.DenseEmbedding
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02.MASecondNames
open Core Core.Forcing Core.Names Core.Iterations Core.Reduction
open Iterations.Verification NameProof
open private memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realEval realRestr from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private pairReal useOne oneReal unfoldName from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names

local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "up2" x:max => some (some x)
local notation "up4" x:max => some (some (some (some x)))
variable {A : Type w} [Nonempty A] {E : A → A → Prop}
  {P R B U V b j f I J q d W Z : A} {C : Atomic.Codes}
set_option maxHeartbeats 800000

private theorem coordinateName (H : modelsZF E) {c : ClassRec.Rel 1}
    (tr : translates E P U (graphValue E f) (trName E c f))
    (coord : ∀ u, E u U → ∃! x, graphValue E u b x)
    (names : ∀ u x, E u U → graphValue E u b x → isName E P x) :
    ∃ n, isName E U n ∧ ∀ y u, graphValue E n y u ↔
      E u U ∧ ∃ x, graphValue E u b x ∧ trName E c f x y := by
  let φ : ClassRec.Rel 2 := exist (exist (Core.eval v3 (up4 0) v1 ⊓
    (useOne c (up4 1) v1 v0 ⊓ Core.pair v0 v3 v2)))
  have law (u z) : instanceRel E φ ![b,f] u z ↔
      ∃ x y, graphValue E u b x ∧ trName E c f x y ∧ kuratowski E y u z := by
    let _ := interpret E
    simp only [φ,instanceRel,Core.satisfies,existClause,Formula.realize_inf,
      realEval,oneReal,pairReal,Option.elim]
    rfl
  obtain ⟨n,hn,_⟩ := exactImage E H φ ![b,f] U (by
    intro u hu
    simp only [law]
    obtain ⟨x,hx,_⟩ := coord u hu
    obtain ⟨y,hy,_⟩ := tr.1 x
    obtain ⟨z,hz,_⟩ := pairExists E H y u
    refine ⟨z,⟨x,y,hx,hy,hz⟩,?_⟩
    rintro t ⟨a,l,ha,hl,ht⟩
    obtain rfl := (coord u hu).unique hx ha
    obtain rfl := (tr.1 x).unique hy hl
    exact (pairExists E H y u).unique ht hz)
  refine ⟨n,(unfoldName H U n).mpr ?_,?_⟩
  · intro z hz
    obtain ⟨u,hu,h⟩ := (hn z).mp hz
    obtain ⟨x,y,hx,hy,l⟩ := (law u z).mp h
    exact ⟨y,(tr.2 x y (names u x hu hx) hy).1,u,hu,l⟩
  intro y u
  constructor
  · rintro ⟨z,hz,k⟩
    obtain ⟨v,hv,h⟩ := (hn z).mp hz
    obtain ⟨x,t,hx,ht,l⟩ := (law v z).mp h
    obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ k l).mp rfl
    exact ⟨hv,x,hx,ht⟩
  rintro ⟨hu,x,hx,hy⟩
  obtain ⟨z,l,_⟩ := pairExists E H y u
  exact ⟨z,(hn z).mpr ⟨u,hu,(law u z).mpr ⟨x,y,hx,hy,l⟩⟩,l⟩

private def joinsAt (E : A → A → Prop) (b a h : A) :=
  ∃ p x, kuratowski E p x a ∧ Omega.appended E p b x h

private theorem successorMap (H : modelsZF E) (pre : isPreorder E W Z)
    (step : Core.Iterations.successor E C P R B q d b W Z) :
    ∃ I J e, Core.TwoStep.Iteration E C P R q d B I J ∧ Core.Dense.Emb E I J W Z e ∧
      (∀ h, E h W → ∃ a, graphValue E e a h) ∧
      ∀ a h, graphValue E e a h → joinsAt E b a h := by
  obtain ⟨I,J,it,forward,rev,ord⟩ := step
  let φ : ClassRec.Rel 2 := Core.mem v0 (up2 0) ⊓
    exist (exist (Core.pair v1 v0 v3 ⊓ univ
      ((Core.mem v0 v3).iff ((Core.mem v0 v2) ⊔
        (Core.pair (some (up4 1)) v1 v0)))))
  have law (a h) : instanceRel E φ ![W,b] a h ↔ E h W ∧ joinsAt E b a h := by
    let _ := interpret E
    simp only [φ,instanceRel,Core.satisfies,existClause,Formula.realize_inf,
      pairReal,memReal,univClause,Formula.realize_iff,Formula.realize_sup,Option.elim]
    rfl
  obtain ⟨e,⟨fn,he⟩,_⟩ := exactGraph E H φ ![W,b] I (by
    intro a ha
    simp only [law]
    exact forward a ha)
  have link (a h) := (he a h).trans (and_congr_right' (law a h))
  have onto (h) (hh : E h W) : ∃ a, graphValue E e a h := by
    obtain ⟨a,⟨ha,l⟩,_⟩ := rev h hh
    exact ⟨a,(link a h).mpr ⟨ha,hh,l⟩⟩
  refine ⟨I,J,e,it,⟨it.pre,pre,fn,fun {_ _} m => ((link _ _).mp m).2.1,?_,?_⟩,
    onto,fun a h m => ((link a h).mp m).2.2⟩
  · intro a h t u m n
    obtain ⟨ha,hh,l⟩ := (link a h).mp m
    obtain ⟨ht,hu,k⟩ := (link t u).mp n
    exact ord a h t u ha hh ht hu l k
  · intro h hh
    obtain ⟨a,l⟩ := onto h hh
    exact ⟨a,h,l,pre.2.2.1 h hh⟩

theorem generators : Specs.JointFoundations.FND02.MASecondNames.generators_type.{w} := by
  intro A _ E H ac C valid k Q S T F ord data sys fac res b j P R B U V D q d
    bk next jk sb sk hq hd f r proj _ hr c tr
  let ctx : Context E C false k Q S T F := ⟨H,ac,valid,ord,data,sys,fac⟩
  obtain ⟨W,Z,L,sj⟩ := sys.full j jk
  obtain ⟨I,J,e,it,emb,onto,link⟩ := successorMap H (res.pre _ _ _ _ sj).1
    (res.step _ _ _ _ _ _ _ _ _ _ sb sj next hq hd)
  obtain ⟨g,s,pr,_,hs,_,pres⟩ := res.project _ _ _ _ _ _ _ _ sj sk jk
  have coord (u) (hu : E u U) := (ctx.fn sk hu).1.2 b bk
  obtain ⟨n,nm,entries⟩ := coordinateName H tr coord (by
    intro u x hu hx
    obtain ⟨z,_,hz,hB,_⟩ := ctx.atCoordinate sb sk bk hq hu
    obtain rfl := (coord u hu).unique hx hz
    exact it.names _ hB)
  refine ⟨I,J,n,it,nm,?_⟩
  intro G gen
  let K := back E e (direct E s G)
  obtain ⟨_,_,dense⟩ := Dense.ground.{w}
  have kg : genericOver E I J K :=
    ((dense E H I J W Z e emb).2.1 _ (pres.2.2 G gen).1).1
  have pg := ((Iterations.preservation H (res.pre _ _ _ _ sb).1
    (res.pre _ _ _ _ sk).1 proj).2.2 G gen).1
  have bj : E b j := (next b).mpr (.inr rfl)
  have incl : setIncl E b j := fun t ht => (next t).mpr (.inl ht)
  have readEntry {a h u p x} (m : graphValue E s u h) (l : graphValue E e a h)
      (pair : kuratowski E p x a) : graphValue E r u p ∧ graphValue E u b x := by
    obtain ⟨v,y,t,app⟩ := link a h l
    obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ pair t).mp rfl
    have ha := (emb.fn.1.1 a).mpr ⟨h,l⟩
    obtain ⟨w,z,t',hw,_⟩ := (it.cond a).mp ha
    obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ pair t').mp rfl
    obtain ⟨hp,hx⟩ := splitAppend H (ctx.fn sb hw) app
    obtain ⟨hu,rest⟩ := (hs u h).mp m
    exact ⟨(hr u p).mpr ⟨hu,through H incl rest hp⟩,((subValue H rest).mp hx).2⟩
  have pick (u) (gu : u ∈ G) : ∃ a ∈ K, ∃ p x, kuratowski E p x a ∧
      graphValue E r u p ∧ graphValue E u b x := by
    obtain ⟨h,m⟩ := (pr.res.1.1 u).mp (gen.1.1 u gu)
    obtain ⟨a,l⟩ := onto h ((pr.onto h).mpr ⟨u,m⟩)
    obtain ⟨p,x,t,_⟩ := link a h l
    exact ⟨a,⟨h,⟨u,gu,m⟩,l⟩,p,x,t,readEntry m l t⟩
  refine ⟨K,kg,Set.ext ?_,?_⟩
  · intro p
    constructor
    · rintro ⟨hp,a,⟨h,⟨u,gu,m⟩,l⟩,_,v,x,t,le⟩
      exact pg.1.2.2.1 v ⟨u,gu,(readEntry m l t).1⟩ p hp le
    · rintro ⟨u,gu,m⟩
      obtain ⟨a,ka,v,x,t,m',_⟩ := pick u gu
      obtain rfl := (proj.res.1.2 u (gen.1.1 u gu)).unique m m'
      have hp := (proj.onto p).mpr ⟨u,m⟩
      exact ⟨hp,a,ka,kg.1.1 a ka,p,x,t,(res.pre _ _ _ _ sb).1.2.2.1 p hp⟩
  · intro y
    constructor
    · rintro ⟨u,gu,l⟩
      obtain ⟨hu,x,hx,xy⟩ := (entries y u).mp l
      obtain ⟨a,ka,p,z,t,_,hz⟩ := pick u gu
      obtain rfl := (coord u hu).unique hx hz
      exact ⟨a,ka,p,x,t,xy⟩
    · rintro ⟨a,⟨h,⟨u,gu,m⟩,l⟩,p,x,t,xy⟩
      exact ⟨u,gu,(entries y u).mpr ⟨gen.1.1 u gu,x,(readEntry m l t).2,xy⟩⟩

end JointFoundations.FND02.MASecondNames
