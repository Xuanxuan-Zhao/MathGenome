import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_05
import Mathlib.ModelTheory.Ultraproducts
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.CHFragments
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SmallGround
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Cohen
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_06
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02.CHFragments
open Core Core.Names Core.Forcing ExtensionProof
open Specs.JointFoundations.FND02.CHFragments
open private consequence from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_01

variable {A : Type w} [Nonempty A] {E : A → A → Prop}

theorem existsGround (Z : ∀ σ ∈ ZFC, satisfies E σ default)
    (T : Finset L.Sentence) (ht : (T : L.Theory) ⊆ ZFC) : ∃ U, groundFor E T U := by
  classical
  obtain ⟨o,U,ho,ne,tr,i,h⟩ := smallGround E Z T.toList
    (fun σ hs => .inr (Z σ (ht (Finset.mem_toList.mp hs))))
  exact ⟨U,ne,tr,⟨o,ho,i⟩,fun σ hs => h σ (Finset.mem_toList.mpr hs)⟩

private def tests : L.Sentence :=
  choiceAx.imp (Core.exist (Core.omegaTwo none) ⊓ (CollapseProof.buildSentence ⊓ Cohen.InternalF))

private theorem testsValid : Core.entails ZF tests := by
  apply consequence.{0}
  intro M _ F H
  let _ := interpret F
  apply Formula.realize_imp.mpr
  intro ac
  apply Formula.realize_inf.mpr
  obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists F H
  obtain ⟨_,a,b,ha,hb,_⟩ := firstUncountables F H ac o ho
  refine ⟨(existClause _ _).mpr ⟨b,?_⟩,Formula.realize_inf.mpr ⟨?_,?_⟩⟩
  · exact (successorRealize F (fun i : Option Empty => i.elim b default) none none).2.2.mpr
      ⟨a,⟨o,ho,ha⟩,hb⟩
  · exact CollapseProof.availReal.mpr (collapseInternal F H)
  · exact (Cohen.rInternal default).mpr
      ⟨Cohen.ground F H ac,fun _ _ _ _ _ _ _ _ => Cohen.denseTests H ac⟩

def available {M : Type w} (F : M → M → Prop) :=
  ∀ positive : Bool, ∃ P R top, forcingData F positive P R top ∧ isForcing F P R top

theorem forcingSupport :
    ∃ T : Finset L.Sentence, (T : L.Theory) ⊆ ZFC ∧
      ∀ {M : Type w} [Nonempty M] (F : M → M → Prop),
        (∀ σ ∈ T, satisfies F σ default) → available F := by
  classical
  obtain ⟨S,hs,k⟩ := finite_consequence ZF tests testsValid
  refine ⟨insert choiceAx S,?_,?_⟩
  · exact fun σ h => (memZFC σ).mpr ((Finset.mem_insert.mp h).imp id (@hs σ))
  intro M _ F H
  let _ := interpret F
  let _ : M ⊨ (S : L.Theory) := ⟨fun σ h => H σ (Finset.mem_insert_of_mem h)⟩
  have ac := H choiceAx (Finset.mem_insert_self ..)
  have h := entailsAt (S : L.Theory) tests (default : Empty → M) k
  unfold tests at h
  obtain ⟨e,c⟩ := Formula.realize_inf.mp (Formula.realize_imp.mp h ac)
  obtain ⟨d,f⟩ := Formula.realize_inf.mp c
  obtain ⟨b,hb⟩ := (existClause _ _).mp e
  obtain ⟨a,⟨o,ho,ha⟩,ab⟩ :=
    (successorRealize F (fun i : Option Empty => i.elim b default) none none).2.2.mp hb
  intro positive
  cases positive with
  | true =>
    obtain ⟨s,l,P,R,t,hp⟩ := CollapseProof.availReal.mp d ac o a ho ha
    exact ⟨P,R,t,⟨o,a,s,l,ho,ha,hp⟩,hp.2.2.2.2.2.1⟩
  | false =>
    have g := ((Cohen.rInternal (E := F) default).mp f).1
    obtain ⟨n,z,t,X,B,P,R,hp⟩ := g.1 b
    exact ⟨P,R,z,⟨b,n,t,X,B,⟨a,⟨o,ho,ha⟩,ab⟩,hp⟩,(g.2 _ _ _ _ _ _ _ _ hp).1⟩


open NameProof
open private pairUp graphUp graphDown from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names

omit [Nonempty A] in
theorem forcingUp {U : A} (tr : Core.transSet E U) {P R t : Elem E U}
    (h : isForcing (inner E U) P R t) : isForcing E P.val R.val t.val := by
  let lift (p) (hp : E p P.val) : Elem E U := ⟨p,tr _ P.property _ hp⟩
  have down (p q : Elem E U) (s : stronger E R.val p.val q.val) :
      stronger (inner E U) R p q := by
    obtain ⟨_,_,k⟩ := graphDown tr (x := R) s
    exact k
  obtain ⟨⟨⟨⟨a,ha⟩,rel,refl,comp⟩,anti⟩,ht,g⟩ := h
  refine ⟨⟨⟨⟨a.val,ha⟩,?_,?_,?_⟩,?_⟩,ht,?_⟩
  · intro z hz
    obtain ⟨q,hq,p,hp,k⟩ := rel ⟨z,tr _ R.property _ hz⟩ hz
    exact ⟨q.val,hq,p.val,hp,pairUp tr k⟩
  · exact fun p hp => graphUp tr (refl (lift p hp) hp)
  · intro r q p hr hq hp u v
    exact graphUp tr (comp (lift r hr) (lift q hq) (lift p hp) hr hq hp
      (down _ _ u) (down _ _ v))
  · intro p q hp hq u v
    exact congrArg Subtype.val (anti (lift p hp) (lift q hq) hp hq (down _ _ u) (down _ _ v))
  · exact fun p hp => graphUp tr (g (lift p hp) hp)

open private relationOf dcReal realPair from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_02
open private cut indBy nextEq voidEq closeNext realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open Omega
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "v5" => some (some (some (some (some none))))
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))
local notation "↑₄" x:max => some (some (some (some x)))
local notation "↑₆" x:max => some (some (some (some (some (some x)))))
local notation "↑₇" x:max => some (some (some (some (some (some (some x))))))

private def meetAt (E : A → A → Prop) (U P R f i q : A) :=
  ∀ D, E D U → graphValue E f D i → dense E P R D → E q D

private def move (E : A → A → Prop) (U P R f x y : A) :=
  ∃ i p j q, kuratowski E i p x ∧ kuratowski E j q y ∧ nextSet E i j ∧
    stronger E R q p ∧ meetAt E U P R f i q

private def moveCode : Form (Option (Option (Fin 4))) :=
  exist (exist (exist (exist (Core.pair v3 v2 v5 ⊓ Core.pair v1 v0 v4 ⊓
    Core.successor v3 v1 ⊓ Core.eval (↑₆ 2) v0 v2 ⊓
    ball (↑₆ 0) ((Core.eval (↑₇ 3) v0 v4).imp
      ((CollapseProof.denseF (↑₇ 1) (↑₇ 2) v0).imp (Core.mem v1 v0)))))))

private theorem moveReal (U P R f x y : A) :
    instanceRel E moveCode ![U,P,R,f] x y ↔ move E U P R f x y := by
  let _ := interpret E
  simp only [instanceRel,Core.satisfies,moveCode,move,Core.successor,Core.ball,meetAt,stronger,
    nextSet,existClause,univClause,Formula.realize_inf,Formula.realize_imp,Formula.realize_iff,
    Formula.realize_sup,realPair,realEval,CollapseProof.denseReal,memReal,eqReal,Option.elim,and_assoc]
  rfl

private def stage (E : A → A → Prop) (g i p : A) :=
  ∃ x, graphValue E g i x ∧ kuratowski E i p x

private def stageF {α : Type} (g i p : α) :=
  exist (Core.eval (some g) (some i) v0 ⊓ Core.pair (some i) (some p) v0)

private theorem stageReal {α : Type} (g i p : α) (v : α → A) :
    @Formula.Realize L A (interpret E) α (stageF g i p) v ↔ stage E (v g) (v i) (v p) := by
  let _ := interpret E
  simp only [stageF,stage,existClause,Formula.realize_inf,realEval,realPair,Option.elim]

set_option maxHeartbeats 800000 in
private theorem sequenceExists (H : modelsZF E) (ac : satisfies E choiceAx default)
    {U P R t o f : A} (ho : leastInductive E o)
    (inj : ∀ x y z, graphValue E f x z → graphValue E f y z → x = y)
    (po : isForcing E P R t) {start : A} (hs : E start P) :
    ∃ g, (∃ z, E z o ∧ stage E g z start) ∧ (∀ i, E i o → ∃! p, stage E g i p) ∧
      (∀ i p, E i o → stage E g i p → E p P) ∧
      ∀ i j p, E i o → nextSet E i j → stage E g i p →
        ∃ q, stage E g j q ∧ stronger E R q p ∧ meetAt E U P R f i q := by
  obtain ⟨X,hX,_⟩ := existsProduct E H o P
  obtain ⟨T,rel,hT⟩ := relationOf H X X _ _ _ (moveReal (E := E) U P R f)
  have serial (x) (hx : E x X) : ∃ y, E y X ∧ graphValue E T x y := by
    obtain ⟨i,hi,p,hp,k⟩ := (hX x).mp hx
    obtain ⟨j,hj,s⟩ := ho.1.2 i hi
    have pick : ∃ q, E q P ∧ stronger E R q p ∧ meetAt E U P R f i q := by
      by_cases d : ∃ D, E D U ∧ graphValue E f D i ∧ dense E P R D
      · obtain ⟨D,_,v,h⟩ := d
        obtain ⟨q,hq,r⟩ := h.2 p hp
        exact ⟨q,h.1 q hq,r,fun D' _ v' _ => inj D D' i v v' ▸ hq⟩
      exact ⟨p,hp,po.1.1.2.2.1 p hp,fun D a b c => (d ⟨D,a,b,c⟩).elim⟩
    obtain ⟨q,hq,r,m⟩ := pick
    obtain ⟨y,l,_⟩ := pairExists E H j q
    have hy := (hX y).mpr ⟨j,hj,q,hq,l⟩
    exact ⟨y,hy,(hT x y).mpr ⟨hx,hy,i,p,j,q,k,l,s,r,m⟩⟩
  obtain ⟨z,hz,vz⟩ := ho.1.1
  obtain ⟨a,k,_⟩ := pairExists E H z start
  have ha := (hX a).mpr ⟨z,hz,start,hs,k⟩
  obtain ⟨g,hg,⟨u,_,vu,gu⟩,step⟩ :=
    dcReal.mp (acImpliesDC E H ac) o ho X T ⟨⟨a,ha⟩,rel,serial⟩ a ha
  rw [voidEq H vu vz] at gu
  have adv (i j p) (hi : E i o) (s : nextSet E i j) (h : stage E g i p) :
      ∃ q, stage E g j q ∧ stronger E R q p ∧ meetAt E U P R f i q := by
    obtain ⟨x,gx,kx⟩ := h
    obtain ⟨l,_,sl,b,_,y,_,gb,gy,r⟩ := step i hi
    rw [(hg.1.2 i hi).unique gb gx] at r
    obtain ⟨_,_,i',p',j',q,k',ky,s',rq,m⟩ := (hT x y).mp r
    obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ kx k').mp rfl
    rw [nextEq H sl s] at gy
    rw [nextEq H s' s] at ky
    exact ⟨q,⟨y,gy,ky⟩,rq,m⟩
  have ex : ∀ i, E i o → ∃ p, stage E g i p := by
    refine indBy H ho (fun i => ∃ p, stage E g i p) (k := 1) (exist (stageF (↑₂ 0) v1 v0)) ![g] ?_ ?_ ?_
    · intro i
      let _ := interpret E
      simp only [Core.satisfies,existClause,stageReal,Option.elim]
      rfl
    · intro i vi
      rw [voidEq H vi vz]
      exact ⟨start,a,gu,k⟩
    · rintro i j hi s ⟨p,hp⟩
      obtain ⟨q,hq,_⟩ := adv i j p hi s hp
      exact ⟨q,hq⟩
  refine ⟨g,⟨z,hz,a,gu,k⟩,?_,?_,adv⟩
  · intro i hi
    obtain ⟨p,hp⟩ := ex i hi
    refine ⟨p,hp,?_⟩
    rintro q ⟨x,gx,kx⟩
    obtain ⟨y,gy,ky⟩ := hp
    rw [(hg.1.2 i hi).unique gx gy] at kx
    exact ((pairEquality E H _ _ _ _ _ _ kx ky).mp rfl).2
  · rintro i p hi ⟨x,gx,kx⟩
    obtain ⟨_,_,_,b,hb,_,_,gb,_⟩ := step i hi
    rw [(hg.1.2 i hi).unique gb gx] at hb
    obtain ⟨_,_,q,hq,kq⟩ := (hX x).mp hb
    exact ((pairEquality E H _ _ _ _ _ _ kq kx).mp rfl).2 ▸ hq

private theorem pathMono (H : modelsZF E) {o P R t g U f : A}
    (ho : leastInductive E o) (po : isForcing E P R t)
    (tot : ∀ i, E i o → ∃! p, stage E g i p)
    (memP : ∀ i p, E i o → stage E g i p → E p P)
    (adv : ∀ i j p, E i o → nextSet E i j → stage E g i p →
        ∃ q, stage E g j q ∧ stronger E R q p ∧ meetAt E U P R f i q)
    (i p : A) (hi : E i o) (hp : stage E g i p) :
    ∀ j, E j o → E i j → ∀ q, stage E g j q → stronger E R q p := by
    have comp := po.1.1.2.2.2
    refine indBy H ho (fun j => E i j → ∀ q, stage E g j q → stronger E R q p) (k := 4)
      ((Core.mem (some 0) v0).imp (univ ((stageF (↑₂ 1) v1 v0).imp
        (Core.eval (↑₂ 2) v0 (↑₂ 3))))) ![i,g,R,p] ?_ ?_ ?_
    · intro j
      let _ := interpret E
      simp only [Core.satisfies,Formula.realize_imp,univClause,memReal,stageReal,realEval,Option.elim]
      rfl
    · exact fun z vz iz => (vz i iz).elim
    intro j l hj s ih il q hq
    obtain ⟨r,hr,_⟩ := tot j hj
    obtain ⟨b,hb,br,_⟩ := adv j l r hj s hr
    have hl := closeNext H ho.1 hj s
    rw [(tot l hl).unique hb hq] at br
    rcases (s i).mp il with ij|e
    · exact comp q r p (memP _ _ hl hq) (memP _ _ hj hr) (memP _ _ hi hp) br (ih ij r hr)
    subst j
    rw [(tot i hi).unique hr hp] at br
    exact br

/-- Rasiowa–Sikorski inside the copy, with a slot for each ground dense set. -/
theorem internalGenericThrough (H : modelsZF E) (ac : satisfies E choiceAx default)
    {U P R t : A} (ct : atMostCountable E U) (po : isForcing E P R t)
    {start : A} (hs : E start P) :
    ∃ G, E start G ∧ isGeneric E U P R G := by
  obtain ⟨o,ho,f,hf,rng,inj⟩ := ct
  obtain ⟨g,⟨z₀,hz₀,st⟩,tot,memP,adv⟩ := sequenceExists (U := U) H ac ho inj po hs
  have comp := po.1.1.2.2.2
  have refl := po.1.1.2.2.1
  have mono := pathMono H ho po tot memP adv
  let F := fun x => ∃ i, E i o ∧ ∃ p, stage E g i p ∧ stronger E R p x
  obtain ⟨G,hG⟩ := cut H P F (k := 3)
    (bex (some 0) (exist (stageF (↑₃ 1) v1 v0 ⊓ Core.eval (↑₃ 2) v0 v2))) ![o,g,R] (by
      intro x
      let _ := interpret E
      simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,memReal,stageReal,
        realEval,Option.elim]
      rfl)
  have sub (p) (hp : E p G) := ((hG p).mp hp).1
  have inclG (i p) (hi : E i o) (hp : stage E g i p) : E p G :=
    (hG p).mpr ⟨memP i p hi hp,i,hi,p,hp,refl p (memP i p hi hp)⟩
  refine ⟨G,inclG z₀ start hz₀ st,⟨sub,?_,?_,?_⟩,?_⟩
  · obtain ⟨z,hz,_⟩ := ho.1.1
    obtain ⟨p,hp,_⟩ := tot z hz
    exact ⟨p,inclG z p hz hp⟩
  · intro p hp q hq pq
    obtain ⟨h,i,hi,r,hr,rp⟩ := (hG p).mp hp
    exact (hG q).mpr ⟨hq,i,hi,r,hr,comp r p q (memP i r hi hr) h hq rp pq⟩
  · intro p hp q hq
    obtain ⟨a,i,hi,r,hr,rp⟩ := (hG p).mp hp
    obtain ⟨b,j,hj,s,hs,sq⟩ := (hG q).mp hq
    rcases ((omegaOrder E H o ho).2 i hi).2.2.2.1 j hj with ji|e|ij
    case inr.inr =>
      exact ⟨s,inclG j s hj hs,comp s r p (memP j s hj hs) (memP i r hi hr) a
        (mono i r hi hr j hj ij s hs) rp,sq⟩
    case inr.inl =>
      subst j
      rw [(tot i hi).unique hs hr] at sq
      exact ⟨r,inclG i r hi hr,rp,sq⟩
    · exact ⟨r,inclG i r hi hr,rp,comp r s q (memP i r hi hr) (memP j s hj hs) b
        (mono j s hj hs i hi ji r hr) sq⟩
  · intro D hD d
    obtain ⟨i,fi,_⟩ := hf.1.2 D hD
    have hi := rng D i fi
    obtain ⟨j,hj,s⟩ := ho.1.2 i hi
    obtain ⟨p,hp,_⟩ := tot i hi
    obtain ⟨q,hq,_,meet⟩ := adv i j p hi s hp
    exact ⟨q,inclG j q hj hq,meet D hD fi d⟩

theorem internalGeneric (H : modelsZF E) (ac : satisfies E choiceAx default)
    {U P R t : A} (ct : atMostCountable E U) (po : isForcing E P R t) :
    ∃ G, isGeneric E U P R G := by
  obtain ⟨G,_,gen⟩ := internalGenericThrough H ac ct po po.2.1
  exact ⟨G,gen⟩

open HierarchyProof
open private closedApp closedReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05

/-- Form the set of valuations using the ambient copy's own Replacement. -/
theorem extensionSet (H : modelsZF E) {U G : A} {P R t : Elem E U}
    [Nonempty (Elem E U)] {N : Names.Codes} (l : laws E N) (ev : evaluations E N)
    (tr : Core.transSet E U) (m : laws (inner E U) N) (ab : absolute E N U)
    (po : isForcing E P.val R.val t.val) (fil : isFilter E P.val R.val G) :
    ∃ W, (∀ y, E y W ↔ ∃ x, E x U ∧ name E N P.val x ∧ val E N G x y) ∧
      Core.transSet E W ∧ setIncl E U W ∧ E G W := by
  obtain ⟨D,d⟩ := cut H U (name E N P.val) (k := 1)
    (closedApp N.nameF (some 0) none) ![P.val] (fun _ => closedReal _ _ _ _)
  have vl := l.2.2.2.2.1 G
  obtain ⟨W,w,_⟩ := exactImage E H N.valF (fun _ => G) D (fun x _ => vl.1 x)
  have spec (y) : E y W ↔ ∃ x, E x U ∧ name E N P.val x ∧ val E N G x y := by
    rw [w]
    simp only [d,and_assoc]
    rfl
  have e := ev.2.2.1 P.val R.val t.val G po fil
  refine ⟨W,spec,?_,?_,?_⟩
  · intro y hy z hz
    obtain ⟨x,hx,n,v⟩ := (spec y).mp hy
    obtain ⟨s,⟨p,_,g⟩,vs⟩ := (vl.2 x y v z).mp hz
    obtain ⟨hs,_⟩ := graphDown tr (x := ⟨x,hx⟩) g
    obtain ⟨a,ha,k⟩ := g
    obtain ⟨b,nb,c,_,bc⟩ := (l.2.1 P.val x).mp n a ha
    have sb := ((pairEquality E H _ _ _ _ _ _ k bc).mp rfl).1
    exact (spec z).mpr ⟨s,hs,sb.symm ▸ nb,vs⟩
  · intro x hx
    obtain ⟨y,cy,_⟩ := (m.2.2.1 t).1 ⟨x,hx⟩
    have c := (ab.2.1 t ⟨x,hx⟩ y).mp cy
    exact (spec x).mpr ⟨y.val,y.property,ev.1 _ _ po.2.1 _ _ c,e.1 _ _ c⟩
  · obtain ⟨y,gy,_⟩ := (m.2.2.2.1 t).1 P
    have g := (ab.2.2.1 t P y).mp gy
    exact (spec G).mpr ⟨y.val,y.property,ev.2.1 _ _ po.2.1 _ g,e.2 _ g⟩

/-- A standard finite support for the name and valuation laws. -/
private theorem supportFor (s : L.Sentence)
    (valid : ∀ {M : Type w} [Nonempty M] (F : M → M → Prop),
      modelsZF F → satisfies F s default) :
    ∃ S : Finset L.Sentence, (S : L.Theory) ⊆ ZF ∧ Core.entails S s := by
  apply finite_consequence
  apply (Theory.models_iff_not_satisfiable s).mpr
  intro bad
  obtain ⟨B⟩ := (con_iff_model.{w} _).mp ((con_iff_satisfiable _).mpr bad)
  let I : L.Structure B := inferInstance
  let F := fun x y : B => I.RelMap symbol ![x,y]
  have eqn : Core.interpret F = I := by
    apply Structure.ext
    · funext n f
      exact nomatch f
    · funext n r v
      obtain ⟨rfl⟩ := r
      change I.RelMap symbol ![v 0,v 1] = I.RelMap symbol v
      apply congrArg (I.RelMap symbol)
      funext i
      fin_cases i <;> rfl
  have iffSat (q : L.Sentence) : Core.satisfies F q default ↔ B ⊨ q := by
    unfold Core.satisfies
    rw [eqn]
    rfl
  have base : modelsZF F := fun q hq => (iffSat q).mpr
    (Theory.realize_sentence_of_mem (ZF ∪ {s.not}) (Set.mem_union_left _ hq))
  exact (Sentence.realize_not B).mp (Theory.realize_sentence_of_mem (ZF ∪ {s.not})
    (Set.mem_union_right _ (Set.mem_singleton _))) ((iffSat s).mp (valid F base))


/-- The extension is constructed for either order and any additional finite
ground requirements, even if the ambient membership is ill-founded externally. -/
theorem constructExtensions (extra : Finset L.Sentence) (he : (extra : L.Theory) ⊆ ZFC) :
    ∃ (T : Finset L.Sentence) (N : Names.Codes), extra ⊆ T ∧ (T : L.Theory) ⊆ ZFC ∧
      ∀ {M : Type w} [Nonempty M] (F : M → M → Prop),
        (∀ σ ∈ ZFC, satisfies F σ default) →
        (∃ U, groundFor F T U) ∧
        ∀ U, groundFor F T U → ∀ positive : Bool,
          ∃ (P R t : Elem F U) (G W : M),
            forcingData (inner F U) positive P R t ∧ isForcing F P.val R.val t.val ∧
            isGeneric F U P.val R.val G ∧ laws F N ∧
            (∀ y, F y W ↔ ∃ x, F x U ∧ name F N P.val x ∧ val F N G x y) ∧
            Core.transSet F W ∧ setIncl F U W ∧ F G W := by
  classical
  obtain ⟨N,s,ns⟩ := names.{w}
  obtain ⟨S,sz,ent⟩ := supportFor.{w} s (fun F H =>
    (ns F).1.mpr ⟨((ns F).2 H).1,fun a b => (pairExists F H a b).exists⟩)
  obtain ⟨D,dz,orders⟩ := forcingSupport.{w}
  let T := extra ∪ (D ∪ S)
  have tz : (T : L.Theory) ⊆ ZFC := by
    intro σ h
    rcases Finset.mem_union.mp h with e|ds
    · exact he e
    rcases Finset.mem_union.mp ds with d|r
    · exact dz d
    exact (memZFC σ).mpr (.inr (sz r))
  refine ⟨T,N,Finset.subset_union_left,tz,?_⟩
  intro M _ F Z
  refine ⟨existsGround Z T tz,?_⟩
  rintro U ⟨ne,tr,ct,sat⟩ positive
  let _ : Nonempty (Elem F U) := by
    by_contra h
    exact ne fun x hx => h ⟨⟨x,hx⟩⟩
  let B := inner F U
  let _ := Core.interpret B
  let _ : Elem F U ⊨ (S : L.Theory) := ⟨fun σ h =>
    sat σ (Finset.mem_union_right _ (Finset.mem_union_right _ h))⟩
  have sm : satisfies B s default := entailsAt (S : L.Theory) s (default : Empty → Elem F U) ent
  have H : modelsZF F := fun σ h => Z σ ((memZFC σ).mpr (.inr h))
  have ac := Z _ ((memZFC _).mpr (.inl rfl))
  obtain ⟨l,ev,ab⟩ := (ns F).2 H
  obtain ⟨P,R,t,data,ord⟩ := orders B
    (fun σ h => sat σ (Finset.mem_union_right _ (Finset.mem_union_left _ h))) positive
  have po := forcingUp tr ord
  obtain ⟨G,gen⟩ := internalGeneric H ac ct po
  obtain ⟨W,w⟩ := extensionSet H (P := P) (R := R) (t := t) l ev tr
    (((ns B).1.mp sm).1) (ab U tr sm) po gen.1
  exact ⟨P,R,t,G,W,data,po,gen,l,w⟩


/-- Uniformity in the name codes lets finite lists use a common extension. -/
def transfers (positive : Bool) (σ : L.Sentence) : Prop :=
  ∃ T : Finset L.Sentence, (T : L.Theory) ⊆ ZFC ∧
    ∀ {M : Type w} [Nonempty M] (F : M → M → Prop),
      (∀ τ ∈ ZFC, satisfies F τ default) →
      ∀ U, groundFor F T U → ∀ (P R t : Elem F U) (G W : M) (N : Names.Codes),
        forcingData (inner F U) positive P R t → isForcing F P.val R.val t.val →
        isGeneric F U P.val R.val G → laws F N →
        (∀ y, F y W ↔ ∃ x, F x U ∧ name F N P.val x ∧ val F N G x y) →
        Core.transSet F W → setIncl F U W → F G W →
        Core.inside F {x | F x W} σ default

omit [Nonempty A] in
theorem restrictGround {U : A} {S T : Finset L.Sentence} (sub : S ⊆ T)
    (h : groundFor E T U) : groundFor E S U :=
  ⟨h.1,h.2.1,h.2.2.1,fun σ hσ => h.2.2.2 σ (sub hσ)⟩

theorem combine (positive : Bool) (Φ : Finset L.Sentence)
    (each : ∀ σ ∈ Φ, transfers.{w} positive σ)
    (sign : transfers.{w} positive (if positive then CH else CH.not)) :
    ∃ T : Finset L.Sentence, (T : L.Theory) ⊆ ZFC ∧
      ∀ {M : Type w} [Nonempty M] (F : M → M → Prop),
        (∀ σ ∈ ZFC, satisfies F σ default) →
        (∃ U, groundFor F T U) ∧ ∀ U, groundFor F T U → outcome F Φ positive U := by
  classical
  let ψ := if positive then CH else CH.not
  let Δ := insert ψ Φ
  have all : ∀ σ : ↥Δ, transfers.{w} positive σ := by
    rintro ⟨σ,h⟩
    rcases Finset.mem_insert.mp h with rfl|h'
    · exact sign
    exact each σ h'
  unfold transfers at all
  choose S hs using all
  let B := Finset.univ.biUnion S
  have bz : (B : L.Theory) ⊆ ZFC := by
    intro τ h
    obtain ⟨σ,_,k⟩ := Finset.mem_biUnion.mp h
    exact (hs σ).1 k
  obtain ⟨T,N,sub,tz,run⟩ := constructExtensions.{w} B bz
  refine ⟨T,tz,?_⟩
  intro M _ F Z
  obtain ⟨ex,go⟩ := run F Z
  refine ⟨ex,?_⟩
  intro U hu
  obtain ⟨P,R,t,G,W,d,o,g,l,v,tr,i,m⟩ := go U hu positive
  have ok (σ : ↥Δ) : Core.inside F {x | F x W} σ.val default :=
    (hs σ).2 F Z U (restrictGround (fun _ h => sub
      (Finset.mem_biUnion.mpr ⟨σ,Finset.mem_univ _,h⟩)) hu) P R t G W N d o g l v tr i m
  exact ⟨P,R,t,G,W,N,d,o,g,l,v,tr,i,m,fun σ h => ok ⟨σ,Finset.mem_insert_of_mem h⟩,
    ok ⟨ψ,Finset.mem_insert_self ..⟩⟩

theorem transfersExtensionality (positive : Bool) : transfers.{w} positive Core.extensionalityAx := by
  refine ⟨∅,by simp,?_⟩
  intro M _ F Z U _ P R t G W _ _ _ _ _ _ tr _ m
  let _ : Nonempty (Elem F W) := ⟨⟨G,m⟩⟩
  have ext := (extensionalitySemantics F).mp
    (Z _ ((memZFC _).mpr (.inr ((memZF _).mpr (.inl rfl)))))
  apply (extensionalitySemantics (inner F W)).mpr
  intro a b h
  exact Subtype.ext (ext _ _ fun x =>
    ⟨fun hx => (h ⟨x,tr _ a.property _ hx⟩).mp hx,
     fun hx => (h ⟨x,tr _ b.property _ hx⟩).mpr hx⟩)

theorem transfersFoundation (positive : Bool) : transfers.{w} positive Core.foundationAx := by
  refine ⟨∅,by simp,?_⟩
  intro M _ F Z U _ P R t G W _ _ _ _ _ _ tr _ m
  let _ : Nonempty (Elem F W) := ⟨⟨G,m⟩⟩
  have reg := (foundationSemantics F).mp
    (Z _ ((memZFC _).mpr (.inr ((memZF _).mpr (by simp)))))
  apply (foundationSemantics (inner F W)).mpr
  rintro a ⟨x,hx⟩
  obtain ⟨b,hb,k⟩ := reg a.val ⟨x.val,hx⟩
  exact ⟨⟨b,tr _ a.property _ hb⟩,hb,fun y => k y.val⟩


theorem transfersEmpty (positive : Bool) : transfers.{w} positive Core.emptySetAx := by
  refine ⟨{Core.emptySetAx},?_,?_⟩
  · rw [Finset.coe_singleton,Set.singleton_subset_iff]
    exact (memZFC _).mpr (.inr ((memZF _).mpr (by simp)))
  intro M _ F _ U hu P R t G W _ _ _ _ _ _ _ inc m
  let _ : Nonempty (Elem F W) := ⟨⟨G,m⟩⟩
  let _ : Nonempty (Elem F U) := ⟨P⟩
  obtain ⟨z,hz⟩ := (emptySetSemantics (inner F U)).mp
    (hu.2.2.2 _ (Finset.mem_singleton_self _))
  apply (emptySetSemantics (inner F W)).mpr
  exact ⟨⟨z.val,inc _ z.property⟩,fun x hx => hz ⟨x.val,hu.2.1 _ z.property _ hx⟩ hx⟩

theorem transfersInfinity (positive : Bool) : transfers.{w} positive Core.infinityAx := by
  refine ⟨{Core.infinityAx},?_,?_⟩
  · rw [Finset.coe_singleton,Set.singleton_subset_iff]
    exact (memZFC _).mpr (.inr ((memZF _).mpr (by simp)))
  intro M _ F _ U hu P R t G W _ _ _ _ _ _ _ inc m
  let _ : Nonempty (Elem F W) := ⟨⟨G,m⟩⟩
  let _ : Nonempty (Elem F U) := ⟨P⟩
  let up : Elem F U → Elem F W := fun x => ⟨x.val,inc _ x.property⟩
  have tr := hu.2.1
  obtain ⟨a,⟨z,hz,vz⟩,next⟩ := (infinitySemantics (inner F U)).mp
    (hu.2.2.2 _ (Finset.mem_singleton_self _))
  apply (infinitySemantics (inner F W)).mpr
  refine ⟨up a,⟨up z,hz,fun x hx => vz ⟨x.val,tr _ z.property _ hx⟩ hx⟩,?_⟩
  intro x hx
  let b : Elem F U := ⟨x.val,tr _ a.property _ hx⟩
  obtain ⟨c,hc,n⟩ := next b hx
  refine ⟨up c,hc,?_⟩
  intro y
  constructor
  · intro h
    rcases (n ⟨y.val,tr _ c.property _ h⟩).mp h with k|k
    · exact .inl k
    exact .inr (Subtype.ext (congrArg (fun u : Elem F U => u.val) k))
  rintro (h|rfl)
  · exact (n ⟨y.val,tr _ b.property _ h⟩).mpr (.inl h)
  exact (n b).mpr (.inr rfl)


theorem transfersPairing (positive : Bool) : transfers.{w} positive Core.pairingAx := by
  refine ⟨{Core.pairingAx},?_,?_⟩
  · rw [Finset.coe_singleton,Set.singleton_subset_iff]
    exact (memZFC _).mpr (.inr ((memZF _).mpr (by simp)))
  intro M _ F Z U hu P R t G W N _ _ gen l v _ _ m
  let _ : Nonempty (Elem F W) := ⟨⟨G,m⟩⟩
  let _ : Nonempty (Elem F U) := ⟨P⟩
  have H : modelsZF F := fun σ h => Z σ ((memZFC σ).mpr (.inr h))
  have tr := hu.2.1
  have twoU := (pairingSemantics (inner F U)).mp
    (hu.2.2.2 _ (Finset.mem_singleton_self _))
  have pairU (a b : Elem F U) : ∃ c : Elem F U, kuratowski F a.val b.val c.val := by
    obtain ⟨s,hs⟩ := twoU a a
    obtain ⟨p,hp⟩ := twoU a b
    obtain ⟨c,hc⟩ := twoU s p
    exact ⟨c,pairUp tr (a := a) (b := b) (z := c) ⟨s,hs,p,hp,hc⟩⟩
  apply (pairingSemantics (inner F W)).mpr
  intro a b
  obtain ⟨x,hx,nx,vx⟩ := (v _).mp a.property
  obtain ⟨y,hy,ny,vy⟩ := (v _).mp b.property
  obtain ⟨r,hr⟩ := gen.1.2.1
  have ru := tr _ P.property r (gen.1.1 r hr)
  obtain ⟨s,ks⟩ := pairU ⟨x,hx⟩ ⟨r,ru⟩
  obtain ⟨p,kp⟩ := pairU ⟨y,hy⟩ ⟨r,ru⟩
  obtain ⟨c,hc⟩ := twoU s p
  have entries (z) : F z c.val ↔ z = s.val ∨ z = p.val := by
    constructor
    · intro h
      exact ((hc ⟨z,tr _ c.property _ h⟩).mp h).imp
        (congrArg Subtype.val) (congrArg Subtype.val)
    rintro (rfl|rfl)
    · exact (hc s).mpr (.inl rfl)
    exact (hc p).mpr (.inr rfl)
  have nc : name F N P.val c.val := by
    apply (l.2.1 _ _).mpr
    intro z hz
    rcases (entries z).mp hz with rfl|rfl
    · exact ⟨x,nx,r,gen.1.1 r hr,ks⟩
    exact ⟨y,ny,r,gen.1.1 r hr,kp⟩
  have vl := l.2.2.2.2.1 G
  obtain ⟨d,vd,_⟩ := vl.1 c.val
  refine ⟨⟨d,(v d).mpr ⟨_,c.property,nc,vd⟩⟩,?_⟩
  intro z
  change F z.val d ↔ _
  rw [vl.2 c.val d vd]
  constructor
  · rintro ⟨u,⟨q,_,e,he,k⟩,vu⟩
    rcases (entries e).mp he with rfl|rfl
    · have ux : u = x := ((pairEquality F H _ _ _ _ _ _ k ks).mp rfl).1
      subst u
      exact .inl (Subtype.ext ((vl.1 x).unique vu vx))
    have uy : u = y := ((pairEquality F H _ _ _ _ _ _ k kp).mp rfl).1
    subst u
    exact .inr (Subtype.ext ((vl.1 y).unique vu vy))
  rintro (rfl|rfl)
  · exact ⟨x,⟨r,hr,s.val,(entries _).mpr (.inl rfl),ks⟩,vx⟩
  exact ⟨y,⟨r,hr,p.val,(entries _).mpr (.inr rfl),kp⟩,vy⟩


open private pairReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names

/-- Separate pairs (i,r) for which r extends both edge labels along
a two-step path from x to i. The parameters are x, P, R. -/
private def unionEntry : Form (Option (Fin 3)) :=
  Core.exist (Core.exist (Core.pair v1 v0 v2 ⊓ Core.mem v0 (some (some (some 1))) ⊓
    Core.exist (Core.exist (Core.exist (
      Core.eval (some (some (some (some (some (some 0)))))) v2 v1 ⊓
      Core.eval v2 v4 v0 ⊓
      Core.eval (some (some (some (some (some (some 2)))))) v3 v1 ⊓
      Core.eval (some (some (some (some (some (some 2)))))) v3 v0)))))

private def pathEntry (E : A → A → Prop) (x P R z : A) :=
  ∃ i r, kuratowski E i r z ∧ E r P ∧ ∃ s p q, graphValue E x s p ∧
    graphValue E s i q ∧ stronger E R r p ∧ stronger E R r q

private theorem entryReal (x P R z : A) :
    satisfies E unionEntry (fun j => j.elim z ![x,P,R]) ↔ pathEntry E x P R z := by
  let _ := interpret E
  simp only [unionEntry,Core.satisfies,existClause,Formula.realize_inf,pairReal,memReal,
    realEval,Option.elim,pathEntry,stronger,and_assoc]
  rfl

private theorem groundUnionName
    (pair : satisfies E pairingAx default) (un : satisfies E unionAx default)
    (pow : satisfies E powerSetAx default) (sep : satisfies E (Core.separation unionEntry) default)
    (x P R : A) : ∃ b, ∀ z, E z b ↔ pathEntry E x P R z := by
  have two := (pairingSemantics E).mp pair
  have join := (unionSemantics E).mp un
  have power := (powerSetSemantics E).mp pow
  have dom (a : A) : ∃ d, ∀ i p, graphValue E a i p → E i d := by
    obtain ⟨b,hb⟩ := join a
    obtain ⟨d,hd⟩ := join b
    refine ⟨d,?_⟩
    rintro i p ⟨z,hz,j,hj,k,_,hk⟩
    exact (hd i).mpr ⟨j,(hb j).mpr ⟨z,hz,(hk j).mpr (.inl rfl)⟩,(hj i).mpr (.inl rfl)⟩
  obtain ⟨a,ha⟩ := dom x
  obtain ⟨b,hb⟩ := join a
  obtain ⟨c,hc⟩ := dom b
  obtain ⟨d,hd⟩ := two c P
  obtain ⟨e,he⟩ := join d
  obtain ⟨f,hf⟩ := power e
  obtain ⟨g,hg⟩ := power f
  obtain ⟨u,hu⟩ := (separationSemantics E unionEntry).mp sep g ![x,P,R]
  refine ⟨u,fun z => (hu z).trans ?_⟩
  rw [entryReal]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨i,r,⟨j,hj,k,hk,hz⟩,hr,s,p,q,xs,⟨l,hl,kl⟩,_⟩ := h
  have ic := hc i q ⟨l,(hb l).mpr ⟨s,ha s p xs,hl⟩,kl⟩
  have ie := (he i).mpr ⟨c,(hd c).mpr (.inl rfl),ic⟩
  have re := (he r).mpr ⟨P,(hd P).mpr (.inr rfl),hr⟩
  apply (hg z).mpr
  intro t ht
  apply (hf t).mpr
  intro v hv
  rcases (hz t).mp ht with rfl|rfl
  · rcases (hj v).mp hv with rfl|rfl <;> exact ie
  rcases (hk v).mp hv with rfl|rfl
  · exact ie
  exact re


theorem childOfName (H : modelsZF E) {N : Names.Codes} (law : laws E N)
    {P x s p : A} (nx : name E N P x) (k : graphValue E x s p) :
    name E N P s ∧ E p P := by
  obtain ⟨z,hz,kz⟩ := k
  obtain ⟨i,ni,r,hr,l⟩ := (law.2.1 P x).mp nx z hz
  obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ kz l).mp rfl
  exact ⟨ni,hr⟩

theorem transfersUnion (positive : Bool) : transfers.{w} positive Core.unionAx := by
  classical
  refine ⟨{pairingAx,unionAx,powerSetAx,Core.separation unionEntry},?_,?_⟩
  · intro σ h
    apply (memZFC σ).mpr
    right
    simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl
    · simp [Core.ZF]
    · simp [Core.ZF]
    · simp [Core.ZF]
    exact .inl (.inr ⟨3,unionEntry,rfl⟩)
  intro M _ F Z U hu P R t G W N _ _ gen l v _ _ m
  let _ : Nonempty (Elem F W) := ⟨⟨G,m⟩⟩
  let _ : Nonempty (Elem F U) := ⟨P⟩
  have H : modelsZF F := fun σ h => Z σ ((memZFC σ).mpr (.inr h))
  have tr := hu.2.1
  have sat := hu.2.2.2
  have two := (pairingSemantics (inner F U)).mp (sat _ (by simp))
  have vl := l.2.2.2.2.1 G
  apply (unionSemantics (inner F W)).mpr
  intro a
  obtain ⟨x,hx,nx,vx⟩ := (v _).mp a.property
  let X : Elem F U := ⟨x,hx⟩
  obtain ⟨b,hb⟩ := groundUnionName (E := inner F U) (sat _ (by simp))
    (sat _ (by simp)) (sat _ (by simp)) (sat _ (by simp)) X P R
  have nb : name F N P.val b.val := by
    apply (l.2.1 _ _).mpr
    intro z hz
    obtain ⟨i,r,k,hr,s,p,q,xs,si,_⟩ := (hb ⟨z,tr _ b.property _ hz⟩).mp hz
    have ns := (childOfName H l nx (graphUp tr xs)).1
    exact ⟨i.val,(childOfName H l ns (graphUp tr si)).1,r.val,hr,pairUp tr k⟩
  obtain ⟨d,vd,_⟩ := vl.1 b.val
  refine ⟨⟨d,(v d).mpr ⟨_,b.property,nb,vd⟩⟩,?_⟩
  intro y
  change F y.val d ↔ _
  rw [vl.2 b.val d vd]
  constructor
  · rintro ⟨i,⟨r,rg,z,hz,k⟩,vi⟩
    obtain ⟨j,u,ku,_,s,p,q,xs,sj,up,uq⟩ := (hb ⟨z,tr _ b.property _ hz⟩).mp hz
    obtain ⟨ij,ru⟩ := (pairEquality F H _ _ _ _ _ _ k (pairUp tr ku)).mp rfl
    subst i r
    have ⟨ns,hp⟩ := childOfName H l nx (graphUp tr xs)
    have hq := (childOfName H l ns (graphUp tr sj)).2
    obtain ⟨c,vc,_⟩ := vl.1 s.val
    refine ⟨⟨c,(v c).mpr ⟨_,s.property,ns,vc⟩⟩,?_,?_⟩
    · exact (vl.2 x a.val vx c).mpr ⟨s.val,⟨p.val,
        gen.1.2.2.1 _ rg _ hp (graphUp tr up),graphUp tr xs⟩,vc⟩
    exact (vl.2 s.val c vc y.val).mpr ⟨j.val,⟨q.val,
      gen.1.2.2.1 _ rg _ hq (graphUp tr uq),graphUp tr sj⟩,vi⟩
  rintro ⟨c,ca,yc⟩
  obtain ⟨s,⟨p,pg,xs⟩,vs⟩ := (vl.2 x a.val vx c.val).mp ca
  obtain ⟨i,⟨q,qg,si⟩,vi⟩ := (vl.2 s c.val vs y.val).mp yc
  obtain ⟨r,rg,rp,rq⟩ := gen.1.2.2.2 _ pg _ qg
  obtain ⟨hs,hp,k⟩ := graphDown tr (x := X) xs
  obtain ⟨hi,hq,j⟩ := graphDown tr (x := ⟨s,hs⟩) si
  obtain ⟨hr,_,rp'⟩ := graphDown tr (x := R) rp
  obtain ⟨_,_,rq'⟩ := graphDown tr (x := R) rq
  let I : Elem F U := ⟨i,hi⟩
  let D : Elem F U := ⟨r,hr⟩
  obtain ⟨e,he⟩ := two I I
  obtain ⟨f,hf⟩ := two I D
  obtain ⟨z,hz⟩ := two e f
  have pair : kuratowski (inner F U) I D z := ⟨e,he,f,hf,hz⟩
  have zb := (hb z).mpr ⟨I,D,pair,gen.1.1 _ rg,⟨s,hs⟩,⟨p,hp⟩,⟨q,hq⟩,k,j,rp',rq'⟩
  exact ⟨i,⟨r,rg,z.val,zb,pairUp tr pair⟩,vi⟩


open private inductionOn useOne oneReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open Core.ClassRec Core.Recursion

/-- Independence of valuation from the choice of defining formulas. The
induction predicate is coded in the ambient model, even for ill-founded E. -/
theorem valuationAgreement (H : modelsZF E) {N D : Names.Codes}
    (l : laws E N) (m : laws E D) (G x : A) :
    ∀ y, val E N G x y ↔ val E D G x y := by
  refine inductionOn H (fun t => ∀ y, val E N G t y ↔ val E D G t y)
    (Core.univ ((useOne N.valF (some (some (0 : Fin 1))) v1 v0).iff
      (useOne D.valF (some (some 0)) v1 v0))) (fun _ => G) ?_ ?_ x
  · intro t
    let _ := interpret E
    simp only [point,Core.satisfies,univClause,Formula.realize_iff,oneReal,Option.elim]
    rfl
  intro t ih y
  have a := l.2.2.2.2.1 G
  have b := m.2.2.2.2.1 G
  obtain ⟨u,hu,_⟩ := a.1 t
  obtain ⟨z,hz,_⟩ := b.1 t
  have e : u = z := by
    apply extSet H
    intro s
    rw [a.2 t u hu,b.2 t z hz]
    apply exists_congr
    intro i
    apply and_congr_right
    rintro ⟨p,_,k⟩
    exact ih i (.inr ⟨p,k⟩) s
  subst z
  exact ⟨fun h => (a.1 t).unique hu h ▸ hz,fun h => (b.1 t).unique hz h ▸ hu⟩

theorem changeCodes (H : modelsZF E) {N D : Names.Codes} (l : laws E N) (m : laws E D)
    {U P G W : A}
    (v : ∀ y, E y W ↔ ∃ x, E x U ∧ name E N P x ∧ val E N G x y) :
    ∀ y, E y W ↔ ∃ x, E x U ∧ name E D P x ∧ val E D G x y := by
  intro y
  rw [v]
  exact exists_congr fun x => and_congr_right' (and_congr
    ((l.1 P x).trans (m.1 P x).symm) (valuationAgreement H l m G x y))


open Core.Atomic TruthProof
open private hit facts orderLaws hitM hitS hitE supp suppReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicTruth
open private closedApp closedReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05

local notation "a2" i:max => some (some i)
local notation "a3" i:max => some (some (some i))

private def equalityCode (N : Names.Codes) (T : Atomic.Test) : Dom 4 :=
  (Core.mem v0 (some 0)).imp ((closedApp N.nameF (some 1) v0).imp
    (Core.ball (some 0) ((closedApp N.nameF (a2 1) v0).imp
      ((Core.exist (useOne N.valF (a3 3) v2 v0 ⊓ useOne N.valF (a3 3) v1 v0)).iff
        (Core.bex (a2 0) (Core.mem v0 (a3 3) ⊓
          translate (Core.mem none (some (a3 0))) ![a3 1,a3 2,v2,v1,v0] T))))))

section
variable {U : A} [Nonempty (Elem E U)]
local notation "B" => inner E U
local notation "D" => Elem E U

private theorem equalityReal (N : Names.Codes) (T : Atomic.Test) (P R : D) (G x : A) :
    point E (equalityCode N T) ![U,P.val,R.val,G] x ↔
    ∀ hx : E x U, name E N P.val x → ∀ y : D, name E N P.val y.val →
      ((∃ a, val E N G x a ∧ val E N G y.val a) ↔
        hit B P R {p | E p.val G} T ⟨x,hx⟩ y) := by
  let _ := interpret E
  simp only [point,Core.satisfies,equalityCode,Core.ball,Core.bex,Formula.realize_imp,
    Formula.realize_iff,Formula.realize_inf,univClause,existClause,memReal,oneReal,
    closedReal,Option.elim]
  apply forall_congr'
  intro hx
  apply forall_congr'
  intro _
  rw [Subtype.forall]
  apply forall_congr'
  intro y
  apply forall_congr'
  intro hy
  apply forall_congr'
  intro _
  refine iff_congr Iff.rfl ?_
  unfold hit
  rw [Subtype.exists]
  apply exists_congr
  intro p
  rw [← exists_prop]
  apply exists_congr
  intro hp
  apply and_congr_right'
  symm
  exact interpretation E {t | E t U} (Core.mem none (some (a3 (0 : Fin 4))))
    ![a3 1,a3 2,v2,v1,v0] T ![P,R,⟨x,hx⟩,⟨y,hy⟩,⟨p,hp⟩]
    (fun i => i.elim p fun j => j.elim y fun k => k.elim x ![U,P.val,R.val,G])
    (by intro i; fin_cases i <;> rfl) (fun _ => Iff.rfl)

omit [Nonempty A] [Nonempty (Elem E U)] in
private theorem restrictGeneric (tr : Core.transSet E U) (P R : D) (o G : A)
    (pos : isForcing E P.val R.val o) (g : isGeneric E U P.val R.val G) :
    orderLaws B P R ∧ genericOver B P R {p | E p.val G} := by
  have down (p q : D) (h : stronger E R.val p.val q.val) : stronger B R p q := by
    obtain ⟨_,_,k⟩ := graphDown tr (x := R) h
    exact k
  have up (p q : D) (h : stronger B R p q) := graphUp tr h
  have lift (p : A) (h : E p G) := tr _ P.property p (g.1.1 p h)
  refine ⟨⟨fun p hp => down p p (pos.1.1.2.2.1 p.val hp),?_⟩,
    ⟨fun p hp => g.1.1 p.val hp,?_,?_,?_⟩,?_⟩
  · intro r q p hr hq hp rq qp
    exact down r p (pos.1.1.2.2.2 _ _ _ hr hq hp (up _ _ rq) (up _ _ qp))
  · obtain ⟨p,hp⟩ := g.1.2.1
    exact ⟨⟨p,lift p hp⟩,hp⟩
  · intro p pg q hq pq
    exact g.1.2.2.1 _ pg _ hq (up p q pq)
  · intro p pg q qg
    obtain ⟨r,rg,rp,rq⟩ := g.1.2.2.2 p.val pg q.val qg
    let z : D := ⟨r,lift r rg⟩
    exact ⟨z,rg,down z p rp,down z q rq⟩
  · intro d hd
    have h : dense E P.val R.val d.val := by
      refine ⟨fun p hp => hd.1 ⟨p,tr _ d.property _ hp⟩ hp,?_⟩
      intro p hp
      let z : D := ⟨p,tr _ P.property _ hp⟩
      obtain ⟨q,hq,k⟩ := hd.2 z hp
      exact ⟨q.val,hq,up q z k⟩
    obtain ⟨p,pg,pd⟩ := g.2 _ d.property h
    exact ⟨⟨p,lift p pg⟩,pg,pd⟩

/-- Atomic truth with no external well-foundedness requirement on the ground. -/
theorem atomicInCopy (H : modelsZF E) (tr : Core.transSet E U) {C : Atomic.Codes}
    (support : satisfies B (supp C) default)
    {N : Names.Codes} (l : laws E N) (P R : D) (o G : A)
    (pos : isForcing E P.val R.val o) (gen : isGeneric E U P.val R.val G)
    (x y : D) (a b : A) (nx : name E N P.val x.val) (ny : name E N P.val y.val)
    (vx : val E N G x.val a) (vy : val E N G y.val b) :
    (E a b ↔ ∃ p : D, E p.val G ∧ test B C.member P R x y p) ∧
    (setIncl E a b ↔ ∃ p : D, E p.val G ∧ test B C.inclusion P R x y p) ∧
    (a = b ↔ ∃ p : D, E p.val G ∧ test B C.equal P R x y p) := by
  obtain ⟨ord,g⟩ := restrictGeneric tr P R o G pos gen
  have f := (suppReal C).mp support P R
  let K : Set D := {p | E p.val G}
  let n := fun t : D => name E N P.val t.val
  have child (t : D) (nt : n t) (u r : D) (k : graphValue B t u r) :
      n u ∧ B r P := childOfName H l nt (graphUp tr k)
  have vt := l.2.2.2.2.1 G
  let V := fun t : D => (vt.1 t.val).exists.choose
  have hv (t : D) : val E N G t.val (V t) := (vt.1 t.val).exists.choose_spec
  have vm (t : D) (z : A) : E z (V t) ↔
      ∃ u r : D, graphValue B t u r ∧ r ∈ K ∧ z = V u := by
    refine (vt.2 _ _ (hv t) z).trans ?_
    constructor
    · rintro ⟨i,⟨p,pg,k⟩,v⟩
      obtain ⟨hi,hp,j⟩ := graphDown tr (x := t) k
      exact ⟨⟨i,hi⟩,⟨p,hp⟩,j,pg,(vt.1 i).unique v (hv ⟨i,hi⟩)⟩
    rintro ⟨i,p,k,pg,rfl⟩
    exact ⟨i.val,⟨p.val,pg,graphUp tr k⟩,hv i⟩
  let eqv := fun i j => V i = V j ↔ hit B P R K C.equal i j
  have memStep (i j : D) (nj : n j)
      (ih : ∀ t s, graphValue B j t s → eqv i t) :
      E (V i) (V j) ↔ hit B P R K C.member i j := by
    rw [vm,hitM f ord g i j (fun t s k => (child j nj t s k).2)]
    exact exists_congr fun t => exists_congr fun s => and_congr_right fun k =>
      and_congr_right' (ih t s k)
  have incStep (i j : D) (ni : n i) (nj : n j)
      (ih : ∀ t s, graphValue B i t s → ∀ u r, graphValue B j u r → eqv t u) :
      setIncl E (V i) (V j) ↔ hit B P R K C.inclusion i j := by
    rw [hitS f ord g i j (fun t s k => (child i ni t s k).2)]
    constructor
    · intro h t s k sg
      exact (memStep t j nj (ih t s k)).mp (h _ ((vm i _).mpr ⟨t,s,k,sg,rfl⟩))
    intro h z hz
    obtain ⟨t,s,k,sg,rfl⟩ := (vm i z).mp hz
    exact (memStep t j nj (ih t s k)).mpr (h t s k sg)
  have he := hitE f.1 ord g
  have symm (i j : D) (h : eqv i j) : eqv j i := by
    unfold eqv at *
    rw [eq_comm,h,he,he j i,and_comm]
  let good (z : A) := ∀ hz : E z U, n ⟨z,hz⟩ → ∀ j, n j → eqv ⟨z,hz⟩ j
  have real (z : A) : point E (equalityCode N C.equal) ![U,P.val,R.val,G] z ↔ good z := by
    rw [equalityReal N C.equal P R G z]
    refine forall_congr' fun hz => forall_congr' fun _ =>
      forall_congr' fun j => forall_congr' fun _ => iff_congr ?_ Iff.rfl
    let i : D := ⟨z,hz⟩
    constructor
    · rintro ⟨w,iw,jw⟩
      exact ((vt.1 z).unique (hv i) iw).trans ((vt.1 _).unique jw (hv j))
    intro ij
    exact ⟨V j,ij ▸ hv i,hv j⟩
  have allEq : ∀ i : D, n i → ∀ j, n j → eqv i j := by
    intro z
    refine inductionOn H good _ _ real ?_ z.val z.property
    intro t ih ht ni j nj
    let i : D := ⟨t,ht⟩
    have step (u r : D) (k : graphValue B i u r) (v s : D) (d : graphValue B j v s) :=
      ih u.val (.inr ⟨r.val,graphUp tr k⟩) u.property (child i ni u r k).1 v (child j nj v s d).1
    change V i = V j ↔ hit B P R K C.equal i j
    rw [he, ← incStep i j ni nj step, ← incStep j i nj ni
      (fun v s d u r k => symm u v (step u r k v s d))]
    constructor
    · intro h
      rw [h]
      exact ⟨fun _ a => a,fun _ a => a⟩
    exact fun h => extSet H fun w => ⟨h.1 w,h.2 w⟩
  rw [(vt.1 _).unique vx (hv x),(vt.1 _).unique vy (hv y)]
  exact ⟨memStep x y ny (fun t s k => allEq x nx t (child y ny t s k).1),
    incStep x y nx ny (fun t s k u r j =>
      allEq t (child x nx t s k).1 u (child y ny u r j).1),allEq x nx y ny⟩

end

open AtomicProof
open private conditionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicForcing

/-- Fixed ground instances suffice for atomic truth in every ambient copy. -/
theorem atomicSupport :
    ∃ (C : Atomic.Codes) (S : Finset L.Sentence), (S : L.Theory) ⊆ ZFC ∧
      ∀ {M : Type w} [Nonempty M] (F : M → M → Prop),
        (∀ σ ∈ S, satisfies F σ default) → satisfies F (supp C) default := by
  obtain ⟨C,_,_,c⟩ := atomicForcing.{w}
  obtain ⟨S,h,k⟩ := supportFor.{w} (supp C) (fun F H =>
    (suppReal C).mpr fun P R =>
      ⟨(c F H P R).2.1,conditionSet H _ P R,conditionSet H _ P R⟩)
  refine ⟨C,S,fun σ hσ => (memZFC σ).mpr (.inr (h hσ)),?_⟩
  intro M _ F sat
  let _ := interpret F
  let _ : M ⊨ (S : L.Theory) := ⟨fun σ hσ => sat σ hσ⟩
  exact entailsAt (S : L.Theory) (supp C) (default : Empty → M) k


open Core.ForcingSyntax SyntaxProof
open private pairDown from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private monoM monoS from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicTruth
open private witnesses defines from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingSyntax
open private topGuard from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_02

variable {α β : Type} {n : ℕ}

def sufficient (Q : ∀ (M : Type w) [Nonempty M], (M → M → Prop) → Prop) :=
  ∃ S : Finset L.Sentence, (S : L.Theory) ⊆ ZFC ∧
    ∀ {M : Type w} [Nonempty M] (F : M → M → Prop),
      (∀ σ ∈ S, satisfies F σ default) → Q M F

theorem sufficient.and {Q T : ∀ (M : Type w) [Nonempty M], (M → M → Prop) → Prop}
    (h : sufficient Q) (k : sufficient T) : sufficient fun M _ F => Q M F ∧ T M F := by
  classical
  obtain ⟨s,hs,a⟩ := h
  obtain ⟨t,ht,b⟩ := k
  refine ⟨s ∪ t,?_,fun F sat => ⟨a F fun σ h => sat σ (Finset.mem_union_left _ h),
    b F fun σ h => sat σ (Finset.mem_union_right _ h)⟩⟩
  rw [Finset.coe_union]
  exact Set.union_subset hs ht

theorem finiteCut (f : Form (Option β)) :
    sufficient.{w} fun M _ F => ∀ (s : β → M) (P : M) (D : M → Prop),
      (∀ p, Core.satisfies F f (fun i => i.elim p s) ↔ D p) → represented F P D := by
  classical
  let e := Fintype.equivFin (↥f.freeVarFinset)
  let g := fun i : ↥f.freeVarFinset => i.val.map (fun _ => e i)
  let a := f.restrictFreeVar g
  refine ⟨{Core.separation a},?_,?_⟩
  · rw [Finset.coe_singleton,Set.singleton_subset_iff]
    exact (memZFC _).mpr (.inr (.inl (.inr ⟨_,a,rfl⟩)))
  intro M _ F sat s P D hd
  let _ := interpret F
  let v := fun j => (e.symm j).val.elim P s
  obtain ⟨d,h⟩ := (separationSemantics F a).mp (sat _ (Finset.mem_singleton_self _)) P v
  refine ⟨d,fun p => (h p).trans (and_congr_right' (Iff.trans ?_ (hd p)))⟩
  apply BoundedFormula.realize_restrictFreeVar
  intro i
  simp only [g,v]
  cases h : i.val <;> simp [Option.elim,h]

theorem finiteDecision (f : Form (Option β)) (a b : β) :
    sufficient.{w} fun M _ F => ∀ (s : β → M) (D : M → Prop),
      (∀ p, Core.satisfies F f (fun i => i.elim p s) ↔ D p) →
        FormulaTruth.Decided F (s a) (s b) D := by
  let t := f ⊔ (Core.bex (some a) (Core.eval (some (some b)) none (some none) ⊓
    Formula.relabel (Option.map some) f)).not
  obtain ⟨S,h,k⟩ := finiteCut.{w} t
  refine ⟨S,h,?_⟩
  intro M _ F sat s D hf
  let _ := interpret F
  apply k F sat s (s a)
  intro p
  simp only [t,Core.satisfies,Formula.realize_sup,Formula.realize_not,Core.bex,
    existClause,Formula.realize_inf,memReal,realEval,Formula.realize_relabel,Option.elim]
  apply or_congr (hf p)
  simp only [not_exists,not_and,negative]
  refine forall_congr' fun q => imp_congr_right fun _ => imp_congr_right fun _ =>
    not_congr (Iff.trans ?_ (hf q))
  unfold Core.satisfies
  apply iff_of_eq
  congr 1
  funext i
  cases i <;> rfl

open FormulaTruth (Args env Decided)
def decisions (C : Atomic.Codes) (F : A → A → Prop) : ∀ {k}, Tree α k → Prop
  | _, .neg t => decisions C F t ∧ ∀ P R v b, Decided F P R (FormulaTruth.F C F P R v t b)
  | _, .conj t u => decisions C F t ∧ decisions C F u
  | _, .ex t => decisions C F t ∧ ∀ P R v b, Decided F P R (FormulaTruth.W C F P R v t b)
  | _, _ => True

theorem finiteDecisions (C : Atomic.Codes) (t : Tree α n) :
    sufficient.{w} fun _ _ F => decisions C F t := by
  induction t with
  | @neg k t ih =>
    obtain ⟨f,hf⟩ := defines.{w} C t (β := Option (Args α k)) (some none)
      (some (some none)) none ⊤ (fun i => some (some (some (.inl i))))
        (fun i => some (some (some (.inr i))))
    obtain ⟨S,h,d⟩ := ih.and (finiteDecision f none (some none))
    refine ⟨S,h,?_⟩
    intro M _ F sat
    refine ⟨(d F sat).1,fun P R v b => (d F sat).2 (env P R v b) _ ?_⟩
    intro p
    have r := hf F (fun i => i.elim p (env P R v b))
    rw [topGuard] at r
    exact r
  | @ex k t ih =>
    obtain ⟨f,hf⟩ := witnesses (defines.{w} C t) (β := Option (Args α k)) (some none)
      (some (some none)) none ⊤ (fun i => some (some (some (.inl i))))
        (fun i => some (some (some (.inr i))))
    obtain ⟨S,h,d⟩ := ih.and (finiteDecision f none (some none))
    refine ⟨S,h,?_⟩
    intro M _ F sat
    refine ⟨(d F sat).1,fun P R v b => (d F sat).2 (env P R v b) _ ?_⟩
    intro p
    have r := hf F (fun i => i.elim p (env P R v b))
    rw [topGuard] at r
    exact r
  | conj t u i j => exact i.and j
  | _ => exact ⟨∅,by simp,fun _ _ => trivial⟩

theorem forceMono {C : Atomic.Codes} {P R : A} (c : clauses E C P R) (o : orderLaws E P R)
    (v : α → A) (t : Tree α n) (b : Fin n → A) {p q : A}
    (hp : E p P) (hq : E q P) (qp : stronger E R q p) :
    forces E C P R Set.univ v t b p → forces E C P R Set.univ v t b q := by
  induction t with
  | bot => exact False.elim
  | member => exact monoM c o hp hq qp
  | equal i j =>
    intro h
    obtain ⟨a,d⟩ := (c.2.2 _ _ p hp).mp h
    exact (c.2.2 _ _ q hq).mpr ⟨monoS c o hp hq qp a,monoS c o hp hq qp d⟩
  | neg => exact fun h r hr rq => h r hr (o.2 _ _ _ hr hq hp rq qp)
  | conj t u i j => exact fun h => ⟨i b h.1,j b h.2⟩
  | ex => exact fun h r hr rq => h r hr (o.2 _ _ _ hr hq hp rq qp)

section
variable {U W : A} [Nonempty (Elem E U)]
local notation "B" => inner E U
local notation "D" => Elem E U
local notation "Y" => Elem E W

def agrees (N : Names.Codes) (P G : A) (v : α → D) (w : α → Y) :=
  ∀ i, name E N P (v i).val ∧ val E N G (v i).val (w i).val

theorem truthInCopy (H : modelsZF E) (tr : Core.transSet E U) {C : Atomic.Codes}
    (support : satisfies B (supp C) default)
    {N : Names.Codes} (l : laws E N) (P R : D) (o G : A)
    (pos : isForcing E P.val R.val o) (gen : isGeneric E U P.val R.val G)
    (abs : ∀ x : D, isName B P x ↔ name E N P.val x.val)
    (ext : ∀ y, E y W ↔ ∃ x, E x U ∧ name E N P.val x ∧ val E N G x y)
    (v : α → D) (w : α → Y) (vw : agrees N P.val G v w)
    (t : Tree α n) (d : decisions C B t)
    (b : Fin n → D) (z : Fin n → Y) (bz : agrees N P.val G b z) :
    ForcingSyntax.truth (inner E W) w t z ↔
      ∃ p : D, E p.val G ∧ forces B C P R Set.univ v t b p := by
  obtain ⟨ord,g⟩ := restrictGeneric tr P R o G pos gen
  have c := ((suppReal C).mp support P R).1
  have pre : isPreorder B P R := by
    obtain ⟨p,hp⟩ := pos.1.1.1
    refine ⟨⟨⟨p,tr _ P.property _ hp⟩,hp⟩,?_,ord⟩
    intro e he
    obtain ⟨q,hq,r,hr,k⟩ := pos.1.1.2.1 e.val he
    obtain ⟨a,b,j⟩ := pairDown tr (z := e) k
    exact ⟨⟨q,a⟩,hq,⟨r,b⟩,hr,j⟩
  have move {k} (s : Tree α k) (a : Fin k → D) (p q : D) (pg : E p.val G)
      (qP : B q P) (qp : stronger B R q p) :=
    forceMono c ord v s a (g.1.1 p pg) qP qp
  have atom {k} (i j : α ⊕ Fin k) (a : Fin k → D) (u : Fin k → Y)
      (h : agrees N P.val G a u) := by
    have m : agrees N P.val G (Sum.elim v a) (Sum.elim w u) := by
      rintro (x|x)
      · exact vw x
      · exact h x
    exact atomicInCopy H tr support l P R o G pos gen (Sum.elim v a i) (Sum.elim v a j)
      (Sum.elim w u i).val (Sum.elim w u j).val (m i).1 (m j).1 (m i).2 (m j).2
  induction t with
  | bot => exact ⟨False.elim,fun ⟨_,_,f⟩ => f⟩
  | equal i j => exact Subtype.ext_iff.trans (atom i j b z bz).2.2
  | member i j => exact (atom i j b z bz).1
  | neg t ih =>
    refine (not_congr (ih d.1 b z bz)).trans ?_
    constructor
    · intro h
      obtain ⟨p,pg,k⟩ := FormulaTruth.meet pre g (d.2 P R v b)
      exact ⟨p,pg,k.resolve_left fun f => h ⟨p,pg,f⟩⟩
    rintro ⟨p,pg,k⟩ ⟨q,qg,f⟩
    obtain ⟨r,rg,rp,rq⟩ := g.1.2.2.2 p pg q qg
    exact k r (g.1.1 r rg) rp (move t b q r qg (g.1.1 r rg) rq f)
  | conj t u i j =>
    refine (and_congr (i d.1 b z bz) (j d.2 b z bz)).trans ?_
    constructor
    · rintro ⟨⟨p,pg,f⟩,q,qg,h⟩
      obtain ⟨r,rg,rp,rq⟩ := g.1.2.2.2 p pg q qg
      exact ⟨r,rg,move t b p r pg (g.1.1 r rg) rp f,move u b q r qg (g.1.1 r rg) rq h⟩
    rintro ⟨p,pg,f⟩
    exact ⟨⟨p,pg,f.1⟩,p,pg,f.2⟩
  | @ex k t ih =>
    have step (x : D) (y : Y) (nx : name E N P.val x.val) (vy : val E N G x.val y.val) :=
      ih d.1 (Fin.snoc b x) (Fin.snoc z y) (by
        intro i
        cases i using Fin.lastCases with
        | last => simpa only [Fin.snoc_last] using And.intro nx vy
        | cast i => simpa only [Fin.snoc_castSucc] using bz i)
    rw [ForcingSyntax.truth]
    constructor
    · rintro ⟨y,h⟩
      obtain ⟨x,xm,nx,vy⟩ := (ext _).mp y.property
      let a : D := ⟨x,xm⟩
      obtain ⟨p,pg,hp⟩ := (step a y nx vy).mp h
      refine ⟨p,pg,?_⟩
      intro q hq qp
      exact ⟨q,hq,ord.1 q hq,a,(abs a).mpr nx,Set.mem_univ _,
        move t (Fin.snoc b a) p q pg hq qp hp⟩
    rintro ⟨p,pg,h⟩
    obtain ⟨q,qg,dec⟩ := FormulaTruth.meet pre g (d.2 P R v b)
    obtain ⟨r,rg,rp,rq⟩ := g.1.2.2.2 p pg q qg
    obtain ⟨s,hs,sr,f⟩ := h r (g.1.1 r rg) rp
    obtain ⟨x,hx,_,fx⟩ := dec.resolve_right fun no =>
      no s hs (ord.2 s r q hs (g.1.1 r rg) (g.1.1 q qg) sr rq) f
    have nx := (abs x).mp hx
    obtain ⟨y,vy,_⟩ := (l.2.2.2.2.1 G).1 x.val
    let a : Y := ⟨y,(ext y).mpr ⟨_,x.property,nx,vy⟩⟩
    exact ⟨a,(step x a nx vy).mpr ⟨q,qg,fx⟩⟩
end

/-- Uniform atomic codes. Every fixed formula has finite ground requirements
for the truth lemma, independent of the ambient ZFC model and name codes. -/
theorem fixedTruth :
    ∃ C : Atomic.Codes, ∀ {β : Type} (φ : Form β),
      ∃ S : Finset L.Sentence, (S : L.Theory) ⊆ ZFC ∧
      ∀ {M : Type w} [Nonempty M] (F : M → M → Prop), modelsZF F →
      ∀ (U W : M) [Nonempty (Elem F U)], Core.transSet F U →
        (∀ σ ∈ S, satisfies (inner F U) σ default) →
        ∀ (N : Names.Codes), laws F N → ∀ (P R : Elem F U) (o G : M),
          isForcing F P.val R.val o → isGeneric F U P.val R.val G →
          (∀ y, F y W ↔ ∃ x, F x U ∧ name F N P.val x ∧ val F N G x y) →
          ∀ (v : β → Elem F U) (w : β → Elem F W), agrees N P.val G v w →
            (Core.inside F {x | F x W} φ w ↔ ∃ p : Elem F U, F p.val G ∧
              forces (inner F U) C P R Set.univ v (parse φ) Fin.elim0 p) := by
  classical
  obtain ⟨C,S,hS,a⟩ := atomicSupport.{w}
  obtain ⟨L₀,s,ns⟩ := names.{w}
  obtain ⟨T,hT,e⟩ := supportFor.{w} s (fun F H =>
    (ns F).1.mpr ⟨((ns F).2 H).1,fun x y => (pairExists F H x y).exists⟩)
  refine ⟨C,?_⟩
  intro β φ
  obtain ⟨V,hV,d⟩ := finiteDecisions.{w} C (parse φ)
  refine ⟨S ∪ (T ∪ V),?_,?_⟩
  · rw [Finset.coe_union,Finset.coe_union]
    exact Set.union_subset hS (Set.union_subset (fun σ h => (memZFC σ).mpr (.inr (hT h))) hV)
  intro M _ F H U W _ tr sat N l P R o G pos gen ext v w vw
  let B := inner F U
  let _ := interpret B
  let _ : Elem F U ⊨ (T : L.Theory) := ⟨fun σ h =>
    sat σ (Finset.mem_union_right _ (Finset.mem_union_left _ h))⟩
  have sm : Core.satisfies B s default := entailsAt (T : L.Theory) s
    (default : Empty → Elem F U) e
  have abs (x : Elem F U) : isName B P x ↔ name F N P.val x.val :=
    (((ns B).1.mp sm).1.1 P x).symm.trans
      ((((ns F).2 H).2.2 U tr sm).1 P x |>.trans
        ((((ns F).2 H).1.1 P.val x.val).trans (l.1 P.val x.val).symm))
  exact (parseCorrect (inner F W) φ w Fin.elim0).symm.trans
    (truthInCopy H tr (a B fun σ h => sat σ (Finset.mem_union_left _ h)) l P R o G
      pos gen abs ext v w vw (parse φ)
      (d B fun σ h => sat σ (Finset.mem_union_right _ (Finset.mem_union_right _ h)))
      Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i))


structure Closure (F : A → A → Prop) : Prop where
  two : ∀ a b, ∃ c, twoSet F a b c
  join : ∀ a, ∃ b, ∀ t, F t b ↔ ∃ u, F u a ∧ F t u
  power : ∀ a, ∃ b, ∀ t, F t b ↔ ∀ u, F u t → F u a

theorem finiteClosure : sufficient.{w} fun _ _ F => Closure F := by
  classical
  refine ⟨{pairingAx,unionAx,powerSetAx},?_,?_⟩
  · intro σ h
    simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> simp [Core.ZFC,Core.ZF]
  intro M _ F sat
  exact ⟨(pairingSemantics F).mp (sat _ (by simp)),(unionSemantics F).mp (sat _ (by simp)),
    (powerSetSemantics F).mp (sat _ (by simp))⟩

omit [Nonempty A] in
theorem Closure.pairs (h : Closure E) (x p : A) : ∃ z, kuratowski E x p z := by
  obtain ⟨a,ha⟩ := h.two x x
  obtain ⟨b,hb⟩ := h.two x p
  obtain ⟨z,hz⟩ := h.two a b
  exact ⟨z,a,ha,b,hb,hz⟩

omit [Nonempty A] in
theorem Closure.productBound (h : Closure E) (b P : A) :
    ∃ d, ∀ s q z, E s b → E q P → kuratowski E s q z → E z d := by
  obtain ⟨c,hc⟩ := h.two b P
  obtain ⟨d,hd⟩ := h.join c
  obtain ⟨e,he⟩ := h.power d
  obtain ⟨f,hf⟩ := h.power e
  refine ⟨f,?_⟩
  rintro s q z sb hq ⟨l,hl,m,hm,hz⟩
  have sd := (hd s).mpr ⟨b,(hc b).mpr (.inl rfl),sb⟩
  have qd := (hd q).mpr ⟨P,(hc P).mpr (.inr rfl),hq⟩
  apply (hf z).mpr
  intro u hu
  apply (he u).mpr
  intro r hr
  rcases (hz u).mp hu with rfl|rfl
  · rcases (hl r).mp hr with rfl|rfl <;> exact sd
  rcases (hm r).mp hr with rfl|rfl
  · exact sd
  exact qd

omit [Nonempty A] in
theorem Closure.bound (h : Closure E) (x P : A) :
    ∃ d, ∀ s q z, subname E s x → E q P → kuratowski E s q z → E z d := by
  obtain ⟨a,ha⟩ := h.join x
  obtain ⟨b,hb⟩ := h.join a
  obtain ⟨d,hd⟩ := h.productBound b P
  refine ⟨d,?_⟩
  rintro s q z ⟨p,t,ht,i,hi,j,_,hk⟩ hq hz
  exact hd s q z ((hb s).mpr ⟨i,(ha i).mpr ⟨t,ht,(hk i).mpr (.inl rfl)⟩,
    (hi s).mpr (.inl rfl)⟩) hq hz

/-- Pair each subname of x with every condition forcing the desired
predicate. We include membership in the target in the predicate itself. -/
def cutEntries (F : A → A → Prop) (C : Atomic.Codes)
    (ψ : Form (Option β)) (P R x : A) (v : β → A) (z : A) :=
  ∃ s q, kuratowski F s q z ∧ subname F s x ∧ F q P ∧
    forces F C P R Set.univ (fun i => i.elim s v) (parse ψ) Fin.elim0 q

theorem cutNameSupport (C : Atomic.Codes) (ψ : Form (Option β)) :
    sufficient.{w} fun M _ F => Closure F ∧ ∀ (P R x : M) (v : β → M),
      ∃ b, ∀ z, F z b ↔ cutEntries F C ψ P R x v z := by
  let γ := Option (Option (Option β))
  let δ := Option (Option (Option γ))
  let slots : Option β → δ := fun i => i.elim v1 fun j => a3 (a3 j)
  obtain ⟨f,hf⟩ := defines.{w} C (parse ψ) (β := δ) v3 v4 v0 ⊤ slots Fin.elim0
  let θ : Form (Option γ) := Core.exist (Core.exist (Core.pair v1 v0 v2 ⊓
    Core.exist (Core.eval (some v5) v2 v0) ⊓ Core.mem v0 v3 ⊓ f))
  obtain ⟨S,h,k⟩ := finiteClosure.{w}.and (finiteCut θ)
  refine ⟨S,h,?_⟩
  intro M _ F sat
  obtain ⟨cl,cutting⟩ := k F sat
  refine ⟨cl,?_⟩
  intro P R x v
  obtain ⟨d,hd⟩ := cl.bound x P
  let u : γ → M := fun i => i.elim P fun j => j.elim R fun l => l.elim x v
  let _ := interpret F
  have real (z : M) : Core.satisfies F θ (fun i => i.elim z u) ↔ cutEntries F C ψ P R x v z := by
    simp only [Core.satisfies,θ,existClause,Formula.realize_inf,pairReal,realEval,memReal,
      Option.elim,cutEntries,subname,and_assoc]
    refine exists_congr fun s => exists_congr fun q => and_congr_right' (and_congr_right'
      (and_congr_right' ?_))
    let r : δ → M := fun i => i.elim q fun j => j.elim s fun l => l.elim z u
    have h := hf F r
    rw [topGuard,Subsingleton.elim (r ∘ (Fin.elim0 : Fin 0 → δ)) (Fin.elim0 : Fin 0 → M),
      show r ∘ slots = fun i => i.elim s v by funext i; cases i <;> rfl] at h
    exact h
  obtain ⟨b,hb⟩ := cutting u d _ real
  refine ⟨b,fun z => (hb z).trans ⟨And.right,fun t => ⟨?_,t⟩⟩⟩
  obtain ⟨s,q,j,hs,hq,_⟩ := t
  exact hd s q z hs hq j

private def withMembership (φ : Form (Option β)) : Form (Option (Option β)) :=
  Core.mem v0 v1 ⊓ Formula.relabel (Option.map some) φ

/-- The subset has a name consisting exclusively of pairs from dom(x) × P.
This stronger form also supplies the bound for Power Set. -/
theorem boundedSeparation (φ : Form (Option β)) :
    ∃ T : Finset L.Sentence, (T : L.Theory) ⊆ ZFC ∧
    ∀ {M : Type w} [Nonempty M] (F : M → M → Prop), modelsZF F →
      ∀ (U W : M) [Nonempty (Elem F U)] [Nonempty (Elem F W)], Core.transSet F U →
        (∀ σ ∈ T, satisfies (inner F U) σ default) →
        ∀ (N : Names.Codes), laws F N → ∀ (P R : Elem F U) (o G : M),
          isForcing F P.val R.val o → isGeneric F U P.val R.val G →
          (∀ y, F y W ↔ ∃ x, F x U ∧ name F N P.val x ∧ val F N G x y) →
          ∀ (x : Elem F U) (a : Elem F W), name F N P.val x.val → val F N G x.val a.val →
          ∀ w : β → Elem F W, ∃ (b : Elem F U) (y : Elem F W),
            (∀ z, inner F U z b → ∃ s q, kuratowski (inner F U) s q z ∧
              subname (inner F U) s x ∧ inner F U q P) ∧
            val F N G b.val y.val ∧
            ∀ t, inner F W t y ↔ inner F W t a ∧
              Core.satisfies (inner F W) φ (fun i => i.elim t w) := by
  classical
  let ψ := withMembership φ
  obtain ⟨C,k⟩ := fixedTruth.{w}
  obtain ⟨S,hS,truth⟩ := k ψ
  obtain ⟨T,hT,build⟩ := cutNameSupport.{w} C ψ
  refine ⟨S ∪ T,by rw [Finset.coe_union]; exact Set.union_subset hS hT,?_⟩
  intro M _ F H U W _ _ tr sat N l P R o G pos gen ext x a nx va w
  let B := inner F U
  let D := inner F W
  have lift (i : β) : ∃ r : Elem F U, name F N P.val r.val ∧ val F N G r.val (w i).val := by
    obtain ⟨r,hr,n,v⟩ := (ext _).mp (w i).property
    exact ⟨⟨r,hr⟩,n,v⟩
  choose v hv using lift
  let u : Option β → Elem F U := fun i => i.elim x v
  let pred := fun s : Elem F U => forces B C P R Set.univ (fun i => i.elim s u)
    (parse ψ) Fin.elim0
  have correct (s : Elem F U) (t : Elem F W) (ns : name F N P.val s.val)
      (vt : val F N G s.val t.val) :
      D t a ∧ Core.satisfies D φ (fun i => i.elim t w) ↔
        ∃ q : Elem F U, F q.val G ∧ pred s q := by
    let r : Option (Option β) → Elem F W := fun i => i.elim t fun j => j.elim a w
    refine Iff.trans ?_ (truth F H U W tr (fun σ h => sat σ (Finset.mem_union_left _ h))
      N l P R o G pos gen ext (fun i => i.elim s u) r ?_)
    · let _ := interpret D
      change _ ↔ Core.satisfies D (withMembership φ) r
      simp only [Core.satisfies,withMembership,Formula.realize_inf,memReal,Formula.realize_relabel]
      refine and_congr Iff.rfl ?_
      apply iff_of_eq
      congr 1
      funext i
      cases i <;> rfl
    rintro (_|(_|i))
    · exact ⟨ns,vt⟩
    · exact ⟨nx,va⟩
    exact hv i
  obtain ⟨cl,make⟩ := build B (fun σ h => sat σ (Finset.mem_union_right _ h))
  obtain ⟨b,hb⟩ := make P R x u
  have sub (s : Elem F U) (h : subname B s x) : name F N P.val s.val := by
    obtain ⟨p,j⟩ := h
    exact (childOfName H l nx (graphUp tr j)).1
  have nb : name F N P.val b.val := by
    apply (l.2.1 _ _).mpr
    intro z hz
    obtain ⟨s,q,j,ns,hq,_⟩ := (hb ⟨z,tr _ b.property _ hz⟩).mp hz
    exact ⟨s.val,sub s ns,q.val,hq,pairUp tr j⟩
  have vl := l.2.2.2.2.1 G
  obtain ⟨y,vy,_⟩ := vl.1 b.val
  refine ⟨b,⟨y,(ext y).mpr ⟨_,b.property,nb,vy⟩⟩,?_,vy,?_⟩
  · intro z hz
    obtain ⟨s,q,j,ns,hq,_⟩ := (hb z).mp hz
    exact ⟨s,q,j,ns,hq⟩
  intro t
  change F t.val y ↔ _
  rw [vl.2 b.val y vy]
  constructor
  · rintro ⟨i,⟨p,pg,z,hz,j⟩,vi⟩
    obtain ⟨s,q,k,ns,_,f⟩ := (hb ⟨z,tr _ b.property _ hz⟩).mp hz
    obtain ⟨rfl,rfl⟩ := (pairEquality F H _ _ _ _ _ _ j (pairUp tr k)).mp rfl
    exact (correct s t (sub s ns) vi).mpr ⟨q,pg,f⟩
  intro h
  obtain ⟨i,⟨p,_,ip⟩,vi⟩ := (vl.2 x.val a.val va t.val).mp h.1
  obtain ⟨hi,hp,j⟩ := graphDown tr (x := x) ip
  let s : Elem F U := ⟨i,hi⟩
  have ns : subname B s x := ⟨⟨p,hp⟩,j⟩
  obtain ⟨q,qg,f⟩ := (correct s t (sub s ns) vi).mp h
  obtain ⟨z,k⟩ := cl.pairs s q
  exact ⟨i,⟨q.val,qg,z.val,(hb z).mpr ⟨s,q,k,ns,gen.1.1 _ qg,f⟩,pairUp tr k⟩,vi⟩

theorem transfersSeparation (positive : Bool) (φ : Form (Option (Fin n))) :
    transfers.{w} positive (Core.separation φ) := by
  obtain ⟨T,hT,k⟩ := boundedSeparation.{w} φ
  refine ⟨T,hT,?_⟩
  intro M _ F Z U hu P R o G W N _ pos gen l ext _ _ m
  have H : modelsZF F := fun σ h => Z σ ((memZFC σ).mpr (.inr h))
  let _ : Nonempty (Elem F W) := ⟨⟨G,m⟩⟩
  let _ : Nonempty (Elem F U) := ⟨P⟩
  apply (separationSemantics (inner F W) φ).mpr
  intro a w
  obtain ⟨x,hx,nx,va⟩ := (ext _).mp a.property
  obtain ⟨_,y,_,_,hy⟩ := k F H U W hu.2.1 hu.2.2.2 N l P R o.val G pos gen ext
    ⟨x,hx⟩ a nx va w
  exact ⟨y,hy⟩

def eligible (F : A → A → Prop) (x P b : A) :=
  ∀ z, F z b → ∃ s q, kuratowski F s q z ∧ subname F s x ∧ F q P

-- Free slots after the distinguished variable are the power bound, r, x, P.
private def powerEntry : Form (Option (Fin 4)) :=
  Core.bex (some 0) (Core.pair v0 (a2 1) v1 ⊓ Core.ball v0
    (Core.exist (Core.exist (Core.pair v1 v0 v2 ⊓
      Core.exist (Core.eval (a3 (a3 2)) v2 v0) ⊓ Core.mem v0 (a3 (a2 3))))))

theorem powerNames :
    sufficient.{w} fun M _ F => ∀ x P r : M, F r P →
      ∃ c, ∀ z, F z c ↔ ∃ b, kuratowski F b r z ∧ eligible F x P b := by
  obtain ⟨S,h,k⟩ := finiteClosure.{w}.and (finiteCut powerEntry)
  refine ⟨S,h,?_⟩
  intro M _ F sat x P r hr
  obtain ⟨cl,sep⟩ := k F sat
  obtain ⟨d,hd⟩ := cl.bound x P
  obtain ⟨e,he⟩ := cl.power d
  obtain ⟨f,hf⟩ := cl.productBound e P
  let _ := interpret F
  have real (z : M) : Core.satisfies F powerEntry (fun i => i.elim z ![e,r,x,P]) ↔
      ∃ b, F b e ∧ kuratowski F b r z ∧ eligible F x P b := by
    simp only [Core.satisfies,powerEntry,Core.bex,Core.ball,existClause,univClause,
      Formula.realize_imp,Formula.realize_inf,memReal,pairReal,realEval,Option.elim,
      eligible,subname,and_assoc]
    rfl
  obtain ⟨c,hc⟩ := sep ![e,r,x,P] f _ real
  refine ⟨c,fun z => (hc z).trans ?_⟩
  constructor
  · rintro ⟨_,b,_,hb⟩
    exact ⟨b,hb⟩
  rintro ⟨b,j,g⟩
  have be : F b e := by
    apply (he b).mpr
    intro u hu
    obtain ⟨s,q,l,ns,hq⟩ := g u hu
    exact hd s q u ns hq l
  exact ⟨hf b r z be hr j,b,be,j,g⟩

theorem transfersPower (positive : Bool) : transfers.{w} positive powerSetAx := by
  classical
  obtain ⟨S,hS,cutting⟩ := boundedSeparation.{w} BasicProof.memberTest
  obtain ⟨T,hT,sep⟩ := transfersSeparation.{w} positive BasicProof.subsetTest
  obtain ⟨V,hV,builder⟩ := finiteClosure.{w}.and powerNames
  refine ⟨S ∪ (T ∪ V),?_,?_⟩
  · rw [Finset.coe_union,Finset.coe_union]
    exact Set.union_subset hS (Set.union_subset hT hV)
  intro M _ F Z U hu P R o G W N data pos gen l ext tw inc m
  have H : modelsZF F := fun σ h => Z σ ((memZFC σ).mpr (.inr h))
  let _ : Nonempty (Elem F W) := ⟨⟨G,m⟩⟩
  let _ : Nonempty (Elem F U) := ⟨P⟩
  let B := inner F U
  let D := inner F W
  let _ := interpret D
  have tr := hu.2.1
  have cut := cutting F H U W tr (fun σ h => hu.2.2.2 σ (Finset.mem_union_left _ h))
    N l P R o.val G pos gen ext
  have sc := (separationSemantics D BasicProof.subsetTest).mp (sep F Z U
    (restrictGround (fun _ h => Finset.mem_union_right _ (Finset.mem_union_left _ h)) hu)
    P R o G W N data pos gen l ext tw inc m)
  obtain ⟨cl,make⟩ := builder B (fun σ h => hu.2.2.2 σ
    (Finset.mem_union_right _ (Finset.mem_union_right _ h)))
  apply (powerSetSemantics D).mpr
  intro a
  obtain ⟨x,hx,nx,va⟩ := (ext _).mp a.property
  let X : Elem F U := ⟨x,hx⟩
  obtain ⟨p,pg⟩ := gen.1.2.1
  let r : Elem F U := ⟨p,tr _ P.property _ (gen.1.1 _ pg)⟩
  obtain ⟨c,hc⟩ := make X P r (gen.1.1 _ pg)
  have nc : name F N P.val c.val := by
    apply (l.2.1 _ _).mpr
    intro z hz
    obtain ⟨b,j,hb⟩ := (hc ⟨z,tr _ c.property _ hz⟩).mp hz
    refine ⟨b.val,?_,p,gen.1.1 _ pg,pairUp tr j⟩
    apply (l.2.1 _ _).mpr
    intro u hu'
    obtain ⟨s,q,k,⟨i,e⟩,hq⟩ := hb ⟨u,tr _ b.property _ hu'⟩ hu'
    exact ⟨s.val,(childOfName H l nx (graphUp tr e)).1,q.val,hq,pairUp tr k⟩
  have vl := l.2.2.2.2.1 G
  obtain ⟨d,vd,_⟩ := vl.1 c.val
  let cover : Elem F W := ⟨d,(ext d).mpr ⟨_,c.property,nc,vd⟩⟩
  have covers (t : Elem F W) (sub : ∀ u, D u t → D u a) : D t cover := by
    obtain ⟨b,y,hb,vy,hy⟩ := cut X a nx va (fun _ => t)
    have eq : y = t := by
      apply Subtype.ext
      apply extSet H
      have same (u : Elem F W) : D u y ↔ D u t := by
        refine (hy u).trans ?_
        simp only [BasicProof.memberTest,Core.satisfies,memReal,Option.elim]
        exact ⟨And.right,fun h => ⟨sub u h,h⟩⟩
      intro u
      exact ⟨fun h => (same ⟨u,tw _ y.property _ h⟩).mp h,
        fun h => (same ⟨u,tw _ t.property _ h⟩).mpr h⟩
    subst y
    obtain ⟨z,k⟩ := cl.pairs b r
    exact (vl.2 c.val d vd t.val).mpr
      ⟨b.val,⟨p,pg,z.val,(hc z).mpr ⟨b,k,hb⟩,pairUp tr k⟩,vy⟩
  obtain ⟨y,hy⟩ := sc cover (fun _ => a)
  refine ⟨y,fun t => (hy t).trans ?_⟩
  simp only [BasicProof.subsetTest,Core.satisfies,Core.subset,Core.ball,univClause,
    Formula.realize_imp,memReal,Option.elim]
  exact ⟨And.right,fun sub => ⟨covers t sub,sub⟩⟩

open ReplacementProof
open private witness witnessReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ExtensionReplacement
open private nameCode nameReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names

theorem finiteCollect (φ : Rel n) : sufficient.{w} fun _ _ F => Collect F φ := by
  have valid {M : Type w} [Nonempty M] (F : M → M → Prop) (H : modelsZF F) :
      satisfies F (collectAx φ) default := by
    apply (collectReal F φ).mpr
    intro a v
    obtain ⟨d,hd⟩ := cut H a (fun x => ∃ y, instanceRel F φ v x y) (Core.exist φ) v (by
      intro x
      let _ := interpret F
      simp only [Core.satisfies,existClause,instanceRel])
    obtain ⟨b,hb⟩ := collectionScheme F H φ v d (fun x hx => ((hd x).mp hx).2)
    exact ⟨b,fun x hx h => hb x ((hd x).mpr ⟨hx,h⟩)⟩
  obtain ⟨S,hS,k⟩ := supportFor.{w} (collectAx φ) valid
  refine ⟨S,fun σ h => (memZFC σ).mpr (.inr (hS h)),?_⟩
  intro M _ F sat
  let _ := interpret F
  let _ : M ⊨ (S : L.Theory) := ⟨fun σ h => sat σ h⟩
  exact (collectReal F φ).mp (entailsAt (S : L.Theory) (collectAx φ) (default : Empty → M) k)

private def topEntry : Form (Option (Fin 3)) :=
  Core.bex (some 0) (Core.pair v0 (a2 1) v1 ⊓ closedApp nameCode (a2 2) v0)

theorem finiteTop : sufficient.{w} fun M _ F => Closure F ∧ ∀ (b P r : M), F r P →
    ∃ c, ∀ z, F z c ↔ ∃ t, F t b ∧ kuratowski F t r z ∧ isName F P t := by
  obtain ⟨S,h,k⟩ := finiteClosure.{w}.and (finiteCut topEntry)
  refine ⟨S,h,?_⟩
  intro M _ F sat
  obtain ⟨cl,sep⟩ := k F sat
  refine ⟨cl,?_⟩
  intro b P r hr
  obtain ⟨d,hd⟩ := cl.productBound b P
  let _ := interpret F
  obtain ⟨c,hc⟩ := sep ![b,r,P] d (fun z => ∃ t, F t b ∧ kuratowski F t r z ∧
      isName F P t) (by
    intro z
    simp only [Core.satisfies,topEntry,Core.bex,existClause,Formula.realize_inf,
      pairReal,memReal,closedReal,nameReal,Option.elim]
    rfl)
  refine ⟨c,fun z => (hc z).trans ⟨And.right,fun g => ⟨?_,g⟩⟩⟩
  obtain ⟨t,ht,j,_⟩ := g
  exact hd t r z ht hr j

theorem finiteNameAgreement :
    ∃ S : Finset L.Sentence, (S : L.Theory) ⊆ ZFC ∧
    ∀ {M : Type w} [Nonempty M] (F : M → M → Prop), modelsZF F →
      ∀ U [Nonempty (Elem F U)], Core.transSet F U →
        (∀ σ ∈ S, satisfies (inner F U) σ default) →
        ∀ N, laws F N → ∀ P x : Elem F U, isName (inner F U) P x ↔ name F N P.val x.val := by
  obtain ⟨L₀,s,ns⟩ := names.{w}
  obtain ⟨T,hT,e⟩ := supportFor.{w} s (fun F H =>
    (ns F).1.mpr ⟨((ns F).2 H).1,fun x y => (pairExists F H x y).exists⟩)
  refine ⟨T,fun σ h => (memZFC σ).mpr (.inr (hT h)),?_⟩
  intro M _ F H U _ tr sat N l P x
  let B := inner F U
  let _ := interpret B
  let _ : Elem F U ⊨ (T : L.Theory) := ⟨fun σ h => sat σ h⟩
  have sm : Core.satisfies B s default := entailsAt (T : L.Theory) s
    (default : Empty → Elem F U) e
  exact (((ns B).1.mp sm).1.1 P x).symm.trans
    ((((ns F).2 H).2.2 U tr sm).1 P x |>.trans
      ((((ns F).2 H).1.1 P.val x.val).trans (l.1 P.val x.val).symm))

theorem transfersReplacement (positive : Bool) (φ : Rel n) :
    transfers.{w} positive (Core.replacement φ) := by
  classical
  obtain ⟨C,ft⟩ := fixedTruth.{w}
  obtain ⟨S,hS,truth⟩ := ft φ
  obtain ⟨T,hT,sep⟩ := transfersSeparation.{w} positive (rangeTest φ)
  obtain ⟨V,hV,agree⟩ := finiteNameAgreement.{w}
  obtain ⟨f,defn⟩ := defines.{w} C (parse φ) (β := Specs.JointFoundations.FND02.Params (Args₂ n))
    v1 v2 v0 ⊤ (fun i => a3 i) Fin.elim0
  obtain ⟨J,hJ,tools⟩ := finiteTop.{w}.and (finiteCollect (witness f))
  refine ⟨(S ∪ T) ∪ (V ∪ J),?_,?_⟩
  · simp only [Finset.coe_union]
    exact Set.union_subset (Set.union_subset hS hT) (Set.union_subset hV hJ)
  intro M _ F Z U hu P R o G W N data pos gen l ext tw inc m
  have H : modelsZF F := fun σ h => Z σ ((memZFC σ).mpr (.inr h))
  let _ : Nonempty (Elem F W) := ⟨⟨G,m⟩⟩
  let _ : Nonempty (Elem F U) := ⟨P⟩
  let B := inner F U
  let D := inner F W
  have tr := hu.2.1
  have sat := hu.2.2.2
  have abs := agree F H U tr (fun σ h => sat σ (by simp [h])) N l P
  have tf := truth F H U W tr (fun σ h => sat σ (by simp [h])) N l P R o.val G pos gen ext
  have sc := sep F Z U (restrictGround (fun _ h => by simp [h]) hu)
    P R o G W N data pos gen l ext tw inc m
  obtain ⟨⟨cl,make⟩,coll⟩ := tools B (fun σ h => sat σ (by simp [h]))
  have lift (y : Elem F W) : ∃ t : Elem F U, name F N P.val t.val ∧ val F N G t.val y.val := by
    obtain ⟨t,ht,nt,vy⟩ := (ext _).mp y.property
    exact ⟨⟨t,ht⟩,nt,vy⟩
  apply replaceOfCollect D φ sc
  intro w a total
  obtain ⟨τ,nt,va⟩ := lift a
  choose v nv vw using fun i => lift (w i)
  obtain ⟨d,hd⟩ := cl.bound τ P
  obtain ⟨b,hb⟩ := coll d (Fin.cons P (Fin.cons R v))
  obtain ⟨q,qg⟩ := gen.1.2.1
  let r : Elem F U := ⟨q,tr _ P.property _ (gen.1.1 _ qg)⟩
  obtain ⟨c,hc⟩ := make b P r (gen.1.1 _ qg)
  have nc : name F N P.val c.val := by
    apply (l.2.1 _ _).mpr
    intro z hz
    obtain ⟨t,_,j,k⟩ := (hc ⟨z,tr _ c.property _ hz⟩).mp hz
    exact ⟨t.val,(abs t).mp k,q,gen.1.1 _ qg,pairUp tr j⟩
  have vl := l.2.2.2.2.1 G
  obtain ⟨u,vu,_⟩ := vl.1 c.val
  refine ⟨⟨u,(ext u).mpr ⟨_,c.property,nc,vu⟩⟩,?_⟩
  intro x hx
  obtain ⟨i,⟨j,_,ij⟩,vx⟩ := (vl.2 τ.val a.val va x.val).mp hx
  obtain ⟨hi,hj,edge⟩ := graphDown tr (x := τ) ij
  let s : Elem F U := ⟨i,hi⟩
  have ns := (childOfName H l nt ij).1
  have atValue (t : Elem F U) (y : Elem F W) (tn : name F N P.val t.val)
      (vy : val F N G t.val y.val) :
      instanceRel D φ w x y ↔ ∃ p : Elem F U, F p.val G ∧
        Core.satisfies B f (slots P R p (assign v s t)) := by
    refine (tf (assign v s t) (assign w x y) ?_).trans ?_
    · rintro (_|(_|k))
      · exact ⟨tn,vy⟩
      · exact ⟨ns,vx⟩
      exact ⟨nv k,vw k⟩
    refine exists_congr fun p => and_congr_right' ?_
    let env' := slots P R p (assign v s t)
    have h := defn B env'
    rw [topGuard,Subsingleton.elim (env' ∘ (Fin.elim0 : Fin 0 → _))
      (Fin.elim0 : Fin 0 → Elem F U)] at h
    exact h.symm
  obtain ⟨y,hy⟩ := total x hx
  obtain ⟨t,tn,vy⟩ := lift y
  obtain ⟨p,pg,hp⟩ := (atValue t y tn vy).mp hy
  obtain ⟨z,hz⟩ := cl.pairs s p
  have zd := hd s p z ⟨⟨j,hj⟩,edge⟩ (gen.1.1 _ pg) hz
  obtain ⟨t',tb,h'⟩ := hb z zd ⟨t,(witnessReal B f P R v z t).mpr
    ⟨s,p,hz,(abs t).mpr tn,hp⟩⟩
  obtain ⟨s',p',k,n',f'⟩ := (witnessReal B f P R v z t').mp h'
  obtain ⟨es,ep⟩ := (pairEquality F H _ _ _ _ _ _ (pairUp tr k) (pairUp tr hz)).mp rfl
  obtain rfl : s' = s := Subtype.ext es
  obtain rfl : p' = p := Subtype.ext ep
  obtain ⟨y',vy',_⟩ := vl.1 t'.val
  have nt' := (abs t').mp n'
  let Y : Elem F W := ⟨y',(ext y').mpr ⟨_,t'.property,nt',vy'⟩⟩
  obtain ⟨e,he⟩ := cl.pairs t' r
  exact ⟨Y,(vl.2 c.val u vu y').mpr ⟨t'.val,⟨q,qg,e.val,(hc e).mpr
    ⟨t',tb,he,n'⟩,pairUp tr he⟩,vy'⟩,(atValue t' Y nt' vy').mpr ⟨p',pg,f'⟩⟩

theorem transfersZF (positive : Bool) (σ : L.Sentence) (h : σ ∈ ZF) :
    transfers.{w} positive σ := by
  rcases (memZF σ).mp h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|⟨_,φ,rfl⟩|⟨_,φ,rfl⟩
  · exact transfersExtensionality positive
  · exact transfersEmpty positive
  · exact transfersPairing positive
  · exact transfersUnion positive
  · exact transfersPower positive
  · exact transfersInfinity positive
  · exact transfersFoundation positive
  · exact transfersSeparation positive φ
  · exact transfersReplacement positive φ


theorem transfersOfZF (positive : Bool) (s : L.Sentence)
    (valid : ∀ {M : Type w} [Nonempty M] (F : M → M → Prop),
      modelsZF F → satisfies F s default) : transfers.{w} positive s := by
  classical
  obtain ⟨S,hS,k⟩ := supportFor.{w} s valid
  have all : ∀ σ : ↥S, transfers.{w} positive σ :=
    fun σ => transfersZF positive _ (hS σ.property)
  unfold transfers at all
  choose T h using all
  refine ⟨Finset.univ.biUnion T,?_,?_⟩
  · intro τ ht
    obtain ⟨σ,_,a⟩ := Finset.mem_biUnion.mp ht
    exact (h σ).1 a
  intro M _ F Z U hu P R o G W N data pos gen l ext tw inc m
  let _ : Nonempty (Elem F W) := ⟨⟨G,m⟩⟩
  let _ := interpret (inner F W)
  let _ : Elem F W ⊨ (S : L.Theory) := ⟨fun σ a =>
    (h ⟨σ,a⟩).2 F Z U (restrictGround (fun _ ht => Finset.mem_biUnion.mpr
      ⟨⟨σ,a⟩,Finset.mem_univ _,ht⟩) hu) P R o G W N data pos gen l ext tw inc m⟩
  exact entailsAt (S : L.Theory) s (default : Empty → Elem F W) k

open private Enumeration.fromChoice Enumeration.enumerate from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.HartogsChoice
open private pairImage pairImageSpec from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

theorem finiteLists : sufficient.{w} fun M _ F => ∀ a : M, ∃ t g, isOrdSet F t ∧
    graphOn F g t ∧ ∀ y, F y a → ∃ i, graphValue F g i y := by
  classical
  have valid {M : Type w} [Nonempty M] (F : M → M → Prop) (H : modelsZF F) :
      satisfies F Preservation.lists default := by
    apply (Preservation.listsReal F).mpr
    intro ac a
    obtain ⟨c,sel⟩ := Enumeration.fromChoice H a ac
    obtain ⟨r,hr,_⟩ := existsProduct F H a a
    obtain ⟨t,g,ot,hg,into,_,stop⟩ := Enumeration.enumerate H sel r
    refine ⟨t,g,ot,hg,?_⟩
    intro y hy
    by_contra n
    apply stop y hy
    intro i x v
    obtain ⟨p,k,_⟩ := pairExists F H x y
    exact ⟨into i x v,fun e => n ⟨i,e ▸ v⟩,p,(hr p).mpr ⟨x,into i x v,y,hy,k⟩,k⟩
  obtain ⟨S,hs,k⟩ := supportFor.{w} Preservation.lists valid
  refine ⟨insert choiceAx S,fun σ h => (memZFC σ).mpr
    ((Finset.mem_insert.mp h).imp id (@hs σ)),?_⟩
  intro M _ F sat
  let _ := interpret F
  let _ : M ⊨ (S : L.Theory) := ⟨fun σ h => sat σ (Finset.mem_insert_of_mem h)⟩
  exact (Preservation.listsReal F).mp (entailsAt (S : L.Theory) Preservation.lists
    (default : Empty → M) k) (sat _ (Finset.mem_insert_self ..))

private def candidateAt (F : A → A → Prop) (N : Names.Codes) (g G y j x : A) :=
  F x y ∧ ∃ s, graphValue F g j s ∧ val F N G s x

private def indices (N : Names.Codes) : Form (Option (Fin 3)) :=
  Core.exist (Preservation.hit N (a2 0) (a2 1) (a2 2) v1 v0)

private theorem indicesReal (N : Names.Codes) (g G y j : A) :
    Core.satisfies E (indices N) (fun i => i.elim j ![g,G,y]) ↔
      ∃ x, candidateAt E N g G y j x := by
  let _ := interpret E
  simp only [Core.satisfies,indices,Preservation.hit,existClause,Formula.realize_inf,
    memReal,realEval,oneReal,Option.elim,candidateAt]
  rfl

private theorem selectReal (N : Names.Codes) (I a g G i x : A) :
    instanceRel E (Preservation.selectCode N) ![I,a,g,G] i x ↔
      E i I ∧ ∃ y, graphValue E a i y ∧ ∃ j, candidateAt E N g G y j x ∧
        ∀ k, E k j → ¬ ∃ z, candidateAt E N g G y k z := by
  let _ := interpret E
  simp only [instanceRel,Core.satisfies,Preservation.selectCode,Preservation.hit,Core.ball,
    existClause,univClause,Formula.realize_inf,Formula.realize_imp,Formula.realize_not,
    memReal,realEval,oneReal,Option.elim,candidateAt]
  rfl

private theorem graphFromReplacement (H : modelsZF E) {W : A} [Nonempty (Elem E W)]
    (tw : Core.transSet E W) (φ : Rel n)
    (rep : satisfies (inner E W) (Core.replacement (pairImage φ)) default)
    (pairs : ∀ a b, ∃ z, kuratowski (inner E W) a b z)
    (v : Fin n → Elem E W) (a : Elem E W)
    (one : ∀ i, inner E W i a → ∃! x, instanceRel (inner E W) φ v i x) :
    ∃ f, graphOn (inner E W) f a ∧
      ∀ i x, graphValue (inner E W) f i x ↔ inner E W i a ∧ instanceRel (inner E W) φ v i x := by
  let F := inner E W
  have total (i) (hi : F i a) : ∃! z, instanceRel F (pairImage φ) v i z := by
    obtain ⟨x,hx,ux⟩ := one i hi
    obtain ⟨z,k⟩ := pairs i x
    refine ⟨z,(pairImageSpec φ v i z).mpr ⟨x,hx,k⟩,?_⟩
    intro t ht
    obtain ⟨y,hy,j⟩ := (pairImageSpec φ v i t).mp ht
    rw [ux y hy] at j
    exact Subtype.ext ((pairEquality E H _ _ _ _ _ _ (pairUp tw j) (pairUp tw k)).mpr ⟨rfl,rfl⟩)
  obtain ⟨f,hf⟩ := (replacementSemantics F _).mp rep a v total
  have spec (i x) : graphValue F f i x ↔ F i a ∧ instanceRel F φ v i x := by
    constructor
    · rintro ⟨z,hz,k⟩
      obtain ⟨j,hj,p⟩ := (hf z).mp hz
      obtain ⟨y,hy,l⟩ := (pairImageSpec φ v j z).mp p
      obtain ⟨e,d⟩ := (pairEquality E H _ _ _ _ _ _ (pairUp tw k) (pairUp tw l)).mp rfl
      rw [show i = j from Subtype.ext e,show x = y from Subtype.ext d]
      exact ⟨hj,hy⟩
    rintro ⟨hi,hx⟩
    obtain ⟨z,k⟩ := pairs i x
    exact ⟨z,(hf z).mpr ⟨i,hi,(pairImageSpec φ v i z).mpr ⟨x,hx,k⟩⟩,k⟩
  refine ⟨f,⟨⟨?_,?_⟩,?_⟩,spec⟩
  · intro i
    exact ⟨fun hi => (one i hi).exists.imp (fun _ h => (spec _ _).mpr ⟨hi,h⟩),
      fun ⟨x,h⟩ => ((spec i x).mp h).1⟩
  · intro i hi
    obtain ⟨x,hx,ux⟩ := one i hi
    exact ⟨x,(spec _ _).mpr ⟨hi,hx⟩,fun y h => ux y ((spec i y).mp h).2⟩
  intro z hz
  obtain ⟨i,hi,p⟩ := (hf z).mp hz
  obtain ⟨x,_,k⟩ := (pairImageSpec φ v i z).mp p
  exact ⟨i,hi,x,k⟩

theorem transfersChoice (positive : Bool) : transfers.{w} positive choiceAx := by
  classical
  obtain ⟨D,s,ns⟩ := names.{w}
  let bundle := s ⊓ (unionAx ⊓ (Core.separation (indices D) ⊓
    Core.replacement (pairImage (Preservation.selectCode D))))
  obtain ⟨S,hS,facts⟩ := transfersOfZF.{w} positive bundle (by
    intro M _ F H
    let _ := interpret F
    exact Formula.realize_inf.mpr ⟨(ns F).1.mpr ⟨((ns F).2 H).1,fun a b =>
      (pairExists F H a b).exists⟩,Formula.realize_inf.mpr ⟨H _ (by simp [Core.ZF]),
      Formula.realize_inf.mpr ⟨H _ (.inl (.inr ⟨_,_,rfl⟩)),H _ (.inr ⟨_,_,rfl⟩)⟩⟩⟩)
  obtain ⟨T,hT,tools⟩ := finiteClosure.{w}.and finiteLists
  refine ⟨S ∪ T,by rw [Finset.coe_union]; exact Set.union_subset hS hT,?_⟩
  intro M _ F Z U hu P R o G W N data pos gen l ext tw inc m
  have H : modelsZF F := fun σ h => Z σ ((memZFC σ).mpr (.inr h))
  let _ : Nonempty (Elem F W) := ⟨⟨G,m⟩⟩
  let _ : Nonempty (Elem F U) := ⟨P⟩
  let B := inner F U
  let Lw := inner F W
  let _ := interpret Lw
  have tr := hu.2.1
  have hw : Core.satisfies Lw bundle default :=
    facts F Z U (restrictGround Finset.subset_union_left hu) P R o G W N data pos gen l ext tw inc m
  unfold bundle Core.satisfies at hw
  obtain ⟨hd,h⟩ := Formula.realize_inf.mp hw
  obtain ⟨un,h⟩ := Formula.realize_inf.mp h
  obtain ⟨sep,rep⟩ := Formula.realize_inf.mp h
  have join := (unionSemantics Lw).mp un
  have pairs := ((ns Lw).1.mp hd).2
  let J : Elem F W := ⟨G,m⟩
  have abs (x y : Elem F W) : val Lw D J x y ↔ val F N G x.val y.val :=
    (((ns F).2 H).2.2 W tw hd).2.2.2.1 J x y |>.trans
      (valuationAgreement H ((ns F).2 H).1 l G x.val y.val)
  obtain ⟨cl,lists⟩ := tools B (fun σ h => hu.2.2.2 σ (Finset.mem_union_right _ h))
  apply (choiceSemantics Lw).mpr
  rintro I A ⟨fam,ne⟩
  obtain ⟨u,hu'⟩ := join A
  obtain ⟨v,hv⟩ := join u
  obtain ⟨b,hb⟩ := join v
  have bound (i y x : Elem F W) (iy : graphValue Lw A i y) (xy : Lw x y) : Lw x b := by
    obtain ⟨z,hz,_,_,p,hp,k⟩ := iy
    exact (hb x).mpr ⟨y,(hv y).mpr ⟨p,(hu' p).mpr ⟨z,hz,(k p).mpr (.inr rfl)⟩,
      (hp y).mpr (.inr rfl)⟩,xy⟩
  obtain ⟨τ,hτ,_,vb⟩ := (ext _).mp b.property
  obtain ⟨c,hc⟩ := cl.join ⟨τ,hτ⟩
  obtain ⟨e,he⟩ := cl.join c
  obtain ⟨t,g,ot,hg,sur⟩ := lists e
  let lift := fun x : Elem F U => (⟨x.val,inc _ x.property⟩ : Elem F W)
  let f := lift g
  have down {j x : Elem F W} (k : graphValue Lw f j x) :
      ∃ i a : Elem F U, lift i = j ∧ lift a = x ∧ B i t ∧ graphValue B g i a := by
    obtain ⟨hi,ha,h⟩ := graphDown tr (x := g) (graphUp tw k)
    exact ⟨⟨_,hi⟩,⟨_,ha⟩,rfl,rfl,(hg.1.1 _).mpr ⟨_,h⟩,h⟩
  let φ := Preservation.selectCode D
  let params := ![I,A,f,J]
  have select (i : Elem F W) (hi : Lw i I) : ∃! x, instanceRel Lw φ params i x := by
    obtain ⟨y,iy,uy⟩ := fam.1.2 i hi
    obtain ⟨d,hd⟩ := (separationSemantics Lw _).mp sep (lift t) ![f,J,y]
    have spec (j) : Lw j d ↔ Lw j (lift t) ∧ ∃ x, candidateAt Lw D f J y j x :=
      (hd j).trans (and_congr_right' (indicesReal D f J y j))
    have nonempty : ∃ j, F j d.val := by
      obtain ⟨x,xy⟩ := ne i hi y iy
      obtain ⟨a,⟨q,_,k⟩,ax⟩ := ((l.2.2.2.2.1 G).2 τ b.val vb x.val).mp (bound i y x iy xy)
      obtain ⟨ha,hq,j⟩ := graphDown tr (x := ⟨τ,hτ⟩) k
      let a' : Elem F U := ⟨a,ha⟩
      obtain ⟨z,hz,r,hr,_,_,zr⟩ := j
      have ae : B a' e := (he a').mpr ⟨r,(hc r).mpr ⟨z,hz,(zr r).mpr (.inl rfl)⟩,
        (hr a').mpr (.inl rfl)⟩
      obtain ⟨p,kp⟩ := sur a' ae
      obtain ⟨_,_,kp'⟩ := graphDown tw (x := f) (graphUp tr kp)
      exact ⟨p.val,(spec (lift p)).mpr ⟨(hg.1.1 p).mpr ⟨a',kp⟩,
        x,xy,lift a',kp',(abs _ _).mpr ax⟩⟩
    have reg := (foundationSemantics F).mp (H _ (by simp [Core.ZF]))
    obtain ⟨j,jd,minimal⟩ := reg d.val nonempty
    let p : Elem F W := ⟨j,tw _ d.property _ jd⟩
    obtain ⟨_,x,hx⟩ := (spec p).mp jd
    have least (k) (kp : Lw k p) : ¬ ∃ z, candidateAt Lw D f J y k z := by
      rintro ⟨z,zy,a,ka,az⟩
      obtain ⟨r,_,rfl,_,rt,_⟩ := down ka
      exact minimal _ kp ((spec _).mpr ⟨rt,z,zy,a,ka,az⟩)
    refine ⟨x,(selectReal D I A f J i x).mpr ⟨hi,y,iy,p,hx,least⟩,?_⟩
    intro z hz
    obtain ⟨_,y',iy',k,hz',lk⟩ := (selectReal D I A f J i z).mp hz
    obtain rfl := uy y' iy'
    obtain ⟨xy,a,pa,ax⟩ := hx
    obtain ⟨zy,b',kb,bz⟩ := hz'
    obtain ⟨r,s,er,es,rt,rs⟩ := down pa
    obtain ⟨q,u',eq,eu,qt,qu⟩ := down kb
    rcases ot.2.2.2.1 r rt q qt with e|rq|qr
    · subst q
      have ab : a = b' := es.symm.trans ((congrArg lift ((hg.1.2 _ rt).unique rs qu)).trans eu)
      rw [← ab] at bz
      exact Subtype.ext (((l.2.2.2.2.1 G).1 a.val).unique ((abs a z).mp bz) ((abs a x).mp ax))
    · exact (lk p (by rw [← er,← eq]; exact rq) ⟨x,xy,a,pa,ax⟩).elim
    exact (least k (by rw [← er,← eq]; exact qr) ⟨z,zy,b',kb,bz⟩).elim
  obtain ⟨g',gg,hg'⟩ := graphFromReplacement H tw φ rep pairs params I select
  refine ⟨g',gg,?_⟩
  intro i hi y iy
  obtain ⟨x,hx,_⟩ := select i hi
  obtain ⟨_,y',iy',_,⟨xy,_⟩,_⟩ := (selectReal D I A f J i x).mp hx
  exact ⟨x,(fam.1.2 _ hi).unique iy' iy ▸ xy,(hg' i x).mpr ⟨hi,hx⟩⟩

theorem transfersZFC (positive : Bool) (σ : L.Sentence) (h : σ ∈ ZFC) :
    transfers.{w} positive σ := by
  rcases (memZFC σ).mp h with rfl|a
  · exact transfersChoice positive
  exact transfersZF positive σ a

theorem transfersOfZFC (positive : Bool) (s : L.Sentence)
    (valid : ∀ {M : Type w} [Nonempty M] (F : M → M → Prop), modelsZF F →
      satisfies F choiceAx default → satisfies F s default) :
    transfers.{w} positive s := by
  classical
  obtain ⟨S,hS,f⟩ := transfersOfZF.{w} positive (choiceAx.imp s) (by
    intro M _ F H
    let _ := interpret F
    exact Formula.realize_imp.mpr (valid F H))
  obtain ⟨T,hT,c⟩ := transfersChoice.{w} positive
  refine ⟨S ∪ T,by rw [Finset.coe_union]; exact Set.union_subset hS hT,?_⟩
  intro M _ F Z U hu P R o G W N data pos gen l ext tw inc m
  let _ := interpret (inner F W)
  have h := f F Z U (restrictGround Finset.subset_union_left hu) P R o G W N data pos gen l ext tw inc m
  change Core.truth (inner F W) (choiceAx.imp s) default at h
  change Core.truth (inner F W) s default
  exact Formula.realize_imp.mp h
    (c F Z U (restrictGround Finset.subset_union_right hu) P R o G W N data pos gen l ext tw inc m)

theorem fragmentsOfSigns (collapse : transfers.{w} true CH)
    (cohen : transfers.{w} false CH.not) :
    Specs.JointFoundations.FND02.CHFragments.fragments_type.{w} := by
  intro Φ hΦ positive
  apply combine positive Φ (fun σ h => transfersZFC positive σ (hΦ h))
  cases positive
  · exact cohen
  exact collapse


/-- Finite preservation through any condition, with the ground theory chosen
before the ambient copy. This also supplies extensions for decision tests. -/
theorem fragmentsThrough (Φ : Finset L.Sentence) (hΦ : (Φ : L.Theory) ⊆ ZFC)
    (positive : Bool) :
    ∃ T : Finset L.Sentence, (T : L.Theory) ⊆ ZFC ∧
      ∀ {M : Type w} [Nonempty M] (F : M → M → Prop),
        (∀ σ ∈ ZFC, satisfies F σ default) →
        (∃ U, groundFor F T U) ∧
        ∀ U, groundFor F T U →
          (∃ P R t : Elem F U, forcingData (inner F U) positive P R t ∧
            isForcing F P.val R.val t.val) ∧
          ∀ (P R t : Elem F U), forcingData (inner F U) positive P R t →
            isForcing F P.val R.val t.val → ∀ p, F p P.val → ∃ (G W : M) (N : Names.Codes),
              F p G ∧ isGeneric F U P.val R.val G ∧ laws F N ∧
              (∀ y, F y W ↔ ∃ x, F x U ∧ name F N P.val x ∧ val F N G x y) ∧
              Core.transSet F W ∧ setIncl F U W ∧ F G W ∧
              ∀ σ ∈ Φ, Core.inside F {x | F x W} σ default := by
  classical
  have all : ∀ σ : ↥Φ, transfers.{w} positive σ :=
    fun σ => transfersZFC positive σ.val (hΦ σ.property)
  unfold transfers at all
  choose S hs using all
  obtain ⟨N,s,ns⟩ := names.{w}
  obtain ⟨V,hV,e⟩ := supportFor.{w} s (fun F H =>
    (ns F).1.mpr ⟨((ns F).2 H).1,fun x y => (pairExists F H x y).exists⟩)
  obtain ⟨D,hD,orders⟩ := forcingSupport.{w}
  let T := (Finset.univ.biUnion S) ∪ (V ∪ D)
  have tz : (T : L.Theory) ⊆ ZFC := by
    intro σ h
    rcases Finset.mem_union.mp h with a|b
    · obtain ⟨i,_,k⟩ := Finset.mem_biUnion.mp a
      exact (hs i).1 k
    rcases Finset.mem_union.mp b with c|d
    · exact (memZFC σ).mpr (.inr (hV c))
    exact hD d
  refine ⟨T,tz,?_⟩
  intro M _ F Z
  refine ⟨existsGround Z T tz,?_⟩
  intro U hu
  have tr := hu.2.1
  have sat := hu.2.2.2
  let _ : Nonempty (Elem F U) := by
    by_contra h
    exact hu.1 fun x hx => h ⟨⟨x,hx⟩⟩
  let B := inner F U
  constructor
  · obtain ⟨P,R,t,data,ord⟩ := orders B (fun σ h => sat σ
      (Finset.mem_union_right _ (Finset.mem_union_right _ h))) positive
    exact ⟨P,R,t,data,forcingUp tr ord⟩
  intro P R t data pos p hp
  have H : modelsZF F := fun σ h => Z σ ((memZFC σ).mpr (.inr h))
  obtain ⟨G,pg,gen⟩ := internalGenericThrough H (Z _ ((memZFC _).mpr (.inl rfl)))
    hu.2.2.1 pos hp
  let _ := interpret B
  let _ : Elem F U ⊨ (V : L.Theory) := ⟨fun σ h =>
    sat σ (Finset.mem_union_right _ (Finset.mem_union_left _ h))⟩
  have sm : Core.satisfies B s default := entailsAt (V : L.Theory) s
    (default : Empty → Elem F U) e
  obtain ⟨l,ev,ab⟩ := (ns F).2 H
  obtain ⟨W,v,tw,inc,m⟩ := extensionSet H (P := P) (R := R) (t := t) l ev tr
    (((ns B).1.mp sm).1) (ab U tr sm) pos gen.1
  refine ⟨G,W,N,pg,gen,l,v,tw,inc,m,?_⟩
  intro σ h
  exact (hs ⟨σ,h⟩).2 F Z U (restrictGround (fun _ a => Finset.mem_union_left _
    (Finset.mem_biUnion.mpr ⟨⟨σ,h⟩,Finset.mem_univ _,a⟩)) hu)
    P R t G W N data pos gen l v tw inc m


section Compact
open Filter

/-- Compactness with a distinguished internal ground. Each finite failure
uses its own ambient model and parameter assignment. -/
theorem compactGround {ι : Type} (u : ι) (φ : Form ι)
    (valid : ∀ {M : Type w} [Nonempty M] (F : M → M → Prop),
      (∀ σ ∈ ZFC, Core.satisfies F σ default) → ∀ v : ι → M,
      (∀ σ ∈ ZFC, Core.inside F {x | F x (v u)} σ default) →
      Core.satisfies F φ v) :
    ∃ S : Finset L.Sentence, (S : L.Theory) ⊆ ZFC ∧
    ∀ {M : Type w} [Nonempty M] (F : M → M → Prop),
      (∀ σ ∈ ZFC, Core.satisfies F σ default) → ∀ v : ι → M,
      (∀ σ ∈ S, Core.inside F {x | F x (v u)} σ default) →
      Core.satisfies F φ v := by
  classical
  by_contra h
  let I := Finset (↥ZFC)
  have bad (s : I) :
      ∃ (M : Type w) (_ : Nonempty M) (F : M → M → Prop) (v : ι → M),
        (∀ σ ∈ ZFC, Core.satisfies F σ default) ∧
        (∀ σ ∈ s, Core.inside F {x | F x (v u)} σ.val default) ∧
        ¬ Core.satisfies F φ v := by
    by_contra fail
    apply h
    refine ⟨s.image Subtype.val,?_,?_⟩
    · intro σ hs
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hs
      exact t.property
    intro M ne F Z v sat
    by_contra no
    exact fail ⟨M,ne,F,v,Z,fun σ hs => sat _ (Finset.mem_image_of_mem _ hs),no⟩
  choose M ne F v H using bad
  let : ∀ i, Nonempty (M i) := ne
  let : ∀ i, L.Structure (M i) := fun i => interpret (F i)
  let f := Ultrafilter.of (atTop : Filter I)
  let X := (f : Filter I).Product M
  let J : L.Structure X := inferInstance
  let E := fun x y : X => J.RelMap symbol ![x,y]
  have eqn : interpret E = J := by
    apply Structure.ext
    · funext n a
      exact nomatch a
    · funext n r a
      obtain ⟨rfl⟩ := r
      change J.RelMap symbol ![a 0,a 1] = J.RelMap symbol a
      apply congrArg (J.RelMap symbol)
      funext i
      fin_cases i <;> rfl
  let wv : ι → X := fun j => (fun i => v i j : (f : Filter I).Product M)
  have los {β : Type} (p : Form β) (r : β → ∀ i, M i) :
      Core.satisfies E p (fun j => (r j : (f : Filter I).Product M)) ↔
        ∀ᶠ i in f, Core.satisfies (F i) p (fun j => r j i) := by
    unfold Core.satisfies
    refine Iff.trans (iff_of_eq (congrArg (fun K : L.Structure X => @Formula.Realize L X K β p (fun j => (r j : (f : Filter I).Product M))) eqn)) ?_
    exact Ultraproduct.realize_formula_cast p r
  have Z : ∀ σ ∈ ZFC, Core.satisfies E σ default := by
    intro σ hs
    convert (los σ Empty.elim).mpr (Eventually.of_forall fun i => ?_) using 1
    · rw [Subsingleton.elim (default : Empty → X) (fun j => ((Empty.elim j : ∀ i, M i) : (f : Filter I).Product M))]
    exact (Subsingleton.elim (default : Empty → M i) (fun j => (Empty.elim j : ∀ i, M i) i)) ▸ (H i).1 σ hs
  have U : ∀ σ ∈ ZFC, Core.inside E {x | E x (wv u)} σ default := by
    intro σ hs
    let r : Option Empty → ∀ i, M i := fun j => j.elim (fun i => v i u) Empty.elim
    apply (setInterpretation E (wv u) σ default).mpr
    have a : ∀ᶠ i : I in (f : Filter I), (⟨σ,hs⟩ : ↥ZFC) ∈ i :=
      (eventually_ge_atTop ({⟨σ,hs⟩} : I)).filter_mono (Ultrafilter.of_le _) |>.mono
        fun i hi => hi (Finset.mem_singleton_self _)
    have b := (los (Core.translate (Core.mem none (some none)) some σ) r).mpr
      (a.mono fun i hi => by
        have d := (setInterpretation (F i) (v i u) σ default).mp ((H i).2.1 ⟨σ,hs⟩ hi)
        convert d using 1
        apply iff_of_eq
        unfold Core.satisfies Core.truth
        congr 1
        funext j
        rcases j with _|j
        · rfl
        exact nomatch j)
    change Core.satisfies E _ _
    convert b using 1
    apply iff_of_eq
    congr 1
    funext j
    rcases j with _|j
    · rfl
    exact nomatch j
  obtain ⟨i,hi⟩ := ((los φ (fun j i => v i j)).mp (valid E Z wv U)).exists
  exact (H i).2.2 hi
end Compact

namespace Signs
local notation "v6" => some v5
local notation "v7" => some v6

def dataCode (positive : Bool) : Form (Fin 3) :=
  if positive then
    exist (exist (exist (exist (Core.omegaSet v3 ⊓ Core.successorCardinal v3 v2 ⊓
      CollapseProof.buildF v3 v2 v1 v0 (↑₄ 0) (↑₄ 1) (↑₄ 2)))))
  else
    exist (exist (exist (exist (exist (Core.omegaTwo v4 ⊓
      Cohen.DataF v4 v3 (some (↑₄ 2)) v2 v1 v0 (some (↑₄ 0)) (some (↑₄ 1)))))))

private theorem twoReal (x : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (Core.omegaTwo x) s ↔
      Specs.JointFoundations.FND02.Cohen.second E (s x) :=
  (successorRealize E s x x).2.2

theorem dataReal (positive : Bool) (P R o : A) :
    Core.satisfies E (dataCode positive) ![P,R,o] ↔ forcingData E positive P R o := by
  let _ := interpret E
  cases positive <;>
    simp only [dataCode,forcingData,Bool.false_eq_true,ite_false,ite_true,and_assoc,Core.satisfies,
      existClause,Formula.realize_inf,ClosureProof.omReal,ClosureProof.succReal,
      CollapseProof.buildReal,twoReal,Cohen.rData,Option.elim] <;> rfl

def genericCode (U P R G : α) : Form α :=
  Core.subset G P ⊓ exist (Core.mem v0 (some G)) ⊓
    ball G (ball (some P) ((Core.eval (↑₂ R) v1 v0).imp (Core.mem v0 (↑₂ G)))) ⊓
    ball G (ball (some G) (bex (↑₂ G) (Core.eval (↑₃ R) v0 v2 ⊓ Core.eval (↑₃ R) v0 v1))) ⊓
    ball U ((Cohen.DenseF (some P) (some R) v0).imp (bex (some G) (Core.mem v0 v1)))

theorem genericReal (U P R G : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (genericCode U P R G) s ↔
      isGeneric E (s U) (s P) (s R) (s G) := by
  let _ := interpret E
  simp only [genericCode,isGeneric,isFilter,filterOn,Set.Nonempty,Set.mem_ofPred_eq,
    Core.subset,Core.ball,Core.bex,univClause,existClause,Formula.realize_imp,
    Formula.realize_inf,memReal,realEval,Cohen.rDense,stronger,Option.elim,and_assoc]

def extensionCode (N : Names.Codes) (U P G W : α) : Form α :=
  Core.univ ((Core.mem v0 (some W)).iff (bex (some U) (closedApp N.nameF (↑₂ P) v0 ⊓
    useOne N.valF (↑₂ G) v0 v1)))

theorem extensionReal (N : Names.Codes) (U P G W : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (extensionCode N U P G W) s ↔
      ∀ y, E y (s W) ↔ ∃ x, E x (s U) ∧ name E N (s P) x ∧ val E N (s G) x y := by
  let _ := interpret E
  simp only [extensionCode,Core.bex,univClause,existClause,Formula.realize_iff,
    Formula.realize_inf,memReal,closedReal,oneReal,name,val,Option.elim]

def testCode (positive : Bool) (N : Names.Codes) (σ : L.Sentence) : Form (Fin 6) :=
  (Core.transitiveSet 0 ⊓ Cohen.CountF 0 ⊓ Core.mem 2 0 ⊓ Core.mem 3 0 ⊓ Core.mem 4 0 ⊓
    Core.translate (Core.mem none (some 0)) ![2,3,4] (dataCode positive) ⊓
    Cohen.ForceF 2 3 4 ⊓ genericCode 0 2 3 5 ⊓ extensionCode N 0 2 5 1 ⊓
    Core.transitiveSet 1 ⊓ Core.subset 0 1 ⊓ Core.mem 5 1).imp
      (Core.translate (Core.mem none (some 1)) Empty.elim σ)

def Full (F : A → A → Prop) := ∀ σ ∈ ZFC, Core.satisfies F σ default

def testProp (F : A → A → Prop) (positive : Bool) (N : Names.Codes)
    (σ : L.Sentence) (s : Fin 6 → A) :=
  Core.transSet F (s 0) → atMostCountable F (s 0) →
    ∀ (a : F (s 2) (s 0)) (b : F (s 3) (s 0)) (c : F (s 4) (s 0)),
      forcingData (inner F (s 0)) positive ⟨s 2,a⟩ ⟨s 3,b⟩ ⟨s 4,c⟩ →
      isForcing F (s 2) (s 3) (s 4) → isGeneric F (s 0) (s 2) (s 3) (s 5) →
      (∀ y, F y (s 1) ↔ ∃ x, F x (s 0) ∧ name F N (s 2) x ∧ val F N (s 5) x y) →
      Core.transSet F (s 1) → setIncl F (s 0) (s 1) → F (s 5) (s 1) →
      Core.inside F {x | F x (s 1)} σ default

theorem testReal (positive : Bool) (N : Names.Codes) (σ : L.Sentence) (s : Fin 6 → A) :
    Core.satisfies E (testCode positive N σ) s ↔ testProp E positive N σ s := by
  let _ := interpret E
  have data (a : E (s 2) (s 0)) (b : E (s 3) (s 0)) (c : E (s 4) (s 0)) :
      forcingData (inner E (s 0)) positive ⟨s 2,a⟩ ⟨s 3,b⟩ ⟨s 4,c⟩ ↔
      Core.truth E (Core.translate (Core.mem none (some 0)) ![2,3,4] (dataCode positive)) s := by
    let _ : Nonempty (Elem E (s 0)) := ⟨⟨s 2,a⟩⟩
    exact (dataReal positive _ _ _).symm.trans (interpretation E {x | E x (s 0)}
      _ _ _ ![⟨s 2,a⟩,⟨s 3,b⟩,⟨s 4,c⟩] s (by intro i; fin_cases i <;> rfl) (fun _ => Iff.rfl))
  have out := interpretation E {x | E x (s 1)} (Core.mem none (some 1))
    Empty.elim σ default s (fun i => nomatch i) (fun _ => Iff.rfl)
  simp only [testCode,Core.satisfies,Formula.realize_imp,Formula.realize_inf,memReal,
    Core.transitiveSet,Core.ball,Core.subset,univClause,Cohen.rCount,Cohen.rForce,
    genericReal,extensionReal,Option.elim,and_imp]
  constructor
  · intro h tr ct a b c d po g v tw inc m
    exact out.mpr (h tr ct a b c ((data a b c).mp d) po g v tw inc m)
  intro h tr ct a b c d po g v tw inc m
  exact out.mp (h tr ct a b c ((data a b c).mpr d) po g v tw inc m)

theorem Full.zf (z : Full E) : modelsZF E := fun σ h => z σ ((memZFC σ).mpr (.inr h))
theorem Full.ac (z : Full E) : Core.satisfies E choiceAx default :=
  z _ ((memZFC _).mpr (.inl rfl))

structure Scene (F : A → A → Prop) (positive : Bool) (U W : A)
    (P R t : Elem F U) (G : A) (N : Names.Codes) : Prop where
  ambient : Full F
  tr : Core.transSet F U
  count : atMostCountable F U
  base : ∀ σ ∈ ZFC, Core.inside F {x | F x U} σ default
  data : forcingData (inner F U) positive P R t
  pos : isForcing F P.val R.val t.val
  gen : isGeneric F U P.val R.val G
  law : laws F N
  ext : ∀ y, F y W ↔ ∃ x, F x U ∧ name F N P.val x ∧ val F N G x y
  tw : Core.transSet F W
  inc : setIncl F U W
  mem : F G W

section
variable {U W : A} {P R t : Elem E U} {G : A} {N : Names.Codes} {positive : Bool}
variable (h : Scene E positive U W P R t G N)
include h

theorem Scene.ground (S : Finset L.Sentence) (hs : (S : L.Theory) ⊆ ZFC) :
    groundFor E S U :=
  ⟨fun e => e _ P.property,h.tr,h.count,fun σ hσ => h.base σ (hs hσ)⟩

theorem Scene.groundFull [Nonempty (Elem E U)] : Full (inner E U) := h.base

theorem Scene.after [Nonempty (Elem E W)] : Full (inner E W) := by
  intro σ hσ
  obtain ⟨S,hS,k⟩ := transfersZFC.{w} positive σ hσ
  exact k E h.ambient U (h.ground S hS) P R t G W N h.data h.pos h.gen h.law h.ext h.tw h.inc h.mem
end

theorem transferFull (positive : Bool) (σ : L.Sentence)
    (prove : ∀ {M : Type w} [Nonempty M] (F : M → M → Prop)
      (U W : M) (P R t : Elem F U) (G : M) (N : Names.Codes),
      Scene F positive U W P R t G N → Core.inside F {x | F x W} σ default) :
    transfers.{w} positive σ := by
  obtain ⟨N,_,ns⟩ := names.{w}
  obtain ⟨S,hS,k⟩ := compactGround.{w} 0 (testCode positive N σ) (by
    intro M _ F Z v hu
    apply (testReal positive N σ v).mpr
    intro tr ct a b c d po g ex tw inc m
    exact prove F (v 0) (v 1) ⟨_,a⟩ ⟨_,b⟩ ⟨_,c⟩ (v 5) N
      ⟨Z,tr,ct,hu,d,po,g,((ns F).2 (Full.zf Z)).1,ex,tw,inc,m⟩)
  refine ⟨S,hS,?_⟩
  intro M _ F Z U hu P R o G W D d po g l ex tw inc m
  let v := ![U,W,P.val,R.val,o.val,G]
  have t := (testReal positive N σ v).mp (k F Z v hu.2.2.2)
  exact t hu.2.1 hu.2.2.1 P.property R.property o.property d po g
    (changeCodes (Full.zf Z) l ((ns F).2 (Full.zf Z)).1 ex) tw inc m

open private Arithmetic.uniform from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02
open private useT useReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicTruth

/-- Every countable ground family of dense sets has a dense set of
simultaneous refinements for a countably closed order. -/
theorem simultaneous (Z : Full E) {a P R t d : A} (ha : leastInductive E a)
    (po : isForcing E P R t) (cl : countablyClosed E P R)
    (ct : injectsInto E d a) :
    ∃ B, dense E P R B ∧ ∀ r, E r B → ∀ D, E D d → dense E P R D →
      ∃ q, E q D ∧ stronger E R r q := by
  have H := Z.zf
  obtain ⟨f,hf,rng,inj⟩ := ct
  let good := fun r => ∀ D, E D d → dense E P R D → ∃ q, E q D ∧ stronger E R r q
  obtain ⟨B,hB⟩ := cut H P good (k := 3)
    (ball (some 0) ((Cohen.DenseF (↑₂ 1) (↑₂ 2) v0).imp
      (bex v0 (Core.eval (↑₃ 2) v2 v0)))) ![d,P,R] (by
        intro r
        let _ := interpret E
        simp only [good,Core.satisfies,Core.ball,Core.bex,univClause,existClause,
          Formula.realize_imp,Formula.realize_inf,Cohen.rDense,memReal,realEval,stronger,Option.elim]
        rfl)
  refine ⟨B,⟨fun r h => ((hB r).mp h).1,?_⟩,fun r h => ((hB r).mp h).2⟩
  intro p hp
  obtain ⟨g,⟨z,hz,st⟩,tot,memP,adv⟩ := sequenceExists (U := d) H Z.ac ha inj po hp
  have mono := pathMono H ha po tot memP adv
  obtain ⟨u,gu,_⟩ := exactGraph E H (n := 1) (stageF (↑₂ 0) v1 v0) ![g] a (by
    intro i hi
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,stageReal,Option.elim]
    exact tot i hi)
  have read (i q) : graphValue E u i q ↔ E i a ∧ stage E g i q :=
    (gu.2 i q).trans (and_congr_right' (stageReal _ _ _ _))
  obtain ⟨a',ha',lb⟩ := cl
  have e : a' = a := extSet H fun i => ⟨ha'.2 a ha.1 i,ha.2 a' ha'.1 i⟩
  subst a'
  obtain ⟨r,hr,low⟩ := lb u ⟨gu.1,fun i q v => memP i q ((read i q).mp v).1
    ((read i q).mp v).2,fun i j q s ij v w =>
      mono i q ((read i q).mp v).1 ((read i q).mp v).2 j ((read j s).mp w).1 ij s
        ((read j s).mp w).2⟩
  refine ⟨r,(hB r).mpr ⟨hr,?_⟩,low z p ((read z p).mpr ⟨hz,st⟩)⟩
  intro D hD denseD
  obtain ⟨i,fi,_⟩ := hf.1.2 D hD
  have hi := rng D i fi
  obtain ⟨j,hj,s⟩ := ha.1.2 i hi
  obtain ⟨q,hq,_⟩ := tot i hi
  obtain ⟨b,hb,_,meet⟩ := adv i j q hi s hq
  exact ⟨b,meet D hD fi denseD,low j b ((read j b).mpr ⟨hj,hb⟩)⟩

def bitF (C : Atomic.Codes) (N : Names.Codes) (P R t x i p : α) :=
  exist (useOne N.checkF (some t) (some i) v0 ⊓
    useT C.member (some P) (some R) v0 (some x) (some p))

def bit (F : A → A → Prop) (C : Atomic.Codes) (N : Names.Codes) (P R t x i p : A) :=
  ∃ y, check F N t i y ∧ test F C.member P R y x p

theorem bitReal (C : Atomic.Codes) (N : Names.Codes) (P R t x i p : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (bitF C N P R t x i p) s ↔
      bit E C N (s P) (s R) (s t) (s x) (s i) (s p) := by
  let _ := interpret E
  simp only [bitF,bit,check,existClause,Formula.realize_inf,oneReal,useReal,Option.elim]

def decidesF (C : Atomic.Codes) (N : Names.Codes) (P R t x i p : α) :=
  Core.mem p P ⊓ (bitF C N P R t x i p ⊔
    (bex P (Core.eval (some R) v0 (some p) ⊓
      bitF C N (some P) (some R) (some t) (some x) (some i) v0)).not)

def decides (F : A → A → Prop) (C : Atomic.Codes) (N : Names.Codes) (P R t x i p : A) :=
  F p P ∧ (bit F C N P R t x i p ∨ ¬ ∃ q, F q P ∧ stronger F R q p ∧ bit F C N P R t x i q)

theorem decidesReal (C : Atomic.Codes) (N : Names.Codes) (P R t x i p : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (decidesF C N P R t x i p) s ↔
      decides E C N (s P) (s R) (s t) (s x) (s i) (s p) := by
  let _ := interpret E
  simp only [decidesF,decides,Core.bex,existClause,Formula.realize_inf,Formula.realize_sup,
    Formula.realize_not,memReal,realEval,bitReal,Option.elim,stronger]

theorem decideBits (Z : Full E) {a P R t : A} (ha : leastInductive E a)
    (po : isForcing E P R t) (cl : countablyClosed E P R)
    (C : Atomic.Codes) (N : Names.Codes) (x : A) :
    ∃ B, dense E P R B ∧ ∀ r, E r B → ∀ i, E i a →
      ∃ q, decides E C N P R t x i q ∧ stronger E R r q := by
  have H := Z.zf
  let D := fun i d => ∀ p, E p d ↔ decides E C N P R t x i p
  let φ : Rel 4 := univ ((Core.mem v0 v1).iff
    (decidesF C N (↑₃ 0) (↑₃ 1) (↑₃ 2) (↑₃ 3) v2 v0))
  let ψ : Rel 4 := univ ((Core.mem v0 v2).iff
    (decidesF C N (↑₃ 0) (↑₃ 1) (↑₃ 2) (↑₃ 3) v1 v0))
  let _ := interpret E
  have real (i d) : instanceRel E φ ![P,R,t,x] i d ↔ D i d := by
    simp only [instanceRel,Core.satisfies,φ,univClause,Formula.realize_iff,memReal,decidesReal,
      Option.elim,D]
    rfl
  have tot (i) : ∃! d, D i d := by
    obtain ⟨d,k⟩ := cut H P (decides E C N P R t x i) (k := 5)
      (decidesF C N (some 0) (some 1) (some 2) (some 3) (some 4) v0) ![P,R,t,x,i]
      (fun _ => decidesReal _ _ _ _ _ _ _ _ _)
    have h : D i d := fun p => (k p).trans ⟨And.right,fun a => ⟨a.1,a⟩⟩
    exact ⟨d,h,fun e he => extSet H fun p => (he p).trans (h p).symm⟩
  obtain ⟨u,hu,_⟩ := exactImage E H φ ![P,R,t,x] a
    (fun i _ => by simp_rw [real]; exact tot i)
  simp_rw [real] at hu
  obtain ⟨f,g,k⟩ := Arithmetic.uniform H Z.ac u a (fun d i => D i d) ψ ![P,R,t,x] (by
    intro d i
    simp only [instanceRel,Core.satisfies,ψ,univClause,Formula.realize_iff,memReal,decidesReal,
      Option.elim,D]
    rfl) (fun d hd => (hu d).mp hd)
  have ct : injectsInto E u a := ⟨f,g,fun d i v => (k d i v).1,
    fun d e i v w => (tot i).unique (k d i v).2 (k e i w).2⟩
  obtain ⟨B,hB,h⟩ := simultaneous Z ha po cl ct
  refine ⟨B,hB,?_⟩
  intro r hr i hi
  obtain ⟨d,hd,_⟩ := tot i
  have den : dense E P R d := by
    refine ⟨fun p hp => ((hd p).mp hp).1,?_⟩
    intro p hp
    by_cases b : ∃ q, E q P ∧ stronger E R q p ∧ bit E C N P R t x i q
    · obtain ⟨q,hq,j,k⟩ := b
      exact ⟨q,(hd q).mpr ⟨hq,.inl k⟩,j⟩
    exact ⟨p,(hd p).mpr ⟨hp,.inr b⟩,po.1.1.2.2.1 _ hp⟩
  obtain ⟨q,hq,rq⟩ := h r hr d ((hu d).mpr ⟨i,hi,hd⟩) den
  exact ⟨q,(hd q).mp hq,rq⟩

open private closeZero from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private pairDown from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names

section
variable {U W : A}
local notation "B" => inner E U
local notation "D" => Elem E U
local notation "Lw" => inner E W
local notation "Y" => Elem E W

def lift (inc : setIncl E U W) (x : D) : Y := ⟨x.val,inc _ x.property⟩

omit [Nonempty A] in
theorem liftSub (tr : Core.transSet E U) (inc : setIncl E U W)
    {x y : D} (a : setIncl B x y) : setIncl Lw (lift inc x) (lift inc y) :=
  fun z hz => a ⟨z.val,tr _ x.property _ hz⟩ hz

omit [Nonempty A] in
theorem liftGraph (tr : Core.transSet E U) (tw : Core.transSet E W)
    (inc : setIncl E U W) {f a : D} (g : graphOn B f a) :
    graphOn Lw (lift inc f) (lift inc a) := by
  have total (i : Y) (hi : Lw i (lift inc a)) : ∃! y, graphValue Lw (lift inc f) i y := by
    let j : D := ⟨i.val,tr _ a.property _ hi⟩
    obtain ⟨y,v,uniq⟩ := g.1.2 j hi
    obtain ⟨_,_,k⟩ := graphDown tw (x := lift inc f) (graphUp tr v)
    refine ⟨lift inc y,k,?_⟩
    intro z w
    obtain ⟨_,hz,l⟩ := graphDown tr (x := f) (graphUp tw w)
    exact Subtype.ext (congrArg (fun a : D => a.val) (uniq ⟨z.val,hz⟩ l))
  refine ⟨⟨fun i => ⟨fun hi => (total i hi).exists,?_⟩,total⟩,?_⟩
  · rintro ⟨y,v⟩
    obtain ⟨hi,hy,k⟩ := graphDown tr (x := f) (graphUp tw v)
    exact (g.1.1 ⟨i.val,hi⟩).mpr ⟨⟨y.val,hy⟩,k⟩
  intro z hz
  obtain ⟨i,hi,y,k⟩ := g.2 ⟨z.val,tr _ f.property _ hz⟩ hz
  obtain ⟨_,_,l⟩ := pairDown tw (z := z) (pairUp tr k)
  exact ⟨lift inc i,hi,lift inc y,l⟩

omit [Nonempty A] in
theorem liftInj (tr : Core.transSet E U) (tw : Core.transSet E W)
    (inc : setIncl E U W) {a b : D} (j : injectsInto B a b) :
    injectsInto Lw (lift inc a) (lift inc b) := by
  obtain ⟨f,g,r,k⟩ := j
  refine ⟨lift inc f,liftGraph tr tw inc g,?_,?_⟩
  · intro x y v
    obtain ⟨hx,hy,e⟩ := graphDown tr (x := f) (graphUp tw v)
    exact r ⟨x.val,hx⟩ ⟨y.val,hy⟩ e
  intro x y z v w
  obtain ⟨hx,hz,e⟩ := graphDown tr (x := f) (graphUp tw v)
  obtain ⟨hy,_,d⟩ := graphDown tr (x := f) (graphUp tw w)
  exact Subtype.ext (congrArg (fun a : D => a.val) (k ⟨x.val,hx⟩ ⟨y.val,hy⟩ ⟨z.val,hz⟩ e d))

omit [Nonempty A] in
theorem nextLift (tr : Core.transSet E U) (inc : setIncl E U W) {x y : D}
    (s : nextSet B x y) : nextSet Lw (lift inc x) (lift inc y) := by
  intro z
  constructor
  · intro hz
    rcases (s ⟨z.val,tr _ y.property _ hz⟩).mp hz with h|e
    · exact .inl h
    exact .inr (Subtype.ext (congrArg (fun a : D => a.val) e))
  rintro (h|rfl)
  · exact (s ⟨z.val,tr _ x.property _ h⟩).mpr (.inl h)
  exact (s x).mpr (.inr rfl)

variable {P R t : Elem E U} {G : A} {N : Names.Codes} {positive : Bool}
variable (h : Scene E positive U W P R t G N)
include h

theorem Scene.omega [Nonempty D] [Nonempty Y] {a : D} (ha : leastInductive B a) :
    leastInductive Lw (lift h.inc a) := by
  have H := h.after.zf
  have vz (z : D) (v : voidSet B z) : voidSet Lw (lift h.inc z) :=
    fun x hx => v ⟨x.val,h.tr _ z.property _ hx⟩ hx
  constructor
  · obtain ⟨z,hz,v⟩ := ha.1.1
    refine ⟨⟨_,hz,vz z v⟩,?_⟩
    intro x hx
    obtain ⟨y,hy,s⟩ := ha.1.2 ⟨x.val,h.tr _ a.property _ hx⟩ hx
    exact ⟨lift h.inc y,hy,nextLift h.tr h.inc s⟩
  intro b hb
  by_contra bad
  obtain ⟨x,hx,no⟩ := not_forall.mp bad |>.imp (fun x k => not_imp.mp k)
  obtain ⟨d,hd⟩ := cut H (lift h.inc a) (fun i => ¬ Lw i b) (k := 1)
    (Core.mem none (some 0)).not ![b] (by
      intro i
      let _ := interpret Lw
      simp only [Core.satisfies,Formula.realize_not,memReal,Option.elim]
      rfl)
  obtain ⟨y,hy,min⟩ := (foundationSemantics Lw).mp (H _ (by simp [Core.ZF])) d
    ⟨x,(hd x).mpr ⟨hx,no⟩⟩
  obtain ⟨ya,yb⟩ := (hd y).mp hy
  let j : D := ⟨y.val,h.tr _ a.property _ ya⟩
  rcases ((omegaOrder B h.groundFull.zf a ha).2 j ya).2.2.1 with v|⟨i,hi,s⟩
  · exact yb (closeZero H hb (vz j v))
  apply yb
  apply closeNext H hb (x := lift h.inc i) _ (nextLift h.tr h.inc s)
  by_contra ib
  exact min _ ((nextLift h.tr h.inc s _).mpr (.inr rfl)) ((hd _).mpr ⟨hi,ib⟩)

theorem Scene.checks [Nonempty D] :
    ∃ K : Names.Codes, laws B K ∧ laws E K ∧ evaluations E K ∧ absolute E K U := by
  obtain ⟨K,s,k⟩ := names.{w}
  have l := (k B).2 h.groundFull.zf
  have u := (k E).2 h.ambient.zf
  exact ⟨K,l.1,u.1,u.2.1,u.2.2 U h.tr ((k B).1.mpr
    ⟨l.1,fun x y => (pairExists B h.groundFull.zf x y).exists⟩)⟩

theorem Scene.noReals [Nonempty D] {a : D} (ha : leastInductive B a)
    (po : isForcing B P R t) (cl : countablyClosed B P R)
    (y : Y) (sub : setIncl Lw y (lift h.inc a)) : E y.val U := by
  obtain ⟨K,lk,ke,ev,ab⟩ := h.checks
  obtain ⟨C,S,hS,k⟩ := atomicSupport.{w}
  have supp := k B (h.ground S hS).2.2.2
  obtain ⟨x',hx,nx,vx⟩ := (changeCodes h.ambient.zf h.law ke h.ext _).mp y.property
  let x : D := ⟨x',hx⟩
  obtain ⟨ord,g⟩ := restrictGeneric h.tr P R t.val G h.pos h.gen
  obtain ⟨d,dd,hit⟩ := decideBits h.groundFull ha po cl C K x
  obtain ⟨r,rg,rd⟩ := g.2 d dd
  have mono {i p q : D} (hp : B p P) (hq : B q P) (qp : stronger B R q p)
      (v : bit B C K P R t x i p) : bit B C K P R t x i q := by
    obtain ⟨z,cz,vz⟩ := v
    exact ⟨z,cz,monoM ((suppReal C).mp supp P R).1 ord hp hq qp vz⟩
  have read (i : D) (hi : B i a) : E i.val y.val ↔ bit B C K P R t x i r := by
    obtain ⟨z,cz,_⟩ := (lk.2.2.1 t).1 i
    have c := (ab.2.1 t i z).mp cz
    have v := (atomicInCopy h.ambient.zf h.tr supp ke P R t.val G h.pos h.gen z x i.val
      y.val (ev.1 _ _ h.pos.2.1 _ _ c) nx ((ev.2.2.1 _ _ _ _ h.pos h.gen.1).1 _ _ c) vx).1
    constructor
    · intro m
      obtain ⟨p,pg,u⟩ := v.mp m
      obtain ⟨q,⟨hq,dec⟩,rq⟩ := hit r rd i hi
      rcases dec with yes|no
      · exact mono hq (g.1.1 r rg) rq yes
      obtain ⟨s,sg,sr,sp⟩ := g.1.2.2.2 r rg p pg
      exact (no ⟨s,g.1.1 s sg,ord.2 _ _ _ (g.1.1 _ sg) (g.1.1 _ rg) hq sr rq,
        mono (g.1.1 _ pg) (g.1.1 _ sg) sp ⟨z,cz,u⟩⟩).elim
    rintro ⟨z',cz',w⟩
    rw [(lk.2.2.1 t).1 i |>.unique cz' cz] at w
    exact v.mpr ⟨r,rg,w⟩
  obtain ⟨b,hb⟩ := cut h.groundFull.zf a (fun i => bit B C K P R t x i r) (k := 5)
    (bitF C K (some 0) (some 1) (some 2) (some 3) none (some 4)) ![P,R,t,x,r]
    (fun _ => bitReal _ _ _ _ _ _ _ _ _)
  have eq : y.val = b.val := by
    apply extSet h.ambient.zf
    intro i
    constructor
    · intro m
      have ia := sub ⟨i,h.tw _ y.property _ m⟩ m
      let j : D := ⟨i,h.tr _ a.property _ ia⟩
      exact (hb j).mpr ⟨ia,(read j ia).mp m⟩
    intro m
    let j : D := ⟨i,h.tr _ b.property _ m⟩
    obtain ⟨ia,d⟩ := (hb j).mp m
    exact (read j ia).mpr d
  exact eq.symm ▸ b.property
end

section
variable {U W : A}
local notation "B" => inner E U
local notation "D" => Elem E U
local notation "Lw" => inner E W
local notation "Y" => Elem E W
variable {P R t : Elem E U} {G : A} {N : Names.Codes} {positive : Bool}
variable (h : Scene E positive U W P R t G N)
include h

theorem Scene.ord [Nonempty Y] {a : D} (oa : isOrdSet B a) :
    isOrdSet Lw (lift h.inc a) := by
  have step {x : D} (tr : Core.transSet B x) : Core.transSet Lw (lift h.inc x) := by
    intro y hy
    exact liftSub h.tr h.inc (tr ⟨y.val,h.tr _ x.property _ hy⟩ hy)
  exact ordOfTransitiveMembers h.after.zf (step oa.1) fun y hy =>
    step (x := ⟨y.val,h.tr _ a.property _ hy⟩) (ordMember oa (i := ⟨y.val,h.tr _ a.property _ hy⟩) hy).1

theorem Scene.successorLe [Nonempty D] [Nonempty Y] {a b : D} {k : Y}
    (ab : isSuccessorCardinal B a b) (ak : isSuccessorCardinal Lw (lift h.inc a) k) :
    setIncl Lw (lift h.inc b) k := by
  have ob := h.ord ab.2.1.1
  have cmp := ordinalComparison Lw h.after.zf _ _ ob ak.2.1.1
  apply cmp.2.2.2.1.mpr
  rcases cmp.1 with l|e|r
  · exact .inl l
  · exact .inr e
  let j : D := ⟨k.val,h.tr _ b.property _ r⟩
  have sm := (((successorBounds B h.groundFull.zf a b ab).2.2 j).mp r).2
  exact ((successorBounds Lw h.after.zf _ _ ak).1 (liftInj h.tr h.tw h.inc sm)).elim

theorem Scene.unionFunction [Nonempty Y] {a b : D}
    (part : ∀ p, B p P → ∃ d, graphOn B p d ∧ setIncl B d a ∧
      ∀ x y, graphValue B p x y → B y b)
    (order : ∀ q, B q P → ∀ p, B p P → stronger B R q p → setIncl B p q)
    (dom : ∀ x, B x a → ∃ d, dense B P R d ∧ ∀ p, B p d → ∃ y, graphValue B p x y) :
    ∃ f : Y, finiteSeq Lw (lift h.inc b) (lift h.inc a) f ∧
      ∀ (p x y : D), E p.val G → graphValue B p x y →
        graphValue Lw f (lift h.inc x) (lift h.inc y) := by
  let u := lift h.inc
  obtain ⟨f,hf⟩ := (unionSemantics Lw).mp (h.after.zf _ (by simp [Core.ZF])) ⟨G,h.mem⟩
  have g := (restrictGeneric h.tr P R t.val G h.pos h.gen).2
  have into (p x y : D) (pg : E p.val G) (v : graphValue B p x y) :
      graphValue Lw f (u x) (u y) := by
    obtain ⟨z,hz,k⟩ := v
    obtain ⟨_,_,j⟩ := pairDown h.tw (z := u z) (pairUp h.tr k)
    exact ⟨u z,(hf _).mpr ⟨u p,pg,hz⟩,j⟩
  have read {x y : Y} (v : graphValue Lw f x y) :
      ∃ p i j : D, E p.val G ∧ graphValue B p i j ∧ u i = x ∧ u j = y := by
    obtain ⟨z,hz,k⟩ := v
    obtain ⟨p,pg,zp⟩ := (hf z).mp hz
    let q : D := ⟨p.val,h.tr _ P.property _ (h.gen.1.1 _ pg)⟩
    obtain ⟨hi,hj,l⟩ := graphDown h.tr (x := q)
      (show graphValue E q.val x.val y.val from ⟨z.val,zp,pairUp h.tw k⟩)
    exact ⟨q,⟨_,hi⟩,⟨_,hj⟩,pg,l,rfl,rfl⟩
  have total (x : Y) (hx : Lw x (u a)) : ∃! y, graphValue Lw f x y := by
    let i : D := ⟨x.val,h.tr _ a.property _ hx⟩
    obtain ⟨d,hd,e⟩ := dom i hx
    obtain ⟨p,pg,pd⟩ := g.2 d hd
    obtain ⟨j,v⟩ := e p pd
    refine ⟨u j,into p i j pg v,?_⟩
    intro y w
    obtain ⟨q,i',j',qg,w',ei,rfl⟩ := read w
    have ii : i' = i := Subtype.ext (congrArg (fun z : Y => z.val) ei)
    subst i'
    obtain ⟨r,rg,rp,rq⟩ := g.1.2.2.2 p pg q qg
    have hr := g.1.1 r rg
    obtain ⟨m,gm,_⟩ := part r hr
    have vr : graphValue B r i j := v.imp fun z k =>
      ⟨order r hr p (g.1.1 _ pg) rp _ k.1,k.2⟩
    have wr : graphValue B r i j' := w'.imp fun z k =>
      ⟨order r hr q (g.1.1 _ qg) rq _ k.1,k.2⟩
    exact congrArg u ((gm.1.2 _ ((gm.1.1 i).mpr ⟨j,vr⟩)).unique wr vr)
  refine ⟨f,⟨⟨⟨fun x => ⟨fun hx => (total x hx).exists,?_⟩,total⟩,?_⟩,?_⟩,into⟩
  · rintro ⟨y,v⟩
    obtain ⟨p,i,j,pg,w,rfl,_⟩ := read v
    obtain ⟨m,gm,sub,_⟩ := part p (g.1.1 _ pg)
    exact sub i ((gm.1.1 _).mpr ⟨_,w⟩)
  · intro z hz
    obtain ⟨p,pg,zp⟩ := (hf z).mp hz
    let q : D := ⟨p.val,h.tr _ P.property _ (h.gen.1.1 _ pg)⟩
    obtain ⟨m,gm,sub,_⟩ := part q (g.1.1 _ pg)
    obtain ⟨i,hi,j,k⟩ := gm.2 ⟨z.val,h.tr _ q.property _ zp⟩ zp
    obtain ⟨_,_,l⟩ := pairDown h.tw (z := z) (pairUp h.tr k)
    exact ⟨u i,sub i hi,u j,l⟩
  intro x y v
  obtain ⟨p,i,j,pg,w,_,rfl⟩ := read v
  obtain ⟨_,_,_,rng⟩ := part p (g.1.1 _ pg)
  exact rng _ _ w
end

theorem positive : transfers.{w} true CH := by
  apply transferFull
  intro M _ F U W P R o G N h
  let _ : Nonempty (Elem F U) := ⟨P⟩
  let _ : Nonempty (Elem F W) := ⟨⟨G,h.mem⟩⟩
  let B := inner F U
  let Lw := inner F W
  let u := lift h.inc
  have H := h.after.zf
  obtain ⟨a,b,s,l,ha,ab,build⟩ := h.data
  obtain ⟨pow,card,part,order,_,po,cl,dom,ran⟩ := build
  have hw := h.omega ha
  obtain ⟨_,k,_,ak,_⟩ := firstUncountables Lw H h.after.ac _ hw
  have bk := h.successorLe ab ak
  obtain ⟨f,⟨gf,_⟩,into⟩ := h.unionFunction (a := b) (b := l) (by
    intro p hp
    obtain ⟨d,g,sub,_,rng⟩ := (part p).mp hp
    exact ⟨d,g,sub,rng⟩) (fun q hq p hp => (order q hq p hp).mp) dom
  have sur (y) (hy : Lw y (u l)) : ∃ i, Lw i (u b) ∧ graphValue Lw f i y := by
    let j : Elem F U := ⟨y.val,h.tr _ l.property _ hy⟩
    obtain ⟨d,hd,kd⟩ := ran j hy
    obtain ⟨p,pg,pd⟩ := (restrictGeneric h.tr P R o.val G h.pos h.gen).2.2 d hd
    obtain ⟨i,v⟩ := kd p pd
    have w := into p i j pg v
    exact ⟨u i,(gf.1.1 _).mpr ⟨_,w⟩,w⟩
  obtain ⟨g,gg,rg⟩ := Arithmetic.uniform H h.after.ac (u l) (u b)
    (fun y i => graphValue Lw f i y) (n := 1) (Core.eval (↑₂ 0) v0 v1) ![f]
    (fun _ _ => realEval _ _ _ _) sur
  have lb : injectsInto Lw (u l) (u b) := by
    refine ⟨g,gg,fun y i v => (rg y i v).1,?_⟩
    intro x y i v w
    exact (gf.1.2 i (rg x i v).1).unique (rg x i v).2 (rg y i w).2
  have sl := liftInj h.tr h.tw h.inc (sizeInjections h.groundFull.zf card.2.1).1
  apply CollapseProof.chOfBound H h.after.ac hw ak (s := u s) _
    (injectionTrans H sl (injectionTrans H lb (inclusionInjection H bk)))
  intro x
  constructor
  · intro hx
    exact liftSub h.tr h.inc ((pow ⟨x.val,h.tr _ s.property _ hx⟩).mp hx)
  intro sub
  apply (pow ⟨x.val,h.noReals ha po cl x sub⟩).mpr
  exact fun i hi => sub (u i) hi

open DecisionProof CoverProof
open private code from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalDecisions
open private collect apart from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CccCover
open Specs.JointFoundations.FND02.Cover (possible)
open Specs.JointFoundations.FND02.Decisions (forced)

/-- A single test, including uniqueness, avoids any assumption that every
generic interprets the given name as an injection. -/
private def inverseTest : TupleForm 3 :=
  Core.eval 0 2 1 ⊓ univ ((Core.eval (some 0) v0 (some 1)).imp (Core.eq v0 (some 2)))

private theorem inverseReal (f x y : A) :
    Core.satisfies E inverseTest ![f,x,y] ↔
      graphValue E f y x ∧ ∀ z, graphValue E f z x → z = y := by
  let _ := interpret E
  simp only [Core.satisfies,inverseTest,Formula.realize_inf,univClause,Formula.realize_imp,
    realEval,eqReal,Option.elim]
  rfl

section
variable {U W : A}
local notation "B" => inner E U
local notation "D" => Elem E U
local notation "Lw" => inner E W
local notation "Y" => Elem E W
variable {P R t : Elem E U} {G : A} {N : Names.Codes} {positive : Bool}
variable (h : Scene E positive U W P R t G N)
include h

/-- A new injection into an infinite ground initial ordinal implies an old
one. The ground union of possible inverse fibers is bounded using ccc. -/
theorem Scene.pullInjection [Nonempty D] (po : isForcing B P R t) (cc : ccc B P R)
    {a b m : D} (ia : isInitial B a) (hm : leastInductive B m) (ma : setIncl B m a)
    (inj : injectsInto Lw (lift h.inc b) (lift h.inc a)) : injectsInto B b a := by
  have H := h.ambient.zf
  have Z := h.groundFull
  obtain ⟨K,lk,ke,ev,ab⟩ := h.checks
  obtain ⟨C,truth⟩ := fixedTruth.{w}
  obtain ⟨S,hS,ft⟩ := truth inverseTest
  have sat : ∀ σ ∈ S, Core.satisfies B σ default := (h.ground S hS).2.2.2
  obtain ⟨g,gg,into,unique⟩ := inj
  have ext := changeCodes H h.law ke h.ext
  obtain ⟨f',hf,nf,vg⟩ := (ext _).mp g.property
  let f : D := ⟨f',hf⟩
  have testAt {J V : A} (gen : isGeneric E U P.val R.val J)
      (ex : ∀ y, E y V ↔ ∃ x, E x U ∧ name E K P.val x ∧ val E K J x y)
      (inc : setIncl E U V) (g' : Elem E V) (v : val E K J f.val g'.val)
      (x y cx cy : D) (hx : check B K t x cx) (hy : check B K t y cy) :
      (graphValue (inner E V) g' (lift inc y) (lift inc x) ∧
        ∀ z, graphValue (inner E V) g' z (lift inc x) → z = lift inc y) ↔
      ∃ q : D, E q.val J ∧ forced B C inverseTest P R f cx cy q := by
    let _ : Nonempty (Elem E V) := ⟨g'⟩
    have matchCheck (u cu : D) (k : check B K t u cu) :
        name E K P.val cu.val ∧ val E K J cu.val u.val := by
      have e := (ab.2.1 t u cu).mp k
      exact ⟨ev.1 _ _ h.pos.2.1 _ _ e,(ev.2.2.1 _ _ _ _ h.pos gen.1).1 _ _ e⟩
    refine (inverseReal (E := inner E V) g' (lift inc x) (lift inc y)).symm.trans
      (ft E H U V h.tr sat K ke P R t.val J h.pos gen ex ![f,cx,cy]
        ![g',lift inc x,lift inc y] ?_)
    intro i
    fin_cases i
    · exact ⟨nf,v⟩
    · exact matchCheck x cx hx
    exact matchCheck y cy hy
  have separation : apart B C K inverseTest P R t t f a b := by
    rintro x y z q r _ _ _ ⟨hq,_,cx,cy,hx,hy,fq⟩ ⟨hr,_,dx,cz,kx,hz,fr⟩ ⟨s,hs,sq,sr⟩
    obtain ⟨J,sj,gen⟩ := internalGenericThrough H h.ambient.ac h.count h.pos
      (show E s.val P.val from hs)
    obtain ⟨V,ex,_,inc,_⟩ := extensionSet H (P := P) (R := R) (t := t) ke ev h.tr lk ab
      h.pos gen.1
    obtain ⟨u,vu,_⟩ := (ke.2.2.2.2.1 J).1 f.val
    let g' : Elem E V := ⟨u,(ex u).mpr ⟨_,f.property,nf,vu⟩⟩
    have atY := (testAt gen ex inc g' vu x y cx cy hx hy).mpr
      ⟨q,gen.1.2.2.1 _ sj _ hq (graphUp h.tr sq),fq⟩
    have atZ := (testAt gen ex inc g' vu x z dx cz kx hz).mpr
      ⟨r,gen.1.2.2.1 _ sj _ hr (graphUp h.tr sr),fr⟩
    exact Subtype.ext (congrArg (fun i : Elem E V => i.val) (atZ.2 _ atY.1))
  obtain ⟨l,hl⟩ := code.{w} C inverseTest
  obtain ⟨d,u,gd,fib,range,bound⟩ := collect Z.zf Z.ac hl P R t t f a b
    ⟨po.1.1,po.2⟩ cc separation
  have bu : setIncl B b u := by
    intro y hy
    obtain ⟨x',v⟩ := (gg.1.1 (lift h.inc y)).mp hy
    have xa := into _ _ v
    let x : D := ⟨x'.val,h.tr _ a.property _ xa⟩
    obtain ⟨cx,hx,_⟩ := (lk.2.2.1 t).1 x
    obtain ⟨cy,cy',_⟩ := (lk.2.2.1 t).1 y
    obtain ⟨q,qg,fq⟩ := (testAt h.gen ext h.inc g vg x y cx cy hx cy').mp
      ⟨v,fun z w => unique z (lift h.inc y) x' w v⟩
    obtain ⟨s,ds,_⟩ := gd.1.2 x xa
    have hq : B q P := h.gen.1.1 _ qg
    exact (range y).mpr ⟨x,s,ds,((fib x s ds).2 y).mpr
      ⟨hy,q,hq,po.2.2 q hq,cx,cy,hx,cy',fq⟩⟩
  exact injectionTrans Z.zf (inclusionInjection Z.zf bu)
    (bound.2 a m ia hm ma (inclusionInjection Z.zf fun _ h => h))

theorem Scene.successor [Nonempty D] [Nonempty Y]
    (po : isForcing B P R t) (cc : ccc B P R)
    {a b m : D} (hm : leastInductive B m) (ma : setIncl B m a)
    (ab : isSuccessorCardinal B a b) (ia : isInitial Lw (lift h.inc a)) :
    isSuccessorCardinal Lw (lift h.inc a) (lift h.inc b) := by
  have H := h.after.zf
  obtain ⟨k,ak,_⟩ := hartogsSuccessor Lw H _ ia
  have le := h.successorLe ab ak
  have no : ¬ injectsInto Lw (lift h.inc b) (lift h.inc a) :=
    fun j => (successorBounds B h.groundFull.zf _ _ ab).1 (h.pullInjection po cc ab.1 hm ma j)
  rcases (successorBounds Lw H _ _ ak).2.1 _ (h.ord ab.2.1.1) no with lt|e
  · exact (((ordinalComparison Lw H k k ak.2.1.1 ak.2.1.1).2.1 (le _ lt)).1 rfl).elim
  exact e ▸ ak

open private seqIff from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

theorem Scene.columns [Nonempty D] [Nonempty Y] {θ a b X S : D}
    (data : Core.Cohen.data B θ a t b X S P R) {T : Y}
    (maps : isMaps Lw (lift h.inc a) (lift h.inc b) T) :
    injectsInto Lw (lift h.inc θ) T := by
  let u := lift h.inc
  have Z := h.groundFull
  have H := h.after.zf
  obtain ⟨dom,diff,_⟩ := Cohen.denseTests Z.zf Z.ac data
  obtain ⟨_,_,_,prod,_,part,order⟩ := data
  obtain ⟨g,⟨gg,rng⟩,into⟩ := h.unionFunction (a := X) (b := b) (by
    intro p hp
    obtain ⟨d,_,sub,fn,values⟩ := (part p).mp hp
    exact ⟨d,fn,sub,values⟩) (fun q hq p hp => (Cohen.le_iff Z.zf order hq hp).mp) dom
  have total (i n : Y) (hi : Lw i (u θ)) (hn : Lw n (u a)) : ∃! y, Cohen.bit Lw g i n y := by
    let j : D := ⟨i.val,h.tr _ θ.property _ hi⟩
    let m : D := ⟨n.val,h.tr _ a.property _ hn⟩
    obtain ⟨z,k,_⟩ := pairExists B Z.zf j m
    have zx : Lw (u z) (u X) := (prod z).mpr ⟨j,hi,m,hn,k⟩
    obtain ⟨_,_,l⟩ := pairDown h.tw (z := u z) (pairUp h.tr k)
    obtain ⟨y,v,uniq⟩ := gg.1.2 (u z) zx
    refine ⟨y,⟨u z,l,v⟩,?_⟩
    rintro y' ⟨z',k',v'⟩
    have e : z' = u z := (pairExists Lw H i n).unique k' l
    exact uniq _ (e ▸ v')
  obtain ⟨f,gf,rows⟩ := Cohen.makeFamily H (u θ) (u a) g total
  refine ⟨f,gf,?_,?_⟩
  · intro i y v
    obtain ⟨gy,row⟩ := rows i y v
    apply (maps y).mpr
    apply (seqIff H _ _ _).mp
    refine ⟨gy,?_⟩
    intro n z nz
    obtain ⟨_,_,_,e⟩ := (row n z).mp nz
    exact rng _ _ e
  intro i j y iy jy
  have hi := (gf.1.1 i).mpr ⟨y,iy⟩
  have hj := (gf.1.1 j).mpr ⟨y,jy⟩
  let I : D := ⟨i.val,h.tr _ θ.property _ hi⟩
  let J : D := ⟨j.val,h.tr _ θ.property _ hj⟩
  by_contra ne
  obtain ⟨d,dd,dis⟩ := diff I J hi hj
    (fun e => ne (Subtype.ext (congrArg (fun a : D => a.val) e)))
  obtain ⟨p,pg,pd⟩ := (restrictGeneric h.tr P R t.val G h.pos h.gen).2.2 d dd
  obtain ⟨n,hn,x,z,ix,jz,xz⟩ := dis p pd
  have bitUp {s r : D} (e : Cohen.bit B p s n r) : Cohen.bit Lw g (u s) (u n) (u r) := by
    obtain ⟨v,k,w⟩ := e
    obtain ⟨_,_,l⟩ := pairDown h.tw (z := u v) (pairUp h.tr k)
    exact ⟨u v,l,into p v r pg w⟩
  have vx := ((rows i y iy).2 (u n) (u x)).mpr ⟨hn,bitUp ix⟩
  have vz := ((rows j y jy).2 (u n) (u z)).mpr ⟨hn,bitUp jz⟩
  exact xz (Subtype.ext (congrArg (fun a : Y => a.val)
    (((rows i y iy).1.1.2 (u n) hn).unique vx vz)))
end

open private Cohen.noCH Cohen.bitSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_05

theorem negative : transfers.{w} false CH.not := by
  apply transferFull
  intro M _ F U W P R t G N h
  let _ : Nonempty (Elem F U) := ⟨P⟩
  let _ : Nonempty (Elem F W) := ⟨⟨G,h.mem⟩⟩
  let B := inner F U
  let Lw := inner F W
  let u := lift h.inc
  let _ := interpret Lw
  have Z := h.groundFull
  have H := h.after.zf
  obtain ⟨θ,a,b,X,S,ht,data⟩ := h.data
  obtain ⟨po,cc,_⟩ := (Cohen.ground B Z.zf Z.ac).2 _ _ _ _ _ _ _ _ data
  obtain ⟨k,⟨m,hm,mk⟩,kt⟩ := ht
  have wm := h.omega hm
  have im := (firstUncountables Lw H h.after.ac _ wm).1
  have wk := h.successor po cc hm (fun _ a => a) mk im
  have wt := h.successor po cc hm (mk.2.1.1.1 m mk.2.2.1) kt wk.2.1
  have second : Specs.JointFoundations.FND02.Cohen.second Lw (u θ) :=
    ⟨u k,⟨u m,wm,wk⟩,wt⟩
  obtain ⟨i,zi,ib⟩ := data.2.2.1
  have bits : Cohen.bitSet Lw (u b) := ⟨u i,⟨u t,
    fun x hx => data.2.1 ⟨x.val,h.tr _ t.property _ hx⟩ hx,nextLift h.tr h.inc zi⟩,
    nextLift h.tr h.inc ib⟩
  obtain ⟨T,maps,_⟩ := existsMaps Lw H (u a) (u b)
  change Core.satisfies Lw CH.not default
  exact Formula.realize_not.mpr
    (Cohen.noCH H second (h.omega data.1) bits maps (h.columns data maps))

end Signs

theorem fragments : Specs.JointFoundations.FND02.CHFragments.fragments_type.{w} :=
  fragmentsOfSigns Signs.positive Signs.negative

end JointFoundations.FND02.CHFragments
