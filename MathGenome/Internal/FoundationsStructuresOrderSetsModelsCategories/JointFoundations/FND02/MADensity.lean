import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MADensity
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TwoStep
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalDecisions
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SuccessorCardinal
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Iterations
open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02.MADensity
open Core Core.Forcing Core.Names Core.Iterations Core.MADensity Core.Atomic
open Arithmetic NameProof HierarchyProof
open private cut indBy realEval realRestr from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private extSet graphExt memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private noSelf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder
open private successorOrd from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
open private useOne oneReal pairReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private uniform chooseInj from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02

theorem localTests_conditional :
    Specs.JointFoundations.FND02.MADensity.local_type.{w} := TwoStep.localTests.{w}

set_option maxHeartbeats 1200000
variable {A : Type w} [Nonempty A] {E : A → A → Prop}
  {N : Names.Codes} {C : Atomic.Codes} {a Q S T F o l α P R B p i j x y : A}
local notation "G" => graphValue E
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "s₂" x:max => some (some x)
local notation "s₃" x:max => some (some (some x))
local notation "s₄" x:max => some (some (some (some x)))
local notation "s₅" x:max => some (some (some (some (some x))))

omit [Nonempty A] in
private theorem dom {f d : A} (h : graphOn E f d) (g : G f i x) : E i d :=
  (h.1.1 i).mpr ⟨x,g⟩

omit [Nonempty A] in
private theorem uniq {f d : A} (h : graphOn E f d) (g : G f i x) (k : G f i y) : x = y :=
  (h.1.2 i (dom h g)).unique g k

private structure Ground (E : A → A → Prop) (N : Names.Codes) (C : Atomic.Codes)
    (a Q S T F o l α P R B : A) : Prop where
  H : modelsZF E
  ac : satisfies E choiceAx default
  V : ∀ P R, isPreorder E P R → Core.Mixing.valid E C P R
  law : laws E N
  oa : isOrdSet E a
  inp : Core.Iterations.inputs E a Q S T
  sys : System E C false a Q S T F
  fac : factors E C F Q S T
  ho : Omega.leastInductive E o
  hl : isSuccessorCardinal E o l
  code : coded E N C F Q T l
  res : Results E C F Q S T
  st : stage E F α P R B

namespace Ground
variable (d : Ground E N C a Q S T F o l α P R B)
include d

private theorem le : E α a ∨ α = a := by
  obtain ⟨b,hb,hf⟩ := d.sys.dom
  obtain ⟨z,_,g,_⟩ := d.st
  exact (hb α).mp (dom hf g)

private theorem ord : isOrdSet E α := by
  rcases d.le with h|h
  · exact ordMember d.oa h
  · rw [h]; exact d.oa

private theorem sub (hi : E i α) : E i a := by
  rcases d.le with h|h
  · exact d.oa.1 α h i hi
  · rwa [← h]

private theorem topLit (hi : E i α) (g : G T i x) : literal E N T l i x := by
  obtain ⟨U,V,D,st⟩ := d.sys.full i (.inl (d.sub hi))
  obtain ⟨q,hq,_⟩ := d.inp.1.1.2 i (d.sub hi)
  obtain ⟨_,u,_,hu⟩ := d.res.pre _ _ _ _ st
  obtain ⟨z,hz,h⟩ := (d.code _ _ _ _ _ _ _ st hq g hu).1
  obtain ⟨b,hb,eb⟩ := d.ho.1.1
  have e : z = b := by
    exact (show ∃! t, Omega.voidSet E t from by
      refine ⟨b,eb,fun t ht => ?_⟩
      exact extSet d.H fun r => iff_of_false (ht r) (eb r)).unique hz eb
  exact ⟨u,z,hu,d.hl.2.1.1.1 o d.hl.2.2.1 z (e.symm ▸ hb),h⟩

private theorem resolve (hp : E p P) (hi : E i α) :
    ∃ q, E q P ∧ stronger E R q p ∧
      (∀ j, E i j → ∀ x, G q j x ↔ G p j x) ∧ ∀ x, G q i x → literal E N T l i x := by
  have H := d.H
  obtain ⟨j,oj,nj⟩ := successorOrd H (ordMember d.ord hi)
  have lj := (ordinalComparison E H j α oj d.ord).2.2.2.1.mp (by
    intro t ht
    rcases (nj t).mp ht with h|rfl
    · exact d.ord.1 i hi t h
    · exact hi)
  have ja : E j a ∨ j = a := by
    rcases lj with h|rfl
    · exact .inl (d.sub h)
    · exact d.le
  obtain ⟨U,V,D,st⟩ := d.sys.full i (.inl (d.sub hi))
  obtain ⟨W,Z,L,sj⟩ := d.sys.full j ja
  obtain ⟨u,gu,_⟩ := d.inp.1.1.2 i (d.sub hi)
  obtain ⟨s,gs,_⟩ := d.inp.2.1.1.2 i (d.sub hi)
  obtain ⟨t,gt,_⟩ := d.inp.2.2.1.2 i (d.sub hi)
  obtain ⟨pre,b,top,rb⟩ := d.res.pre _ _ _ _ st
  have fac := d.fac _ _ _ _ _ _ _ st gu gs gt pre ⟨b,top⟩
  have cd := d.code _ _ _ _ _ _ _ st gu gt rb
  have data : TwoStep.Data E C U V := ⟨H,d.ac,pre,d.V U V pre⟩
  obtain ⟨f,r,pr,_,hr,lift,_⟩ := d.res.project _ _ _ _ _ _ _ _ sj d.st lj
  obtain ⟨w,gw,_⟩ := pr.res.1.2 p hp
  have hw := (pr.onto w).mpr ⟨p,gw⟩
  obtain ⟨I,J,hI,hf,hg,rel⟩ := d.res.step _ _ _ _ _ _ _ _ _ _ st sj nj gu gs
  obtain ⟨c,⟨hc,v,x,k,ap⟩,_⟩ := hg w hw
  obtain ⟨hv,hx,m⟩ := data.info hI hc k
  obtain ⟨cb,hcb,_⟩ := (d.law.2.2.1 b).1 l
  have mb := cd.2.2 cb hcb x v (hI.names x hx) hv m
  obtain ⟨v',hv',lv,y,z,gz,_,eq⟩ := (data.V.1.1 x cb v).mp mb v hv (data.refl hv)
  obtain ⟨e,he,kz⟩ := gz
  obtain ⟨n,hn,y',hy',kn⟩ := ( (d.law.2.2.1 b).2 l cb hcb e).mp he
  obtain ⟨rfl,rfl⟩ := coords H kn kz
  have mx := data.down hv hv' lv m
  obtain ⟨c',hc',k'⟩ := data.make hI hv' (cd.2.1 n y' hn hy') (data.substMem hv' eq mx)
  obtain ⟨w',⟨hw',aw⟩,_⟩ := hf c' hc'
  have lc := (hI.rel c' c v' y' v x hc' hc k' k).mpr
    ⟨lv,data.substLE hv' eq (data.selfEq hv' x) (fac.refl _ _ hv' (hI.names x hx) mx)⟩
  obtain ⟨q,gq,lq,sp⟩ := lift p w w' gw hw' ((rel c' w' c w hc' hw' hc hw aw ⟨v,x,k,ap⟩).mp lc)
  refine ⟨q,((hr q w').mp gq).1,lq,?_,?_⟩
  · intro h ih
    apply sp.2 h
    intro hj
    rcases (nj h).mp hj with h'|rfl
    · exact (noSelf H i) ((ordMember oj ((nj i).mpr (.inr rfl))).1 h h' i ih)
    · exact noSelf H _ ih
  · intro z hz
    obtain ⟨v'',y'',k'',ap'⟩ := aw
    obtain ⟨rfl,rfl⟩ := coords H k' k''
    obtain ⟨e,ke,_⟩ := pairExists E H i y'
    have g : G q i y' := ⟨e,(((hr q w').mp gq).2 e).mp ((ap' e).mpr (.inr ke)) |>.1,ke⟩
    rw [uniq (((d.sys.carrier _ _ _ _ d.st q).mp ((hr q w' |>.mp gq).1)).1) hz g]
    exact ⟨b,n,rb,hn,hy'⟩
end Ground

variable {β : Type}
private def litF (N : Names.Codes) (T l i x : β) : Form β :=
  exist (exist (Core.restriction (s₂ T) (s₂ i) v1 ⊓ (Core.mem v0 (s₂ l) ⊓
    useOne N.checkF v1 v0 (s₂ x))))

private theorem litReal (N : Names.Codes) (T l i x : β) (s : β → A) :
    @Formula.Realize L A (interpret E) β (litF N T l i x) s ↔
      literal E N (s T) (s l) (s i) (s x) := by
  let _ := interpret E
  simp only [litF,literal,check,existClause,Formula.realize_inf,realRestr,memReal,oneReal,Option.elim]

private def badF (N : Names.Codes) (T l p i : β) : Form β :=
  exist (Core.eval (some p) (some i) v0 ⊓ (litF N (some T) (some l) (some i) v0).not)

private theorem badReal (N : Names.Codes) (T l p i : β) (s : β → A) :
    @Formula.Realize L A (interpret E) β (badF N T l p i) s ↔
      bad E N (s T) (s l) (s p) (s i) := by
  let _ := interpret E
  simp only [badF,bad,existClause,Formula.realize_inf,Formula.realize_not,realEval,litReal,Option.elim]

private def maxAt (E : A → A → Prop) (U f n i : A) :=
  E i U ∧ ∃ r, E r n ∧ graphValue E f i r

private def maxF (U f n i : β) : Form β :=
  Core.mem i U ⊓ bex n (Core.eval (some f) (some i) v0)

private theorem maxReal (U f n i : β) (s : β → A) :
    @Formula.Realize L A (interpret E) β (maxF U f n i) s ↔
      maxAt E (s U) (s f) (s n) (s i) := by
  let _ := interpret E
  simp only [maxF,maxAt,Core.bex,existClause,Formula.realize_inf,realEval,memReal,Option.elim]

private theorem finiteMax (H : modelsZF E) (ho : Omega.leastInductive E o)
    (oa : isOrdSet E α) {U f n : A} (sub : setIncl E U α) (hn : E n o)
    (into : ∀ i, E i U → ∃ r, E r n ∧ G f i r)
    (inj : ∀ i j r, G f i r → G f j r → i = j) (ne : ∃ i, E i U) :
    ∃ i, E i U ∧ ∀ j, E j U → E j i ∨ j = i := by
  let M := maxAt E U f
  let W := fun t => (∃ i, M t i) → ∃ i, M t i ∧ ∀ j, M t j → E j i ∨ j = i
  let Fm : Form (Option (Fin 2)) :=
    (exist (maxF (s₂ 0) (s₂ 1) v1 v0)).imp
      (exist (maxF (s₂ 0) (s₂ 1) v1 v0 ⊓ univ ((maxF (s₃ 0) (s₃ 1) v2 v0).imp
        (Core.mem v0 v1 ⊔ Core.eq v0 v1))))
  have all : ∀ t, E t o → W t := by
    refine indBy H ho W Fm ![U,f] ?_ ?_ ?_
    · intro t
      let _ := interpret E
      simp only [W,M,Fm,Core.satisfies,Formula.realize_imp,Formula.realize_inf,
        Formula.realize_sup,existClause,univClause,maxReal,memReal,eqReal,Option.elim]
      rfl
    · rintro z hz ⟨i,_,r,hr,_⟩
      exact (hz r hr).elim
    · intro t u _ hu ih ex
      have split (i) : M u i ↔ M t i ∨ E i U ∧ G f i t := by
        constructor
        · rintro ⟨h,r,hr,g⟩
          rcases (hu r).mp hr with h'|rfl
          · exact .inl ⟨h,r,h',g⟩
          · exact .inr ⟨h,g⟩
        · rintro (⟨h,r,hr,g⟩|⟨h,g⟩)
          · exact ⟨h,r,(hu r).mpr (.inl hr),g⟩
          · exact ⟨h,t,(hu t).mpr (.inr rfl),g⟩
      by_cases add : ∃ i, E i U ∧ G f i t
      · obtain ⟨i,hi,gi⟩ := add
        have mi := (split i).mpr (.inr ⟨hi,gi⟩)
        by_cases old : ∃ j, M t j
        · obtain ⟨j,mj,mx⟩ := ih old
          rcases oa.2.2.2.1 i (sub i hi) j (sub j mj.1) with e|e|e
          · refine ⟨j,(split j).mpr (.inl mj),fun k mk => ?_⟩
            exact ((split k).mp mk).elim (mx k) fun h => .inr ((inj k i t h.2 gi).trans e)
          · refine ⟨j,(split j).mpr (.inl mj),fun k mk => ?_⟩
            exact ((split k).mp mk).elim (mx k) fun h => .inl ((inj k i t h.2 gi).symm ▸ e)
          · refine ⟨i,mi,fun k mk => ?_⟩
            rcases (split k).mp mk with h|h
            · rcases mx k h with g|rfl
              · exact .inl ((ordMember oa (sub i hi)).1 j e k g)
              · exact .inl e
            · exact .inr (inj k i t h.2 gi)
        · refine ⟨i,mi,fun k mk => ?_⟩
          exact ((split k).mp mk).elim (fun h => (old ⟨k,h⟩).elim) fun h => .inr (inj k i t h.2 gi)
      · have back (i) (m : M u i) := ((split i).mp m).resolve_right (fun h => add ⟨i,h⟩)
        obtain ⟨i,mi,mx⟩ := ih (ex.imp back)
        exact ⟨i,(split i).mpr (.inl mi),fun j m => mx j (back j m)⟩
  obtain ⟨i,mi,mx⟩ := all n hn (ne.imp fun j h => ⟨h,into j h⟩)
  exact ⟨i,mi.1,fun j h => mx j ⟨h,into j h⟩⟩

namespace Ground
variable (d : Ground E N C a Q S T F o l α P R B)
include d

private theorem graph (hp : E p P) : graphOn E p α :=
  ((d.sys.carrier _ _ _ _ d.st p).mp hp).1

private theorem support (hp : E p P) :
    ∃ U n f, (∀ i, E i U ↔ ∃ x, G p i x ∧ ¬ G T i x) ∧ E n o ∧ graphOn E f U ∧
      (∀ i k, G f i k → E k n) ∧ ∀ i j k, G f i k → G f j k → i = j := by
  obtain ⟨U,b,n,f,h,hb,hn,hf,r,j⟩ := ((d.sys.carrier _ _ _ _ d.st p).mp hp).2.1
  exact ⟨U,n,f,h,hb.2 o d.ho.1 n (show E n b from hn),hf,r,j⟩

private theorem progress (hp : E p P) (un : ¬ resolved E N T l p) :
    step E N T l P R p := by
  obtain ⟨U,n,f,h,hn,hf,r,j⟩ := d.support hp
  obtain ⟨D,hd⟩ := cut d.H α (bad E N T l p)
    (badF N (some 0) (some 1) (some 2) v0) ![T,l,p] (by
      intro i
      exact badReal N _ _ _ _ _)
  have mem (i) (b : bad E N T l p i) : E i D :=
    (hd i).mpr ⟨dom (d.graph hp) b.choose_spec.1,b⟩
  have ne : ∃ i, E i D := by
    by_contra hn'
    apply un
    intro i x g
    by_contra hx
    exact hn' ⟨i,mem i ⟨x,g,hx⟩⟩
  obtain ⟨i,hi,mx⟩ := finiteMax d.H d.ho d.ord (fun i hi => ((hd i).mp hi).1) hn
    (f := f) (by
      intro i hi
      obtain ⟨ia,x,g,b⟩ := (hd i).mp hi
      obtain ⟨k,gk,_⟩ := hf.1.2 i ((h i).mpr ⟨x,g,fun t => b (d.topLit ia t)⟩)
      exact ⟨k,r i k gk,gk⟩) j ne
  obtain ⟨ia,bi⟩ := (hd i).mp hi
  obtain ⟨q,hq,hqp,tail',fix'⟩ := d.resolve hp ia
  refine ⟨i,q,bi,fun k b => mx k (mem k b),hq,hqp,tail',?_⟩
  rintro k ⟨x,g,b⟩
  rcases d.ord.2.2.2.1 k (dom (d.graph hq) g) i ia with e|e|e
  · subst k
    exact (b (fix' x g)).elim
  · exact e
  · rcases mx k (mem k ⟨x,(tail' k e x).mp g,b⟩) with t|t
    · exact (noSelf d.H _ ((ordMember d.ord ia).1 k t i e)).elim
    · subst k
      exact (noSelf d.H _ e).elim

-- Minimize an upper bound on unresolved coordinates among all refinements.
-- Separation keeps this argument internal even for externally ill-founded models.
private theorem terminate {D : A} (hd : ∀ p, E p D ↔ E p P ∧ resolved E N T l p) :
    dense E P R D := by
  refine ⟨fun p h => ((hd p).mp h).1,?_⟩
  intro p hp
  by_contra no
  have un (q) (hq : E q P) (le : G R q p) : ¬ resolved E N T l q :=
    fun h => no ⟨q,(hd q).mpr ⟨hq,h⟩,le⟩
  have pre := (d.res.pre _ _ _ _ d.st).1
  let W := fun i => ∃ q, E q P ∧ G R q p ∧ ∀ j, bad E N T l q j → E j i ∨ j = i
  let fm : Form (Option (Fin 5)) := exist (Core.mem v0 (s₂ 0) ⊓
    (Core.eval (s₂ 1) v0 (s₂ 2) ⊓ univ ((badF N (s₃ 3) (s₃ 4) v1 v0).imp
      (Core.mem v0 v2 ⊔ Core.eq v0 v2))))
  obtain ⟨U,h⟩ := cut d.H α W fm ![P,R,p,T,l] (by
    intro i
    let _ := interpret E
    simp only [W,fm,Core.satisfies,existClause,Formula.realize_inf,univClause,
      Formula.realize_imp,Formula.realize_sup,badReal,realEval,memReal,eqReal,Option.elim]
    rfl)
  have refl := pre.2.2.1 p hp
  obtain ⟨i,_,bi,mx,_⟩ := d.progress hp (un p hp refl)
  have hi := (h i).mpr ⟨dom (d.graph hp) bi.choose_spec.1,p,hp,refl,mx⟩
  obtain ⟨m,hm,least⟩ := d.ord.2.1 U (fun k hk => ((h k).mp hk).1) ⟨i,hi⟩
  obtain ⟨ma,q,hq,lq,bound⟩ := (h m).mp hm
  obtain ⟨j,r,bj,_,hr,lr,_,low⟩ := d.progress hq (un q hq lq)
  have rp := pre.2.2.2 r q p hr hq hp lr lq
  obtain ⟨k,_,bk,mk,_⟩ := d.progress hr (un r hr rp)
  apply least k ((h k).mpr ⟨dom (d.graph hr) bk.choose_spec.1,r,hr,rp,mk⟩)
  rcases bound j bj with e|rfl
  · exact (ordMember d.ord ma).1 j e k (low k bk)
  · exact low k bk

private theorem denseSet :
    ∃ D, (∀ p, E p D ↔ E p P ∧ resolved E N T l p) ∧ dense E P R D := by
  let fm : Form (Option (Fin 2)) := univ (univ
    ((Core.eval v2 v1 v0).imp (litF N (s₃ 0) (s₃ 1) v1 v0)))
  obtain ⟨D,h⟩ := cut d.H P (resolved E N T l) fm ![T,l] (by
    intro p
    let _ := interpret E
    simp only [fm,resolved,Core.satisfies,univClause,Formula.realize_imp,
      realEval,litReal,Option.elim]
    rfl)
  exact ⟨D,h,d.terminate h⟩
end Ground

private def entry (E : A → A → Prop) (N : Names.Codes) (T i x z : A) :=
  ∃ b y, isRestriction E T i b ∧ kuratowski E i y z ∧ check E N b y x

private def entryF (N : Names.Codes) (T i x z : β) : Form β :=
  exist (exist (Core.restriction (s₂ T) (s₂ i) v1 ⊓
    (Core.pair (s₂ i) v0 (s₂ z) ⊓ useOne N.checkF v1 v0 (s₂ x))))

private theorem entryReal (N : Names.Codes) (T i x z : β) (s : β → A) :
    @Formula.Realize L A (interpret E) β (entryF N T i x z) s ↔
      entry E N (s T) (s i) (s x) (s z) := by
  let _ := interpret E
  simp only [entryF,entry,check,existClause,Formula.realize_inf,realRestr,pairReal,oneReal,Option.elim]

private def records (E : A → A → Prop) (N : Names.Codes) (T g i x : A) :=
  ∃ r z, graphValue E g r z ∧ entry E N T i x z

private def recordsF (N : Names.Codes) (T g i x : β) : Form β :=
  exist (exist (Core.eval (s₂ g) v1 v0 ⊓ entryF N (s₂ T) (s₂ i) (s₂ x) v0))

private theorem recordsReal (N : Names.Codes) (T g i x : β) (s : β → A) :
    @Formula.Realize L A (interpret E) β (recordsF N T g i x) s ↔
      records E N (s T) (s g) (s i) (s x) := by
  let _ := interpret E
  simp only [recordsF,records,existClause,Formula.realize_inf,realEval,entryReal,Option.elim]

private def represents (E : A → A → Prop) (N : Names.Codes) (T p g : A) :=
  ∀ i x, (graphValue E p i x → ¬ graphValue E T i x → records E N T g i x) ∧ (records E N T g i x → graphValue E p i x)

namespace Ground
variable (d : Ground E N C a Q S T F o l α P R B)
include d

-- Use the support injection to assign slots. Repeat a support entry in unused
-- slots and use length zero when the support is empty.
private theorem encode {L' : A} (prod : isProduct E α l L') (hp : E p P)
    (res : resolved E N T l p) :
    ∃ g, (∃ n, E n o ∧ Omega.finiteSeq E L' n g) ∧ represents E N T p g := by
  obtain ⟨U,n,f,supp,hn,hf,ran,inj⟩ := d.support hp
  obtain ⟨m,hm,into,fill⟩ : ∃ m, E m o ∧ (∀ i r, G f i r → E r m) ∧
      (∀ r, E r m → ∃ i, E i U) := by
    by_cases ne : ∃ i, E i U
    · exact ⟨n,hn,ran,fun _ _ => ne⟩
    obtain ⟨z,hz,ez⟩ := d.ho.1.1
    exact ⟨z,hz,fun i _ h => (ne ⟨i,dom hf h⟩).elim,fun r h => (ez r h).elim⟩
  let W := fun r z => ∃ i x, G p i x ∧ entry E N T i x z ∧ ∀ j, G f j r → j = i
  let fm : Form (Option (Option (Fin 3))) := exist (exist
    (Core.eval (s₄ 0) v1 v0 ⊓ (entryF N (s₄ 1) v1 v0 v2 ⊓
      univ ((Core.eval (s₅ 2) v0 v4).imp (Core.eq v0 v2)))))
  have spec (r z) : instanceRel E fm ![p,T,f] r z ↔ W r z := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,fm,W,existClause,Formula.realize_inf,univClause,
      Formula.realize_imp,eqReal,realEval,entryReal,Option.elim]
    rfl
  have ex (r) (hr : E r m) : ∃ z, E z L' ∧ W r z := by
    obtain ⟨i,hi,hj⟩ : ∃ i, E i U ∧ ∀ j, G f j r → j = i := by
      by_cases hit : ∃ i, G f i r
      · obtain ⟨i,g⟩ := hit
        exact ⟨i,dom hf g,fun j h => inj j i r h g⟩
      obtain ⟨i,h⟩ := fill r hr
      exact ⟨i,h,fun j g => (hit ⟨j,g⟩).elim⟩
    obtain ⟨x,hx,_⟩ := (supp i).mp hi
    obtain ⟨b,y,hb,hy,c⟩ := res i x hx
    obtain ⟨z,hz,_⟩ := pairExists E d.H i y
    exact ⟨z,(prod z).mpr ⟨i,dom (d.graph hp) hx,y,hy,hz⟩,i,x,hx,⟨b,y,hb,hz,c⟩,hj⟩
  obtain ⟨g,hg,prop⟩ := uniform d.H d.ac m L' W fm _ spec ex
  refine ⟨g,⟨m,hm,hg,fun r z h => (prop r z h).1⟩,?_⟩
  intro i x
  constructor
  · intro h non
    obtain ⟨r,u,_⟩ := hf.1.2 i ((supp i).mpr ⟨x,h,non⟩)
    obtain ⟨z,v,_⟩ := hg.1.2 r (into i r u)
    obtain ⟨j,y,w,e,k⟩ := (prop r z v).2
    have ij := k i u
    subst j
    exact ⟨r,z,v,(uniq (d.graph hp) w h) ▸ e⟩
  · rintro ⟨r,z,h,b,y,hb,hy,c⟩
    obtain ⟨j,u,w,⟨b',y',hb',hy',c'⟩,_⟩ := (prop r z h).2
    obtain ⟨rfl,rfl⟩ := coords d.H hy hy'
    have eq := extSet d.H (fun t => (hb t).trans (hb' t).symm)
    subst b'
    exact ((d.law.2.2.1 b).1 y |>.unique c' c) ▸ w

private theorem recover {q g : A} (hp : E p P) (hq : E q P)
    (u : represents E N T p g) (v : represents E N T q g) :
    ∀ i x, G p i x → G q i x := by
  intro i x h
  by_cases t : G T i x
  · obtain ⟨y,k,_⟩ := (d.graph hq).1.2 i (dom (d.graph hp) h)
    by_cases s : G T i y
    · exact (uniq d.inp.2.2 s t) ▸ k
    have e := uniq (d.graph hp) ((u i y).2 ((v i y).1 k s)) h
    exact e ▸ k
  exact (v i x).2 ((u i x).1 h t)

private theorem bound {D k : A} (hd : ∀ p, E p D ↔ E p P ∧ resolved E N T l p)
    (hk : isInitial E k) (ia : injectsInto E α k) (il : injectsInto E l k) :
    injectsInto E D k := by
  have H := d.H
  have sl : setIncl E l k := by
    have cmp := ordinalComparison E H l k d.hl.2.1.1 hk.1
    apply cmp.2.2.2.1.mpr
    rcases cmp.1 with e|e|e
    · exact .inl e
    · exact .inr e
    · exact (d.hl.2.1.2 k e (cantorBernstein E H l k il
        (inclusionInjection H (d.hl.2.1.1.1 k e)))).elim
  have so : setIncl E o k := fun i h => sl i (d.hl.2.1.1.1 o d.hl.2.2.1 i h)
  obtain ⟨L',prod,_⟩ := existsProduct E H α l
  obtain ⟨K,sq,card⟩ := infiniteSquare E H d.ac k o hk d.ho so
  obtain ⟨f,hf,ran,inj⟩ := ia
  let W := fun x z => ∃ i y u, kuratowski E i y x ∧ G f i u ∧ kuratowski E u y z
  let fm : Form (Option (Option (Fin 1))) := exist (exist (exist
    (Core.pair v2 v1 v4 ⊓ (Core.eval (s₅ 0) v2 v0 ⊓ Core.pair v0 v1 v3))))
  have spec (x z) : instanceRel E fm (fun _ => f) x z ↔ W x z := by
    let _ := interpret E
    simp only [W,fm,instanceRel,Core.satisfies,existClause,Formula.realize_inf,
      pairReal,realEval,Option.elim]
  have emb : injectsInto E L' K := by
    refine chooseInj H d.ac L' K W fm _ spec ?_ ?_
    · intro x hx
      obtain ⟨i,hi,y,hy,pair⟩ := (prod x).mp hx
      obtain ⟨u,hu,_⟩ := hf.1.2 i hi
      obtain ⟨z,hz,_⟩ := pairExists E H u y
      exact ⟨z,(sq z).mpr ⟨u,ran i u hu,y,sl y hy,hz⟩,i,y,u,pair,hu,hz⟩
    · rintro x x' z _ _ ⟨i,y,u,b,g,c⟩ ⟨i',y',u',b',g',c'⟩
      obtain ⟨rfl,rfl⟩ := coords H c c'
      exact peq H b ((inj i' i u g' g) ▸ b')
  have size := injectionTrans H emb (sizeInjections H card.2.1).1
  obtain ⟨s,hs,is',_⟩ := (finitePowers E H d.ac k o hk d.ho so L' size).2
  let form : Form (Option (Option (Fin 1))) := univ (univ
    (((Core.eval v3 v1 v0).imp ((Core.eval (s₄ 0) v1 v0).not.imp
      (recordsF N (s₄ 0) v2 v1 v0))) ⊓
      ((recordsF N (s₄ 0) v2 v1 v0).imp (Core.eval v3 v1 v0))))
  have real (p g) : instanceRel E form (fun _ => T) p g ↔ represents E N T p g := by
    let _ := interpret E
    simp only [form,instanceRel,Core.satisfies,univClause,Formula.realize_inf,
      Formula.realize_imp,Formula.realize_not,recordsReal,realEval,represents,Option.elim]
  refine injectionTrans H (chooseInj H d.ac D s _ form _ real ?_ ?_) is'
  · intro p hp
    obtain ⟨u,v⟩ := (hd p).mp hp
    obtain ⟨g,w,hg⟩ := d.encode prod u v
    exact ⟨g,(hs g).mpr w,hg⟩
  · intro p q g hp hq u v
    have a' := ((hd p).mp hp).1
    have b' := ((hd q).mp hq).1
    exact graphExt H (d.graph a') (d.graph b') fun i x =>
      ⟨d.recover a' b' u v i x,d.recover b' a' v u i x⟩
end Ground

theorem density_conditional :
    Specs.JointFoundations.FND02.Iterations.verification_type.{w} →
    Specs.JointFoundations.FND02.MADensity.density_type.{w} := by
  intro verify A _ E H ac C V N law a Q S T F o l oa inp sys fac ho hl cd α P R B st
  have res := verify E H ac C V false a Q S T F oa inp sys fac
  have d : Ground E N C a Q S T F o l α P R B :=
    ⟨H,ac,V,law,oa,inp,sys,fac,ho,hl,cd,res,st⟩
  obtain ⟨D,hd,dense'⟩ := d.denseSet
  exact ⟨fun _ hp => d.progress hp,D,hd,dense',fun _ hk => d.bound hd hk⟩

end JointFoundations.FND02.MADensity

universe v8_closure_d450369a4986e15f_u0
theorem _root_.«JointFoundations».«FND02».«MADensity».«density» : _root_.«Specs».«JointFoundations».«FND02».«MADensity».«density_type».{v8_closure_d450369a4986e15f_u0} :=
  @_root_.«JointFoundations».«FND02».«MADensity».«density_conditional».{v8_closure_d450369a4986e15f_u0} (@_root_.«JointFoundations».«FND02».«Iterations».«verification».{v8_closure_d450369a4986e15f_u0})
theorem _root_.«JointFoundations».«FND02».«MADensity».«localTests» : _root_.«Specs».«JointFoundations».«FND02».«MADensity».«local_type».{v8_closure_d450369a4986e15f_u0} :=
  @_root_.«JointFoundations».«FND02».«MADensity».«localTests_conditional».{v8_closure_d450369a4986e15f_u0}
