import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.NiceNames
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.LocalTest
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_01
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe u w
namespace JointFoundations.FND02
open Core Core.Names Core.Forcing Core.Atomic
open TruthProof NameProof ExtensionProof AtomicProof HierarchyProof PartialChoice
open private cut realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private memReal eqReal power unionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private maximal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_01
open private pairReal useOne oneReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private closedApp closedReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
open private useT useReal supp suppReal monoM monoS from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicTruth
open private conditionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicForcing
open private consequence ambient from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_01
open Specs.JointFoundations.FND02.Nice

namespace NiceProof
variable {A : Type w} [Nonempty A] {E : A → A → Prop} {α : Type}
  {C : Atomic.Codes} {N : Core.Names.Codes} {P R D p τ y B n : A}

local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "v5" => some (some (some (some (some none))))
local notation "v6" => some (some (some (some (some (some none)))))
local notation "v7" => some (some (some (some (some (some (some none))))))
local notation "s₂" x:max => some (some x)
local notation "s₃" x:max => some (some (some x))

def allowed (E : A → A → Prop) (C : Atomic.Codes) (P R D p τ y x q : A) :=
  (∃ s, graphValue E y x s) ∧ E q D ∧ stronger E R q p ∧
    (test E C.member P R x τ q ∨ ¬ ∃ r, E r P ∧ stronger E R r q ∧ test E C.member P R x τ r)

def independent (E : A → A → Prop) (P R B : A) :=
  ∀ x q r, graphValue E B x q → graphValue E B x r → compatible E P R q r → q = r

def solution (E : A → A → Prop) (C : Atomic.Codes) (P R D p τ y B n : A) :=
  (∀ z, E z B → ∃ x q, kuratowski E x q z ∧ allowed E C P R D p τ y x q) ∧
  independent E P R B ∧
  (∀ x q, allowed E C P R D p τ y x q →
    graphValue E B x q ∨ ∃ r, graphValue E B x r ∧ compatible E P R q r) ∧
  (∀ z, E z n ↔ E z B ∧ ∃ x q, kuratowski E x q z ∧ test E C.member P R x τ q)

def compatF (P R q r : α) :=
  bex P (Core.eval (some R) v0 (some q) ⊓ Core.eval (some R) v0 (some r))

def indF (P R B : α) :=
  univ (univ (univ ((Core.eval (s₃ B) v2 v1).imp ((Core.eval (s₃ B) v2 v0).imp
    ((compatF (s₃ P) (s₃ R) v1 v0).imp (Core.eq v1 v0))))))

def allowF (C : Atomic.Codes) (P R D p τ y x q : α) :=
  domainEntry y x ⊓ (mem q D ⊓ (Core.eval R q p ⊓
    (useT C.member P R x τ q ⊔ (bex P (Core.eval (some R) v0 (some q) ⊓
      useT C.member (some P) (some R) (some x) (some τ) v0)).not)))

def entryF (C : Atomic.Codes) (P R D p τ y z : α) :=
  exist (exist (Core.pair v1 v0 (s₂ z) ⊓ allowF C (s₂ P) (s₂ R) (s₂ D) (s₂ p) (s₂ τ) (s₂ y) v1 v0))

def posF (C : Atomic.Codes) (P R τ z : α) :=
  exist (exist (Core.pair v1 v0 (s₂ z) ⊓ useT C.member (s₂ P) (s₂ R) v1 (s₂ τ) v0))

def solveF (C : Atomic.Codes) (P R D p τ y B n : α) :=
  ball B (entryF C (some P) (some R) (some D) (some p) (some τ) (some y) v0) ⊓
  (indF P R B ⊓
  (univ (univ ((allowF C (s₂ P) (s₂ R) (s₂ D) (s₂ p) (s₂ τ) (s₂ y) v1 v0).imp
    (Core.eval (s₂ B) v1 v0 ⊔ exist (Core.eval (s₃ B) v2 v0 ⊓ compatF (s₃ P) (s₃ R) v1 v0)))) ⊓
   exactSet (mem v0 (some B) ⊓ posF C (some P) (some R) (some τ) v0) n))

theorem indReal (P R B : α) (v : α → A) :
    @Formula.Realize L A (interpret E) α (indF P R B) v ↔ independent E (v P) (v R) (v B) := by
  let _ := interpret E
  simp only [indF,compatF,Core.bex,univClause,existClause,Formula.realize_inf,
    Formula.realize_imp,realEval,memReal,eqReal,Option.elim,independent,compatible,stronger]

theorem allowReal (C : Atomic.Codes) (P R D p τ y x q : α) (v : α → A) :
    @Formula.Realize L A (interpret E) α (allowF C P R D p τ y x q) v ↔
      allowed E C (v P) (v R) (v D) (v p) (v τ) (v y) (v x) (v q) := by
  let _ := interpret E
  simp only [allowF,domainEntry,Core.bex,existClause,Formula.realize_inf,Formula.realize_sup,
    Formula.realize_not,realEval,memReal,useReal,Option.elim,allowed,stronger]

set_option maxHeartbeats 800000 in
theorem solveReal (C : Atomic.Codes) (P R D p τ y B n : α) (v : α → A) :
    @Formula.Realize L A (interpret E) α (solveF C P R D p τ y B n) v ↔
      solution E C (v P) (v R) (v D) (v p) (v τ) (v y) (v B) (v n) := by
  let _ := interpret E
  simp only [solveF,Core.ball,entryF,posF,compatF,Core.bex,exactSet,existClause,univClause,
    Formula.realize_inf,Formula.realize_sup,Formula.realize_imp,Formula.realize_iff,
    realEval,memReal,useReal,pairReal,indReal,allowReal,Option.elim,solution,compatible,stronger]

theorem solve (H : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (C : Atomic.Codes) (P R D p τ y : A) : ∃ B n, solution E C P R D p τ y B n := by
  obtain ⟨d,hd,_⟩ := existsDomain E H y
  obtain ⟨T,hT,_⟩ := existsProduct E H d D
  obtain ⟨U,hU⟩ := cut H T (fun z => ∃ x q, kuratowski E x q z ∧ allowed E C P R D p τ y x q)
    (k := 6) (entryF C (some 0) (some 1) (some 2) (some 3) (some 4) (some 5) v0)
    ![P,R,D,p,τ,y] (by
      intro z
      let _ := interpret E
      simp only [Core.satisfies,entryF,existClause,Formula.realize_inf,pairReal,allowReal,Option.elim]
      rfl)
  obtain ⟨W,hW⟩ := power H U
  obtain ⟨L',hL⟩ := cut H W (independent E P R) (k := 2) (indF (some 0) (some 1) v0)
    ![P,R] (fun _ => indReal _ _ _ _)
  have ok (b) : E b L' ↔ setIncl E b U ∧ independent E P R b :=
    (hL b).trans (and_congr_left' (hW b))
  obtain ⟨e,he⟩ := (emptySetSemantics E).mp (H _ ((memZF _).mpr (.inr (.inl rfl))))
  have ne : E e L' := (ok e).mpr ⟨fun z hz => (he z hz).elim,by
    rintro x q r ⟨z,hz,_⟩
    exact (he z hz).elim⟩
  have Z := (choiceEquivalences E H).2.2.mpr ac
  have chain : ∀ K, setIncl E K L' →
      (∀ a, E a K → ∀ b, E b K → setIncl E a b ∨ setIncl E b a) →
      ∃ u, E u L' ∧ ∀ a, E a K → setIncl E a u := by
    intro K sub comp
    obtain ⟨u,hu⟩ := unionSet H K
    refine ⟨u,(ok u).mpr ⟨?_,?_⟩,fun a ha z hz => (hu z).mpr ⟨a,ha,hz⟩⟩
    · intro z hz
      obtain ⟨a,ha,h⟩ := (hu z).mp hz
      exact ((ok a).mp (sub a ha)).1 z h
    rintro x q r ⟨z,hz,k⟩ ⟨t,ht,l⟩
    obtain ⟨a,ha,h⟩ := (hu z).mp hz
    obtain ⟨b,hb,j⟩ := (hu t).mp ht
    rcases comp a ha b hb with s|s
    · exact ((ok b).mp (sub b hb)).2 x q r ⟨z,s z h,k⟩ ⟨t,j,l⟩
    exact ((ok a).mp (sub a ha)).2 x q r ⟨z,h,k⟩ ⟨t,s t j,l⟩
  obtain ⟨B,hB,m⟩ := maximal H Z L' ⟨e,ne⟩ chain
  obtain ⟨sub,ind⟩ := (ok B).mp hB
  obtain ⟨n,hn⟩ := cut H B (fun z => ∃ x q, kuratowski E x q z ∧ test E C.member P R x τ q)
    (k := 3) (posF C (some 0) (some 1) (some 2) v0) ![P,R,τ] (by
      intro z
      let _ := interpret E
      simp only [Core.satisfies,posF,existClause,Formula.realize_inf,pairReal,useReal,Option.elim]
      rfl)
  refine ⟨B,n,fun z hz => ((hU z).mp (sub z hz)).2,ind,?_,hn⟩
  intro x q h
  by_cases c : ∃ r, graphValue E B x r ∧ compatible E P R q r
  · exact .inr c
  obtain ⟨t,kt,_⟩ := pairExists E H x q
  have ht := (hU t).mpr ⟨(hT t).mpr ⟨x,(hd x).mpr h.1,q,h.2.1,kt⟩,x,q,kt,h⟩
  obtain ⟨g,hg⟩ := cut H U (fun z => E z B ∨ z = t) (k := 2)
    (mem v0 (some 0) ⊔ Core.eq v0 (some 1)) ![B,t] (by
      intro z
      let _ := interpret E
      simp only [Core.satisfies,Formula.realize_sup,memReal,eqReal,Option.elim]
      rfl)
  have casesG (a b) (v : graphValue E g a b) : graphValue E B a b ∨ a = x ∧ b = q := by
    obtain ⟨z,hz,k⟩ := v
    exact ((hg z).mp hz).2.imp (fun j => ⟨z,j,k⟩) (pairEquality E H a b x q z t k kt).mp
  have ig : independent E P R g := by
    intro a b r i j co
    rcases casesG a b i with i|⟨rfl,rfl⟩
    · rcases casesG a r j with j|⟨rfl,rfl⟩
      · exact ind a b r i j co
      obtain ⟨s,hs,u,v⟩ := co
      exact (c ⟨b,i,s,hs,v,u⟩).elim
    rcases casesG a r j with j|⟨_,k⟩
    · exact (c ⟨r,j,co⟩).elim
    exact k.symm
  have eqg := m g ((ok g).mpr ⟨fun z hz => ((hg z).mp hz).1,ig⟩)
    fun z hz => (hg z).mpr ⟨sub z hz,.inl hz⟩
  exact .inl ⟨t,eqg.symm ▸ (hg t).mpr ⟨ht,.inr rfl⟩,kt⟩

def basics (E : A → A → Prop) (N : Core.Names.Codes) :=
  (∀ a b c d z, kuratowski E a b z → kuratowski E c d z → a = c ∧ b = d) ∧
  (∀ P o, E o P → ∀ i x, check E N o i x → name E N P x) ∧
  (∀ P B x, ∃ a, ∀ q, E q a ↔ E q P ∧ graphValue E B x q)

def basicF (N : Core.Names.Codes) : L.Sentence :=
  univ (univ (univ (univ (univ ((Core.pair v4 v3 v0).imp
    ((Core.pair v2 v1 v0).imp (Core.eq v4 v2 ⊓ Core.eq v3 v1))))))) ⊓
  (univ (ball v0 (univ (univ ((useOne N.checkF v2 v1 v0).imp (closedApp N.nameF v3 v0))))) ⊓
  univ (univ (univ (exist (exactSet (mem v0 v4 ⊓ Core.eval v3 v2 v0) v0)))))

theorem basicReal (N : Core.Names.Codes) :
    Core.satisfies E (basicF N) default ↔ basics E N := by
  let _ := interpret E
  simp only [Core.satisfies,basicF,Core.ball,exactSet,univClause,existClause,Formula.realize_inf,
    Formula.realize_imp,Formula.realize_iff,memReal,eqReal,pairReal,oneReal,closedReal,realEval,
    Option.elim,basics]
  rfl

def allF (C : Atomic.Codes) : L.Sentence :=
  univ (univ (univ (univ (univ (univ (exist (exist (solveF C v7 v6 v5 v4 v3 v2 v1 v0))))))))

theorem allReal (C : Atomic.Codes) :
    Core.satisfies E (allF C) default ↔ ∀ P R D p τ y, ∃ B n, solution E C P R D p τ y B n := by
  let _ := interpret E
  simp only [Core.satisfies,allF,univClause,existClause,solveReal,Option.elim]

theorem basicProof (H : modelsZF E) (ev : evaluations E N) : basics E N := by
  refine ⟨fun a b c d z i j => (pairEquality E H a b c d z z i j).mp rfl,ev.1,?_⟩
  intro P B x
  exact cut H P (graphValue E B x) (k := 2) (Core.eval (some 0) (some 1) v0) ![B,x]
    (fun _ => realEval _ _ _ _)

variable {o γ : A}

theorem admissible (b : basics E N) (s : solution E C P R D p τ y B n)
    {x q} (h : graphValue E B x q) : allowed E C P R D p τ y x q := by
  obtain ⟨z,hz,k⟩ := h
  obtain ⟨a,c,l,h⟩ := s.1 z hz
  obtain ⟨rfl,rfl⟩ := b.1 _ _ _ _ _ k l
  exact h

theorem positive (b : basics E N) (s : solution E C P R D p τ y B n) (x q) :
    graphValue E n x q ↔ graphValue E B x q ∧ test E C.member P R x τ q := by
  constructor
  · rintro ⟨z,hz,k⟩
    obtain ⟨j,a,c,l,h⟩ := (s.2.2.2 z).mp hz
    obtain ⟨rfl,rfl⟩ := b.1 _ _ _ _ _ k l
    exact ⟨⟨z,j,k⟩,h⟩
  rintro ⟨⟨z,hz,k⟩,h⟩
  exact ⟨z,(s.2.2.2 z).mpr ⟨hz,x,q,k,h⟩,k⟩

theorem cover (c : clauses E C P R) (pos : isPreorder E P R ∧ greatest E P R o)
    (d : dense E P R D) (hp : E p P) (s : solution E C P R D p τ y B n)
    {x} (hx : ∃ t, graphValue E y x t) (q) (hq : E q P) (qp : stronger E R q p) :
    ∃ r, graphValue E B x r ∧ compatible E P R q r := by
  have ord := pos.1.2.2
  have tr := ord.2
  have dec : ∃ r, stronger E R r q ∧ allowed E C P R D p τ y x r := by
    by_cases f : ∃ a, E a P ∧ stronger E R a q ∧ test E C.member P R x τ a
    · obtain ⟨a,ha,aq,h⟩ := f
      obtain ⟨r,rd,ra⟩ := d.2 a ha
      have hr := d.1 r rd
      have rq := tr r a q hr ha hq ra aq
      exact ⟨r,rq,hx,rd,tr r q p hr hq hp rq qp,.inl (monoM c ord ha hr ra h)⟩
    obtain ⟨r,rd,rq⟩ := d.2 q hq
    have hr := d.1 r rd
    refine ⟨r,rq,hx,rd,tr r q p hr hq hp rq qp,.inr ?_⟩
    rintro ⟨a,ha,ar,h⟩
    exact f ⟨a,ha,tr a r q ha hr hq ar rq,h⟩
  obtain ⟨r,rq,h⟩ := dec
  have hr := d.1 r h.2.1
  rcases s.2.2.1 x r h with j|⟨a,j,t,ht,u,v⟩
  · exact ⟨r,j,r,hr,rq,ord.1 r hr⟩
  exact ⟨a,j,t,ht,tr t r q ht hr hq u rq,v⟩

/-- A witness to membership in y yields a witness in n after meeting
the corresponding deciding slice. No existence of generics is needed. -/
theorem forced (b : basics E N) (l : laws E N) (c : clauses E C P R)
    (pos : isPreorder E P R ∧ greatest E P R o) (d : dense E P R D) (hp : E p P) (nt : name E N P τ)
    (inc : test E C.inclusion P R τ y p) (s : solution E C P R D p τ y B n) :
    test E C.equal P R τ n p := by
  have ord := pos.1.2.2
  have tr := ord.2
  refine (c.2.2 _ _ _ hp).mpr ⟨(c.2.1 _ _ _).mpr ?_,(c.2.1 _ _ _).mpr ?_⟩
  · intro t a k q hq qp qa
    have ha : E a P := by
      obtain ⟨z,hz,j⟩ := k
      obtain ⟨x,_,r,hr,i⟩ := (l.2.1 _ _).mp nt z hz
      exact (b.1 _ _ _ _ _ j i).2.symm ▸ hr
    have f := (c.2.1 _ _ _).mp inc t a k q hq qp qa
    apply (c.1 _ _ _).mpr
    intro r hr rq
    obtain ⟨w,hw,wr,x,u,xu,_,e⟩ := (c.1 _ _ _).mp f r hr rq
    have wq := tr w r q hw hr hq wr rq
    have wp := tr w q p hw hq hp wq qp
    obtain ⟨j,bj,v,hv,vw,vj⟩ := cover c pos d hp s ⟨u,xu⟩ w hw wp
    have eq := (c.2.2 _ _ _ hw).mp e
    have shrink (z) (hz : E z P) (zw : stronger E R z w) :=
      And.intro (monoS c ord hw hz zw eq.1) (monoS c ord hw hz zw eq.2)
    have vx : test E C.member P R x τ v := by
      apply (c.1 _ _ _).mpr
      intro z hz zv
      have zw := tr z v w hz hv hw zv vw
      have za := tr z w a hz hw ha zw (tr w q a hw hq ha wq qa)
      exact ⟨z,hz,ord.1 z hz,t,a,k,za,(c.2.2 _ _ _ hz).mpr (shrink z hz zw).symm⟩
    have dec := (admissible b s bj).2.2.2
    have nj := (positive b s x j).mpr ⟨bj,dec.resolve_right fun h => h ⟨v,hv,vj,vx⟩⟩
    exact ⟨v,hv,tr v w r hv hw hr vw wr,x,j,nj,vj,(c.2.2 _ _ _ hv).mpr (shrink v hv vw)⟩
  intro x j nj q hq _ qj
  obtain ⟨bj,h⟩ := (positive b s x j).mp nj
  exact monoM c ord (d.1 j (admissible b s bj).2.1) hq qj h

theorem buildResult (b : basics E N) (l : laws E N) (pairs : ∀ a b, ∃! z, kuratowski E a b z)
    (c : clauses E C P R) (pos : isPreorder E P R ∧ greatest E P R o) (d : dense E P R D)
    (hp : E p P) (nt : name E N P τ) (cy : check E N o γ y)
    (inc : test E C.inclusion P R τ y p) (s : solution E C P R D p τ y B n) :
    result E C N P R o D p τ γ B n := by
  have dom (x) : (∃ t, graphValue E y x t) ↔ ∃ i, E i γ ∧ check E N o i x := by
    constructor
    · rintro ⟨t,z,hz,k⟩
      obtain ⟨i,hi,a,h,l'⟩ := ( (l.2.2.1 o).2 γ y cy z).mp hz
      exact ⟨i,hi,(b.1 _ _ _ _ _ k l').1.symm ▸ h⟩
    rintro ⟨i,hi,h⟩
    obtain ⟨z,k,_⟩ := pairs x o
    exact ⟨o,z,((l.2.2.1 o).2 γ y cy z).mpr ⟨i,hi,x,h,k⟩,k⟩
  have inP (x q) (g : graphValue E B x q) := d.1 q (admissible b s g).2.1
  have desc (z) : E z n ↔ ∃ i, E i γ ∧ ∃ x, check E N o i x ∧
      ∃ q, graphValue E B x q ∧ test E C.member P R x τ q ∧ kuratowski E x q z := by
    constructor
    · intro h
      obtain ⟨hz,x,q,k,f⟩ := (s.2.2.2 z).mp h
      have g : graphValue E B x q := ⟨z,hz,k⟩
      obtain ⟨i,hi,j⟩ := (dom x).mp (admissible b s g).1
      exact ⟨i,hi,x,j,q,g,f,k⟩
    rintro ⟨_,_,x,_,q,⟨w,hw,j⟩,f,k⟩
    have h : E z B := by
      -- The ordered pair with these coordinates is unique.
      exact (pairs x q).unique j k ▸ hw
    exact (s.2.2.2 z).mpr ⟨h,x,q,k,f⟩
  refine ⟨(l.2.1 _ _).mpr ?_,forced b l c pos d hp nt inc s,desc,?_,?_⟩
  · intro z hz
    obtain ⟨i,_,x,h,q,g,_,k⟩ := (desc z).mp hz
    exact ⟨x,b.2.1 P o pos.2.1 i x h,q,inP x q g,k⟩
  · intro z hz
    obtain ⟨x,q,k,a⟩ := s.1 z hz
    obtain ⟨i,hi,h⟩ := (dom x).mp a.1
    exact ⟨i,hi,x,h,q,k⟩
  intro i hi x h
  obtain ⟨a,ha⟩ := b.2.2 P B x
  obtain ⟨t,ht⟩ := b.2.2 P n x
  have ae (q) : E q a ↔ graphValue E B x q :=
    (ha q).trans ⟨And.right,fun g => ⟨inP x q g,g⟩⟩
  have te (q) : E q t ↔ graphValue E n x q :=
    (ht q).trans ⟨And.right,fun g => ⟨inP x q ((positive b s x q).mp g).1,g⟩⟩
  have ta (q) : E q t ↔ E q a ∧ test E C.member P R x τ q :=
    (te q).trans ((positive b s x q).trans (and_congr_left' (ae q).symm))
  have aa : antichain E P R a := ⟨fun q hq => ((ha q).mp hq).1,
    fun q r hq hr ne co => ne (s.2.1 x q r ((ae q).mp hq) ((ae r).mp hr) co)⟩
  have at' : antichain E P R t := ⟨fun q hq => ((ht q).mp hq).1,
    fun q r hq hr => aa.2 q r ((ta q).mp hq).1 ((ta r).mp hr).1⟩
  refine ⟨a,t,ae,ta,te,aa,⟨aa.1,hp,?_⟩,at',?_,fun cc => ⟨cc a aa,cc t at'⟩⟩
  · intro q hq qp
    obtain ⟨r,g,k⟩ := cover c pos d hp s ((dom x).mpr ⟨i,hi,h⟩) q hq qp
    exact ⟨r,(ae r).mpr g,k⟩
  intro q hq
  obtain ⟨_,qd,qp,k⟩ := admissible b s ((ae q).mp hq)
  exact ⟨qd,qp,k.imp_right fun neg r hr rq f => neg ⟨r,hr,rq,f⟩⟩

def uniqueF : L.Sentence :=
  univ (univ (univ (univ ((Core.pair v3 v2 v1).imp ((Core.pair v3 v2 v0).imp
    (Core.eq v1 v0))))))

theorem uniqueReal :
    Core.satisfies E uniqueF default ↔
      ∀ a b z w, kuratowski E a b z → kuratowski E a b w → z = w := by
  let _ := interpret E
  simp only [Core.satisfies,uniqueF,univClause,Formula.realize_imp,pairReal,eqReal,Option.elim]

theorem impReal (f g : L.Sentence) :
    Core.satisfies E (f.imp g) default ↔
      (Core.satisfies E f default → Core.satisfies E g default) := by
  let _ := interpret E
  exact Formula.realize_imp

theorem realizeList (T : Finset L.Sentence) (ps : List L.Sentence)
    (h : ∀ p ∈ ps, Core.entails T p) (m : fragment E T) :
    ∀ p ∈ ps, Core.satisfies E p default := by
  let _ := interpret E
  let _ : A ⊨ (T : L.Theory) := Theory.Model.mk fun σ hσ => m σ hσ
  exact fun p hp => entailsAt (T : L.Theory) p (default : Empty → A) (h p hp)

theorem choiceSupport (f : L.Sentence)
    (hf : ∀ {A : Type (u+1)} [Nonempty A] (E : A → A → Prop), modelsZF E →
      Core.satisfies E choiceAx default → Core.satisfies E f default) :
    ∃ g : L.Sentence, Core.entails Core.ZF g ∧
      ∀ {A : Type (u+1)} [Nonempty A] (E : A → A → Prop),
        Core.satisfies E g default → Core.satisfies E choiceAx default → Core.satisfies E f default := by
  refine ⟨choiceAx.imp f,consequence.{u} _ ?_,?_⟩
  · exact fun E H => (impReal choiceAx f).mpr (hf E H)
  exact fun E => (impReal choiceAx f).mp

theorem solveCode (C : Atomic.Codes) : ∃ f : L.Sentence,
    ∀ {A : Type w} [Nonempty A] (E : A → A → Prop), Core.satisfies E f default ↔
      ∀ P R D p τ y, ∃ B n, solution E C P R D p τ y B n :=
  ⟨allF C,fun E => allReal (E := E) C⟩

end NiceProof
open NiceProof
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)


open private facts orderLaws graphIff hit hitS hitM hitE smaller from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicTruth
open private graphDown from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names

namespace NiceProof
variable {M : ZFSet.{u}} [Nonempty ↥M] {C : Atomic.Codes} {N : Core.Names.Codes}
local notation "I" => inner Vmem M

/-- Soundness needs only the preorder laws. Descend on the first name,
reversing the equality of subnames for the reverse inclusion. -/
theorem sound (tr : transSet Vmem M) (l : laws (M := ZFSet.{u}) Vmem N) (li : laws I N)
    (b : basics I N) (P R : ↥M) (G : ZFSet.{u})
    (pre : isPreorder Vmem P.val R.val) (gen : isGeneric Vmem M P.val R.val G)
    (f : facts I C P R) :
    ∀ x y : ↥M, name I N P x → name I N P y →
      hit I P R {p | p.val ∈ G} C.equal x y →
      ∀ a d, val Vmem N G x.val a → val Vmem N G y.val d → a = d := by
  let H : Set ↥M := {p | p.val ∈ G}
  have g : genericOver I P R H :=
    (ExternalGround.groundGeneric M tr P R G (fun _ h => gen.1.1 _ h)).mpr gen
  have ord : orderLaws I P R := by
    refine ⟨fun p hp => (graphIff tr R p p).mpr (pre.2.2.1 _ hp),?_⟩
    intro r q p hr hq hp rq qp
    exact (graphIff tr R r p).mpr (pre.2.2.2 r.val q.val p.val hr hq hp
      ((graphIff tr R r q).mp rq) ((graphIff tr R q p).mp qp))
  have sub {x t s : ↥M} (nx : name I N P x) (k : graphValue I x t s) :
      name I N P t ∧ I s P := by
    obtain ⟨z,hz,j⟩ := k
    obtain ⟨u,nu,r,hr,i⟩ := (li.2.1 P x).mp nx z hz
    obtain ⟨rfl,rfl⟩ := b.1 _ _ _ _ _ j i
    exact ⟨nu,hr⟩
  let soundPair := fun x y : ↥M => hit I P R H C.equal x y →
    ∀ a d, val Vmem N G x.val a → val Vmem N G y.val d → a = d
  have inc {x y : ↥M} (nx : name I N P x) (ny : name I N P y)
      (h : hit I P R H C.inclusion x y)
      (step : ∀ t s, graphValue I x t s → ∀ u r, graphValue I y u r → soundPair t u)
      {a d} (va : val Vmem N G x.val a) (vd : val Vmem N G y.val d) : a ⊆ d := by
    intro z hz
    obtain ⟨t,⟨s,sg,k⟩,vt⟩ := ((l.2.2.2.2.1 G).2 _ _ va z).mp hz
    obtain ⟨tm,sm,j⟩ := graphDown tr (x := x) k
    have m := (hitS f ord g x y (fun _ _ i => (sub nx i).2)).mp h _ _ j sg
    obtain ⟨u,r,i,rg,e⟩ := (hitM f ord g _ y (fun _ _ i => (sub ny i).2)).mp m
    obtain ⟨w,vw,_⟩ := (l.2.2.2.2.1 G).1 u.val
    have zw := step _ _ j u r i e z w vt vw
    exact ((l.2.2.2.2.1 G).2 _ _ vd z).mpr
      ⟨u.val,⟨r.val,rg,(graphIff tr y u r).mp i⟩,zw.symm ▸ vw⟩
  intro x
  refine (InvImage.wf (fun t : ↥M => t.val.rank) wellFounded_lt).induction
    (C := fun t => ∀ y, name I N P t → name I N P y → soundPair t y) x ?_
  intro t ih y nt ny e a d va vd
  have he := hitE f.1 ord g
  obtain ⟨ty,yt⟩ := (he t y).mp e
  have step (u s) (k : graphValue I t u s) (v r) (j : graphValue I y v r) :=
    ih u (smaller tr k) v (sub nt k).1 (sub ny j).1
  refine le_antisymm (inc nt ny ty step va vd) (inc ny nt yt ?_ vd va)
  intro v r j u s k vu m n vm vn
  exact (step u s k v r j ((he u v).mpr ((he v u).mp vu).symm) n m vn vm).symm
end NiceProof

theorem niceNamesPreorder : Specs.JointFoundations.FND02.Nice.niceNamesPreorder_type.{u} := by
  classical
  obtain ⟨C,_,_,hc⟩ := atomicForcing.{u+1}
  have cl : ∀ {A : Type (u+1)} [Nonempty A] (E : A → A → Prop), modelsZF E →
      ∀ P R, clauses E C P R := fun E H P R => (hc E H P R).2.1
  obtain ⟨a,az,ak⟩ := atomicTruth.{u} C cl
  obtain ⟨N,s,hn⟩ := names.{u+1}
  obtain ⟨l,_,ab⟩ := (hn (fun x y : ZFSet.{u} => x ∈ y)).2 ambient
  obtain ⟨code,real⟩ := solveCode.{u+1} C
  obtain ⟨g,hg,kg⟩ := choiceSupport.{u} code (fun E H ac =>
    (real E).mpr (NiceProof.solve H ac C))
  let ps : List L.Sentence := [s, basicF N, uniqueF, supp C, g]
  have hps : ∀ f ∈ ps, Core.entails Core.ZF f := by
    intro f hf
    simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl
    case inr.inr.inr.inr => exact hg
    all_goals apply consequence.{u}; intro A _ E H
    · exact (hn E).1.mpr ⟨((hn E).2 H).1,fun x y => (pairExists E H x y).exists⟩
    · exact (basicReal N).mpr (basicProof H ((hn E).2 H).2.1)
    · exact uniqueReal.mpr fun x y _ _ => (pairExists E H x y).unique
    · exact (suppReal C).mpr fun P R =>
        ⟨cl E H P R,conditionSet H _ P R,conditionSet H _ P R⟩
  obtain ⟨t,tz,ht⟩ := finite_consequences Core.ZF ps hps
  let S := insert choiceAx (a ∪ t)
  have sz : (S : L.Theory) ⊆ Core.ZFC := by
    intro σ h
    rcases Finset.mem_insert.mp h with e|k
    · exact .inl e
    exact .inr ((Finset.mem_union.mp k).elim (@az σ) (@tz σ))
  have get {A : Type (u+1)} [Nonempty A] (E : A → A → Prop) (m : fragment E S) :=
    realizeList t ps ht (E := E) (fun σ h => m σ
      (Finset.mem_insert_of_mem (Finset.mem_union_right _ h)))
  refine ⟨C,N,S,sz,l,?_,?_⟩
  · intro A _ E m
    have f := get E m
    obtain ⟨lawsN,pairs⟩ := (hn E).1.mp (f s List.mem_cons_self)
    have b := (basicReal N).mp (f _ (by simp [ps]))
    have uq := uniqueReal.mp (f uniqueF (by simp [ps]))
    have atoms := (suppReal C).mp (f _ (by simp [ps]))
    have sol := (real E).mp (kg E
      (f _ (by simp [ps])) (m _ (Finset.mem_insert_self _ _)))
    refine ⟨lawsN,fun P R => (atoms P R).1,?_⟩
    intro P R o D p τ γ pos d hp nt
    obtain ⟨y,cy,_⟩ := (lawsN.2.2.1 o).1 γ
    refine ⟨y,cy,b.2.1 P o pos.2.1 γ y cy,?_⟩
    intro inc
    obtain ⟨B,n,h⟩ := sol P R D p τ y
    refine ⟨B,n,buildResult b lawsN ?_ (atoms P R).1 pos d hp nt cy inc h⟩
    intro x q
    obtain ⟨z,k⟩ := pairs x q
    exact ⟨z,k,fun w j => uq x q w z j k⟩
  intro M _ tr m
  have abs := ab M tr (get _ m s List.mem_cons_self)
  have atom := (ak M tr).2 (fun σ h => m σ
    (Finset.mem_insert_of_mem (Finset.mem_union_left _ h)))
  refine ⟨abs,atom,?_⟩
  intro P R o D p τ γ B n pos nt res G gen pg
  obtain ⟨v,hv,_⟩ := (l.2.2.2.2.1 G).1 τ.val
  obtain ⟨w,hw,_⟩ := (l.2.2.2.2.1 G).1 n.val
  have li := ((hn _).1.mp (get _ m s List.mem_cons_self)).1
  have basic := (basicReal N).mp (get _ m _ (by simp [ps]))
  have f := (suppReal C).mp (get _ m _ (by simp [ps]))
  have e := NiceProof.sound tr l li basic P R G pos.1 gen (f P R)
    τ n ((abs.1 P τ).mpr nt) res.1 ⟨p,pg,res.2.1⟩ v w hv hw
  exact ⟨v,hv,e.symm ▸ hw⟩

theorem niceNames : Specs.JointFoundations.FND02.Nice.niceNames_type.{u} := by
  obtain ⟨C,N,S,sz,l,build,interp⟩ := niceNamesPreorder.{u}
  refine ⟨C,N,S,sz,l,?_,?_⟩
  · intro A _ E m
    obtain ⟨lawsN,cl,h⟩ := build E m
    exact ⟨lawsN,cl,fun P R o D p τ γ pos => h P R o D p τ γ ⟨pos.1.1,pos.2⟩⟩
  intro M _ tr m
  obtain ⟨ab,atom,h⟩ := interp M tr m
  exact ⟨ab,atom,fun P R o D p τ γ B n pos =>
    h P R o D p τ γ B n ⟨pos.1.1,pos.2⟩⟩

end JointFoundations.FND02
