import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.PrefixArguments
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.PrefixNames
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SmallPrefixes
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Infinitary
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.RankSizes
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SuccessorRegularity
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.PrefixArguments
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.PrefixNames
open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core Core.OrdinalRec Core.Inf Truth
open private power from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private HierarchyProof.successorOrd from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
open private Hartogs.rp from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_01
namespace PrefixProof
variable {M : Type w} [Nonempty M] {E : M → M → Prop}
variable {V R : M → M → Prop} {k K a b d x y z : M}

/-- Closure properties used to bound all tables, independent of their contents. -/
structure Closed (E : M → M → Prop) (K : M) : Prop where
  trans : Core.transSet E K
  common : ∀ x y, E x K → E y K → ∃ A, E A K ∧ Core.transSet E A ∧ E x A ∧ E y A
  power : ∀ A, E A K → ∃ B, E B K ∧ ∀ z, E z B ↔ setIncl E z A

theorem closedLevel (H : modelsZF E) (hh : hierarchy E R V)
    (hk : V k K) (lim : limitAt E k) : Closed E K := by
  have ok := hh.2.1 k K hk
  have levels := (hh.2.2.2.1 k K hk).2.2.2.1 lim
  have up (a A) (ha : E a k) (hA : V a A) :
      ∃ b B, E b k ∧ V b B ∧ ∀ z, E z B ↔ setIncl E z A := by
    obtain ⟨b,ob,hb⟩ := HierarchyProof.successorOrd H (hh.2.1 a A hA)
    have sub : setIncl E b k := by
      intro t ht
      rcases (hb t).mp ht with e|rfl
      · exact ok.1 a ha t e
      · exact ha
    have bk := (ordinalComparison E H b k ob ok).2.2.2.2.mpr
      ⟨sub,fun e => lim.2 ⟨a,e ▸ hb⟩⟩
    obtain ⟨B,hB,_⟩ := hh.2.2.1 b ob
    exact ⟨b,B,bk,hB,(hh.2.2.2.1 a A hA).2.2.1 b B hB hb⟩
  have inside (a A) (ha : E a k) (hA : V a A) : E A K := by
    obtain ⟨b,B,hb,hB,p⟩ := up a A ha hA
    exact (levels A).mpr ⟨b,hb,B,hB,(p A).mpr fun _ h => h⟩
  refine ⟨(hh.2.2.2.1 k K hk).1,?_,?_⟩
  · intro x y hx hy
    obtain ⟨a,ha,A,hA,hx⟩ := (levels x).mp hx
    obtain ⟨b,hb,B,hB,hy⟩ := (levels y).mp hy
    have trA := (hh.2.2.2.1 a A hA).1
    have trB := (hh.2.2.2.1 b B hB).1
    rcases ok.2.2.2.1 a ha b hb with rfl|h|h
    · cases (hh.2.2.1 _ (hh.2.1 _ A hA)).unique hA hB
      exact ⟨A,inside _ _ ha hA,trA,hx,hy⟩
    · exact ⟨B,inside _ _ hb hB,trB,
        (hh.2.2.2.1 a A hA).2.2.2.2.1 b B hB h x hx,hy⟩
    · exact ⟨A,inside _ _ ha hA,trA,hx,
        (hh.2.2.2.1 b B hB).2.2.2.2.1 a A hA h y hy⟩
  · intro x hx
    obtain ⟨a,ha,A,hA,hx⟩ := (levels x).mp hx
    obtain ⟨b,B,hb,hB,p⟩ := up a A ha hA
    obtain ⟨c,C,hc,hC,q⟩ := up b B hb hB
    obtain ⟨P,hP⟩ := power H x
    refine ⟨P,(levels P).mpr ⟨c,hc,C,hC,(q P).mpr ?_⟩,hP⟩
    intro t ht
    exact (p t).mpr fun u hu => (hh.2.2.2.1 a A hA).1 x hx u ((hP t).mp ht u hu)

namespace Closed
variable (cl : Closed E K)
include cl

omit [Nonempty M] in
theorem sub (ha : E a K) (h : setIncl E b a) : E b K := by
  obtain ⟨B,hB,p⟩ := cl.power a ha
  exact cl.trans B hB b ((p b).mpr h)

omit [Nonempty M] in
theorem pairs (ha : E a K) (hb : E b K) :
    ∃ C, E C K ∧ ∀ x y z, E x a → E y b → kuratowski E x y z → E z C := by
  obtain ⟨A,hA,tr,aa,bb⟩ := cl.common a b ha hb
  obtain ⟨B,hB,p⟩ := cl.power A hA
  obtain ⟨C,hC,q⟩ := cl.power B hB
  refine ⟨C,hC,?_⟩
  rintro x y z hx hy ⟨s,hs,t,ht,hz⟩
  apply (q z).mpr
  intro u hu
  apply (p u).mpr
  intro v hv
  rcases (hz u).mp hu with rfl|rfl
  · exact ((hs v).mp hv).elim (fun e => e.symm ▸ tr a aa x hx) (fun e => e.symm ▸ tr a aa x hx)
  · exact ((ht v).mp hv).elim (fun e => e.symm ▸ tr a aa x hx) (fun e => e.symm ▸ tr b bb y hy)

omit [Nonempty M] in
theorem assignmentsMem (ha : E a K) (hd : E d K) (hb : Sassignments E a d b) : E b K := by
  obtain ⟨C,hC,h⟩ := cl.pairs ha hd
  obtain ⟨B,hB,p⟩ := cl.power C hC
  apply cl.sub hB
  intro g hg
  obtain ⟨fg,into⟩ := (hb g).mp hg
  apply (p g).mpr
  intro z hz
  obtain ⟨x,hx,y,hy⟩ := fg.2 z hz
  exact h x y z hx (into x y ⟨z,hz,hy⟩) hy

variable {r o l n c i j W G t u v : M}

omit [Nonempty M] in
theorem rectangleMem (hb : E b K) (hd : E d K) (hw : Srectangle E b d W) : E W K := by
  obtain ⟨C,hC,h⟩ := cl.pairs hb hd
  apply cl.sub hC
  intro z hz
  obtain ⟨x,hx,y,hy,p⟩ := (hw z).mp hz
  exact h x y z hx hy p

omit [Nonempty M] in
theorem tableMem (ha : E a K) (hw : E W K)
    (hg : Stable E a r o l n d c i j b W G) : E G K := by
  obtain ⟨B,hB,p⟩ := cl.power W hw
  obtain ⟨C,hC,h⟩ := cl.pairs ha hB
  apply cl.sub hC
  intro z hz
  obtain ⟨x,hx,y,hy⟩ := hg.1.2 z hz
  obtain ⟨s,g,u,_,_,hu,step⟩ := hg.2 x hx
  have e := uniq hg.1 hu (show graphValue E G x y from ⟨z,hz,hy⟩)
  subst u
  exact h x y z hx ((p y).mpr fun t ht => ((step t).mp ht).1) hy

omit [Nonempty M] in
theorem pairParts (hz : E z K) (h : kuratowski E x y z) : E x K ∧ E y K := by
  obtain ⟨s,_,p,hp,hz'⟩ := h
  have h := cl.trans p (cl.trans z hz p ((hz' p).mpr (.inr rfl)))
  exact ⟨h x ((hp x).mpr (.inl rfl)),h y ((hp y).mpr (.inr rfl))⟩
end Closed

variable {r o l n c i j W G t u v e : M}

theorem validInput (H : modelsZF E) (hw : Srectangle E b d W)
    (hg : Stable E a r o l n d c i j b W G) (ht : SholdsAt E G t u) : E u b := by
  obtain ⟨y,U,hU,z,hz,hp⟩ := ht
  obtain ⟨s,g,U',_,_,hU',step⟩ := hg.2 t (dom hg.1 hU)
  cases uniq hg.1 hU hU'
  obtain ⟨x,hx,y',_,hp'⟩ := (hw z).mp ((step z).mp hz).1
  exact ((pairEquality E H _ _ _ _ _ _ hp hp').mp rfl).1.symm ▸ hx

variable {α : Type}

def TreeCode (E : M → M → Prop) (z a r t v o l n b e : M) :=
  ∃ z₁, kuratowski E a z₁ z ∧ ∃ z₂, kuratowski E r z₂ z₁ ∧
  ∃ z₃, kuratowski E t z₃ z₂ ∧ ∃ z₄, kuratowski E v z₄ z₃ ∧
  ∃ z₅, kuratowski E o z₅ z₄ ∧ ∃ z₆, kuratowski E l z₆ z₅ ∧
  ∃ z₇, kuratowski E n z₇ z₆ ∧ kuratowski E b e z₇

theorem rTree (a r t v o l n b e z : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (codeTree a r t v o l n b e z) s ↔
    TreeCode E (s z) (s a) (s r) (s t) (s v) (s o) (s l) (s n) (s b) (s e) := by
  let _ := interpret E
  simp only [codeTree,TreeCode,existClause,Formula.realize_inf,Hartogs.rp,Option.elim]

def TrueCode (E : M → M → Prop) (z d c i j : M) :=
  ∃ a r t v o l n b e G, TreeCode E z a r t v o l n b e ∧
    Sevaluation E a r o l n v d c i j G ∧ ∃ u, SholdsAt E G t u

theorem rTrue (z d c i j : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (trueIn z d c i j) s ↔
    TrueCode E (s z) (s d) (s c) (s i) (s j) := by
  let _ := interpret E
  simp only [trueIn,TrueCode,existClause,Formula.realize_inf,rTree,revaluation,rholdsAt,Option.elim,and_assoc]

theorem checkedOfHolds (H : modelsZF E) (cl : Closed E K) (hz : E z K) (hd : E d K)
    (h : Prefix.holds E z d c i j) : Prefix.checked E K z d c i j := by
  obtain ⟨a,r,t,v,o,l,n,b,e,G,tree,⟨B,W,hB,hW,hG⟩,u,hu⟩ :=
    (show TrueCode E z d c i j from (rTrue (0 : Fin 5) 1 2 3 4 ![z,d,c,i,j] (E := E)).mp h)
  have av : E a K ∧ E v K := by
    obtain ⟨_,p,_,q,_,s,_,w,_⟩ := tree
    exact ⟨(cl.pairParts hz p).1,(cl.pairParts (cl.pairParts (cl.pairParts
      (cl.pairParts hz p).2 q).2 s).2 w).1⟩
  have Bk := cl.assignmentsMem av.2 hd hB
  have Wk := cl.rectangleMem Bk hd hW
  refine ⟨a,r,t,v,o,l,n,b,e,B,W,G,u,?_,Bk,Wk,cl.tableMem av.1 Wk hG,
    validInput H hW hG hu,?_,?_,?_,?_⟩
  · exact (rTree _ _ _ _ _ _ _ _ _ _ _).mpr tree
  · exact (rassignments _ _ _ _).mpr hB
  · exact (rrectangle _ _ _ _).mpr hW
  · exact (rtable _ _ _ _ _ _ _ _ _ _ _ _ _).mpr hG
  · exact (rholdsAt _ _ _ _).mpr hu

open private Hartogs.inverse from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_01
open private memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private byInj from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.RankSizes

variable {T U f p h F P A B : M}

def Sat (E : M → M → Prop) (f p h : M) :=
  ∃ d c i j, Prefix.model E f p d c i j ∧ ∀ z, E z h → Prefix.holds E z d c i j

theorem rSat (f p h : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (satisfiable f p h) s ↔
    Sat E (s f) (s p) (s h) := by
  let _ := interpret E
  simp only [satisfiable,Sat,Prefix.model,Prefix.holds,Core.satisfies,existClause,
    Formula.realize_inf,rstructureOn,univClause,Formula.realize_imp,memReal,rTrue,Option.elim]
  rfl

theorem transportSat (ht : graphOn E T k) (hr : isRange E T A)
    (hs : isRange E U B) (tr : Prefix.transports E f p T F P U)
    (hu : graphOn E U k) (sat : Sat E f p A) : Sat E F P B := by
  obtain ⟨d,c,i,j,model,all⟩ := sat
  obtain ⟨I,J,m,eq⟩ := tr d c i j model
  refine ⟨d,c,I,J,m,?_⟩
  intro Z hZ
  obtain ⟨x,hx⟩ := (hs Z).mp hZ
  obtain ⟨z,hz,_⟩ := ht.1.2 x (dom hu hx)
  exact (eq x z Z hz hx).mp (all z ((hr z).mpr ⟨x,hz⟩))

theorem enumerate (H : modelsZF E) (hsize : sameSize E h k) :
    ∃ T, graphOn E T k ∧ isRange E T h ∧
      ∀ x y z, graphValue E T x z → graphValue E T y z → x = y := by
  obtain ⟨g,hg,rg,inj⟩ := hsize
  obtain ⟨T,ht,vals⟩ := Hartogs.inverse H rg inj
  refine ⟨T,ht,fun z => ?_,fun x y z hx hy =>
    uniq hg ((vals x z).mp hx) ((vals y z).mp hy)⟩
  simp only [vals,hg.1.1]

theorem imageExists (H : modelsZF E) (T a : M) : ∃ A, Prefix.image E T a A := by
  obtain ⟨g,hg,_⟩ := existsRestriction E H T a
  obtain ⟨A,hr,_⟩ := existsRange E H g
  exact ⟨A,fun z => (hr z).trans (exists_congr fun x => restrictedValue H hg x z)⟩

theorem imageShort (H : modelsZF E) (ac : satisfies E choiceAx default)
    (ok : isOrdSet E k) (ha : E a k) (ht : graphOn E T k)
    (inj : ∀ x y z, graphValue E T x z → graphValue E T y z → x = y)
    (im : Prefix.image E T a A) : Sshort E k A := by
  obtain ⟨g,hg,_⟩ := existsRestriction E H T a
  have val := restrictedValue H hg
  have rg : isRange E g A := fun z => (im z).trans (exists_congr fun x => (val x z).symm)
  obtain ⟨u,hu,rev⟩ := Hartogs.inverse H rg
    (fun x y z hx hy => inj x y z ((val x z).mp hx).2 ((val y z).mp hy).2)
  apply byInj H ac ok ha
  exact ⟨u,hu,fun x y h => ((val y x).mp ((rev x y).mp h)).1,
    fun x y z hx hy => uniq ht ((val z x).mp ((rev x z).mp hx)).2
      ((val z y).mp ((rev y z).mp hy)).2⟩

theorem shortPrefixSat (H : modelsZF E) (ac : satisfies E choiceAx default)
    (s : α → M) (k f p h : α) (ok : isOrdSet E (s k))
    (loc : satisfies E (localModels k f p h) s)
    (ht : graphOn E T (s k)) (hr : isRange E T (s h))
    (inj : ∀ x y z, graphValue E T x z → graphValue E T y z → x = y)
    (ha : E a (s k)) (im : Prefix.image E T a A) : Sat E (s f) (s p) A := by
  let _ := interpret E
  simp only [Core.satisfies,localModels,univClause,Formula.realize_imp,Formula.realize_inf,
    Core.subset,Core.ball,memReal,rshort,rSat,Option.elim] at loc
  refine loc A ⟨?_,imageShort H ac ok ha ht inj im⟩
  intro z hz
  obtain ⟨x,_,hx⟩ := (im z).mp hz
  exact (hr z).mpr ⟨x,hx⟩

omit [Nonempty M] in
theorem parts (tr : Core.transSet E A) (hz : E z A) (h : kuratowski E x y z) :
    E x A ∧ E y A := by
  obtain ⟨s,_,p,hp,hz'⟩ := h
  have h := tr p (tr z hz p ((hz' p).mpr (.inr rfl)))
  exact ⟨h x ((hp x).mpr (.inl rfl)),h y ((hp y).mpr (.inr rfl))⟩

omit [Nonempty M] in
theorem coords (tr : Core.transSet E A) (hf : E f A) (h : graphValue E f x y) :
    E x A ∧ E y A := by
  obtain ⟨z,hz,hp⟩ := h
  exact parts tr (tr f hf z hz) hp

omit [Nonempty M] in
theorem tupleBound (cl : Closed E K) (ha : E a K) (hd : E d K) :
    ∃ B, E B K ∧ ∀ l g, setIncl E l a → Stuple E l d g → E g B := by
  obtain ⟨C,hC,h⟩ := cl.pairs ha hd
  obtain ⟨B,hB,p⟩ := cl.power C hC
  refine ⟨B,hB,?_⟩
  rintro l g sub ⟨fg,into⟩
  apply (p g).mpr
  intro z hz
  obtain ⟨x,hx,y,hy⟩ := fg.2 z hz
  exact h x y z (sub x hx) (into x y ⟨z,hz,hy⟩) hy

omit [Nonempty M] in
theorem partMem (cl : Closed E K) (hA : E A K) (tr : Core.transSet E A)
    (hf : E f A) (hi : Spart E f i) (hB : E B K)
    (bound : ∀ x l g, graphValue E f x l → graphValue E i x g → E l A → E g B) :
    E i K := by
  obtain ⟨C,hC,pair⟩ := cl.pairs hA hB
  obtain ⟨s,hs,sub⟩ := hi
  apply cl.sub hC
  intro z hz
  obtain ⟨x,hx,g,hg⟩ := hs.2 z hz
  obtain ⟨l,hl⟩ := sub x hx
  obtain ⟨xa,la⟩ := coords tr hf hl
  exact pair x g z xa (bound x l g hl ⟨z,hz,hg⟩ la) hg

theorem modelMem (cl : Closed E K) (hf : E f K) (hp : E p K) (hd : E d K)
    (hm : Prefix.model E f p d c i j) : E c K ∧ E i K ∧ E j K := by
  have m : SstructureOn E f p d c i j :=
    (rstructureOn (E := E) (0 : Fin 6) 1 2 3 4 5 ![f,p,d,c,i,j]).mp hm
  obtain ⟨A,hA,tr,fa,pa⟩ := cl.common f p hf hp
  obtain ⟨B,hB,tuples⟩ := tupleBound cl hA hd
  obtain ⟨C,hC,ops⟩ := tupleBound cl hB hd
  obtain ⟨D,hD,rels⟩ := cl.power B hB
  refine ⟨cl.trans d hd c m.1,partMem cl hA tr fa m.2.1 hC ?_,
    partMem cl hA tr pa m.2.2.1 hD ?_⟩
  · intro x l g hx hg hl
    obtain ⟨b,hb,t⟩ := m.2.2.2.1 x l g ⟨hx,hg⟩
    exact ops b g (fun u hu => tuples l u (tr l hl) ((hb u).mp hu)) t
  · intro x l g hx hg hl
    exact (rels g).mpr fun u hu => tuples l u (tr l hl) (m.2.2.2.2 x l g ⟨hx,hg⟩ u hu)

omit [Nonempty M] in
theorem jointCover (cl : Closed E K) (hf : E f K) (hp : E p K) (hh : E h K) (ho : E o K) :
    ∃ A, E A K ∧ Core.transSet E A ∧ E f A ∧ E p A ∧ E h A ∧ E o A := by
  obtain ⟨B,hB,_,fb,pb⟩ := cl.common f p hf hp
  obtain ⟨C,hC,_,hc,oc⟩ := cl.common h o hh ho
  obtain ⟨A,hA,tr,ba,ca⟩ := cl.common B C hB hC
  exact ⟨A,hA,tr,tr B ba f fb,tr B ba p pb,tr C ca h hc,tr C ca o oc⟩

open private realCard from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
open private realEval realGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private initReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.RankSizes
open private selfCard from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
open private levelContains levelInduction from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.RankSizes
open ClassRec
variable {m : ℕ} {q : Rel m} {params : Fin m → M}

theorem ordinalsInLevel (H : modelsZF E) (hh : hierarchy E R (instanceRel E q params))
    (hk : instanceRel E q params k K)
    (sizes : ∀ a A, E a k → instanceRel E q params a A → Sshort E k A) :
    setIncl E k K := by
  apply levelContains H hh hk
  have h := levelInduction H (hh.2.1 k K hk) hh (fun a A ha hA ih =>
    ⟨sizes a A ha hA,levelContains H hh hA fun b B hb hB => (ih b B hb hB).2⟩)
  exact fun b B hb hB => (h b B hb hB).2

theorem boundedByCover (H : modelsZF E) {μ : M} (tr : Core.transSet E A)
    (hf : E f A) (hp : E p A) (hh : E h A) (card : isCardOf E A μ) :
    Prefix.bounded E μ f p h := by
  have small (x) (hx : E x A) : injectsInto E x μ :=
    injectionTrans H (inclusionInjection H (tr x hx)) (sizeInjections H card.2.1).1
  refine ⟨small _ hh,small _ hf,small _ hp,?_,?_⟩
  · rintro x y (h|h)
    · exact small _ (coords tr hf h).2
    · exact small _ (coords tr hp h).2
  intro z hz a r t v o l n b e code
  have tree : TreeCode E z a r t v o l n b e :=
    (rTree (E := E) (0 : Fin 10) 1 2 3 4 5 6 7 8 9 ![a,r,t,v,o,l,n,b,e,z]).mp code
  obtain ⟨_,p₁,_,p₂,_,p₃,_,p₄,_⟩ := tree
  obtain ⟨aa,za⟩ := parts tr (tr h hh z hz) p₁
  exact ⟨small _ aa,small _ (parts tr (parts tr (parts tr za p₂).2 p₃).2 p₄).1⟩

theorem prefixCoverBound (H : modelsZF E) (ac : satisfies E choiceAx default)
    (s : α → M) (k : α) (hi : satisfies E (stronglyInaccessible k) s)
    (hh : hierarchy E R (instanceRel E q params)) (hk : instanceRel E q params (s k) K)
    (hf : E f K) (hp : E p K) (ht : E h K) :
    ∃ μ θ, E μ (s k) ∧ satisfies E (infiniteCardinal (0 : Fin 1)) ![μ] ∧
      Prefix.bounded E μ f p h ∧ E θ (s k) ∧
      satisfies E (twoPower (0 : Fin 2) 1) ![μ,θ] ∧
      ∃ A, Core.transSet E A ∧ E f A ∧ E p A ∧ E h A ∧ isCardOf E A μ := by
  have rs := rankSizes E H ac s k hi q params R hh
  have incl := ordinalsInLevel H hh hk rs.1
  let _ := interpret E
  simp only [Core.satisfies,Core.stronglyInaccessible,Core.uncountableRegular,Formula.realize_inf,
    Core.bex,existClause,memReal,rOmega,Option.elim] at hi
  obtain ⟨inf,_⟩ := (cofinalRealize E s k k).2.2.mp hi.1.1
  obtain ⟨ik,w,hw,sw⟩ := (sizeRealize E s k k).2.2.2.mp inf
  obtain ⟨o,ho,lo⟩ := hi.1.2
  have cl := closedLevel H hh hk (infiniteInitialLimit E H (s k) w ik hw sw)
  obtain ⟨A,hA,tr,fa,pa,ha,oa⟩ := jointCover cl hf hp ht (incl o ho)
  obtain ⟨μ,cm,hm⟩ := (rs.2 K hk).1 A hA
  have io := omegaInitial H ac lo
  have im := cardInitial H cm
  have om := (cardinalComparison E H o A o μ (selfCard H io) cm).1.mp
    (inclusionInjection H (tr o oa))
  have infμ : satisfies E (infiniteCardinal (0 : Fin 1)) ![μ] :=
    (sizeRealize E ![μ] 0 0).2.2.2.mpr ⟨im,o,lo,
      (ordinalComparison E H o μ io.1 im.1).2.2.2.1.mpr om⟩
  have lim := hi.2
  simp only [Core.strongLimit,Core.ball,Core.bex,Formula.realize_inf,Formula.realize_imp,
    univClause,existClause,memReal,Option.elim] at lim
  obtain ⟨θ,hθ,pow⟩ := lim.2 μ hm ((sizeRealize E (fun t : Option α => t.elim μ s)
    none none).2.2.1.mpr im)
  refine ⟨μ,θ,hm,infμ,boundedByCover H tr fa pa ha cm,hθ,?_,A,tr,fa,pa,ha,cm⟩
  simp only [Core.satisfies,Core.twoPower,Core.cardinalPow,Core.functionSet,Core.ball,Core.bex,existClause,univClause,Formula.realize_inf,Formula.realize_iff,Formula.realize_imp,rNum,realCard,realGraph,realEval,memReal,initReal,Option.elim] at pow ⊢
  exact pow

theorem prefixBound (H : modelsZF E) (ac : satisfies E choiceAx default)
    (s : α → M) (k : α) (hi : satisfies E (stronglyInaccessible k) s)
    (hh : hierarchy E R (instanceRel E q params)) (hk : instanceRel E q params (s k) K)
    (hf : E f K) (hp : E p K) (ht : E h K) :
    ∃ μ θ, E μ (s k) ∧ satisfies E (infiniteCardinal (0 : Fin 1)) ![μ] ∧
      Prefix.bounded E μ f p h ∧ E θ (s k) ∧
      satisfies E (twoPower (0 : Fin 2) 1) ![μ,θ] := by
  obtain ⟨μ,θ,hm,inf,b,hθ,pow,_⟩ := prefixCoverBound H ac s k hi hh hk hf hp ht
  exact ⟨μ,θ,hm,inf,b,hθ,pow⟩

open private cut from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private unionLevels from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.RankSizes

/-- Membership of the value at x in the level of index y. -/
def atLevel (E : M → M → Prop) (T g x y : M) :=
  ∃ z A, graphValue E T x z ∧ graphValue E g y A ∧ E z A

def atLevelForm (T g x y : α) : Form α :=
  exist (exist (Core.eval (some (some T)) (some (some x)) (some none) ⊓
    Core.eval (some (some g)) (some (some y)) none ⊓ Core.mem (some none) none))

theorem rLevel (T g x y : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (atLevelForm T g x y) s ↔
      atLevel E (s T) (s g) (s x) (s y) := by
  let _ := interpret E
  simp only [atLevelForm,atLevel,existClause,Formula.realize_inf,realEval,memReal,Option.elim,and_assoc]

theorem firstLevels (H : modelsZF E) (ok : isOrdSet E k) (g : M)
    (total : ∀ x, E x a → ∃ y, E y k ∧ atLevel E T g x y) :
    ∃ f, graphOn E f a ∧ ∀ x y, graphValue E f x y → E y k ∧ atLevel E T g x y := by
  let R (x y : M) := E y k ∧ atLevel E T g x y ∧ ∀ t, E t y → ¬ atLevel E T g x t
  let P : Rel 3 := Core.mem none (some (some 0)) ⊓
    atLevelForm (some (some 1)) (some (some 2)) (some none) none ⊓
    Core.ball none (atLevelForm (some (some (some 1))) (some (some (some 2)))
      (some (some none)) none).not
  have spec (x y) : instanceRel E P ![k,T,g] x y ↔ R x y := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,P,R,Core.ball,Formula.realize_inf,Formula.realize_imp,
      Formula.realize_not,univClause,rLevel,memReal,Option.elim,and_assoc]
    rfl
  have fn (x) (hx : E x a) : ∃! y, instanceRel E P ![k,T,g] x y := by
    simp only [spec]
    obtain ⟨D,hD⟩ := cut H k (atLevel E T g x)
      (atLevelForm (some 0) (some 1) (some 2) none) ![T,g,x] (fun y =>
        rLevel (E := E) (some 0) (some 1) (some 2) none (fun i => i.elim y ![T,g,x]))
    obtain ⟨y,hy⟩ := total x hx
    obtain ⟨b,hb,hmin⟩ := ok.2.1 D (fun t ht => ((hD t).mp ht).1) ⟨y,(hD y).mpr hy⟩
    obtain ⟨bk,hb'⟩ := (hD b).mp hb
    refine ⟨b,⟨bk,hb',fun t ht h => hmin t ((hD t).mpr ⟨ok.1 b bk t ht,h⟩) ht⟩,?_⟩
    rintro t ⟨tk,ht,mt⟩
    rcases ok.2.2.2.1 t tk b bk with e|e|e
    · exact e
    · exact (hmin t ((hD t).mpr ⟨tk,ht⟩) e).elim
    · exact (mt b e hb').elim
  obtain ⟨f,⟨hf,vals⟩,_⟩ := exactGraph E H P ![k,T,g] a fn
  refine ⟨f,hf,fun x y h => ?_⟩
  obtain ⟨hk,hl,_⟩ := (spec x y).mp ((vals x y).mp h).2
  exact ⟨hk,hl⟩

theorem imageMemOn (H : modelsZF E) (ac : satisfies E choiceAx default)
    (s : α → M) (k : α) (hi : satisfies E (stronglyInaccessible k) s)
    (hh : hierarchy E R (instanceRel E q params)) (hk : instanceRel E q params (s k) K)
    {domain : M} (ht : graphOn E T domain) (inc : setIncl E a domain) (into : ∀ x z, graphValue E T x z → E z K)
    (ha : E a (s k)) (im : Prefix.image E T a A) : E A K := by
  let _ := interpret E
  simp only [Core.satisfies,Core.stronglyInaccessible,Core.uncountableRegular,
    Formula.realize_inf] at hi
  obtain ⟨inf,reg⟩ := (cofinalRealize E s k k).2.2.mp hi.1.1
  obtain ⟨ik,w,hw,sw⟩ := (sizeRealize E s k k).2.2.2.mp inf
  have lim := infiniteInitialLimit E H (s k) w ik hw sw
  obtain ⟨g,_,vals⟩ := unionLevels H hh ik.1
  have level := (hh.2.2.2.1 _ _ hk).2.2.2.1 lim
  have total (x) (hx : E x a) : ∃ y, E y (s k) ∧ atLevel E T g x y := by
    obtain ⟨z,hz,_⟩ := ht.1.2 x (inc x hx)
    obtain ⟨y,hy,B,hB,hzB⟩ := (level z).mp (into x z hz)
    exact ⟨y,hy,z,B,hz,(vals y B).mpr ⟨hy,hB⟩,hzB⟩
  obtain ⟨f,hf,first⟩ := firstLevels H ik.1 g total
  obtain ⟨b,hb,high⟩ := shortSequenceBound E H ac (s k) w ik hw sw reg a f ha hf
    (fun x y h => (first x y h).1)
  obtain ⟨B,hB,_⟩ := hh.2.2.1 b (ordMember ik.1 hb)
  obtain ⟨c,oc,hc⟩ := HierarchyProof.successorOrd H (ordMember ik.1 hb)
  have ck : E c (s k) := by
    apply (ordinalComparison E H c (s k) oc ik.1).2.2.2.2.mpr
    refine ⟨?_,fun e => lim.2 ⟨b,e ▸ hc⟩⟩
    intro t ht
    rcases (hc t).mp ht with h|rfl
    · exact ik.1.1 b hb t h
    · exact hb
  obtain ⟨C,hC,_⟩ := hh.2.2.1 c (ordMember ik.1 ck)
  refine (level A).mpr ⟨c,ck,C,hC,((hh.2.2.2.1 b B hB).2.2.1 c C hC hc A).mpr ?_⟩
  intro z hz
  obtain ⟨x,hx,hxz⟩ := (im z).mp hz
  obtain ⟨y,hy,_⟩ := hf.1.2 x hx
  obtain ⟨_,t,D,hxt,hD,htD⟩ := first x y hy
  cases uniq ht hxt hxz
  exact (hh.2.2.2.1 y D ((vals y D).mp hD).2).2.2.2.2.1 b B hB (high x y hy) _ htD

theorem imageMem (H : modelsZF E) (ac : satisfies E choiceAx default)
    (s : α → M) (k : α) (hi : satisfies E (stronglyInaccessible k) s)
    (hh : hierarchy E R (instanceRel E q params)) (hk : instanceRel E q params (s k) K)
    (ht : graphOn E T (s k)) (into : ∀ x z, graphValue E T x z → E z K)
    (ha : E a (s k)) (im : Prefix.image E T a A) : E A K := by
  exact imageMemOn H ac s k hi hh hk ht ((hh.2.1 _ _ hk).1 a ha) into ha im

/-- Regularity bounds sequences indexed by an arbitrary small set, via an
internal enumeration. This also handles alphabets that are not ordinals. -/
theorem boundSmallDomain (H : modelsZF E) (ac : satisfies E choiceAx default)
    (ik : isInitial E k) (ho : Omega.leastInductive E o) (ok : setIncl E o k)
    (reg : isCofinality E k k) (ha : Sshort E k a) (hf : graphOn E f a)
    (into : ∀ x y, graphValue E f x y → E y k) :
    ∃ b, E b k ∧ ∀ x y, graphValue E f x y → E y b := by
  obtain ⟨l,cl,hl⟩ := ha
  obtain ⟨T,ht,hr,_⟩ := enumerate H cl.2.1
  let P : Rel 2 := exist (Core.eval (some (some (some 0))) (some (some none)) none ⊓
    Core.eval (some (some (some 1))) none (some none))
  have spec (x y) : instanceRel E P ![T,f] x y ↔
      ∃ t, graphValue E T x t ∧ graphValue E f t y := by
    let _ := interpret E
    simp only [instanceRel,P,Core.satisfies,existClause,Formula.realize_inf,realEval,Option.elim]
    rfl
  have fn (x) (hx : E x l) : ∃! y, instanceRel E P ![T,f] x y := by
    simp only [spec]
    obtain ⟨t,hx',_⟩ := ht.1.2 x hx
    obtain ⟨y,hy,_⟩ := hf.1.2 t ((hr t).mpr ⟨x,hx'⟩)
    refine ⟨y,⟨t,hx',hy⟩,?_⟩
    rintro z ⟨u,hu,hz⟩
    cases uniq ht hx' hu
    exact uniq hf hz hy
  obtain ⟨g,⟨hg,vals⟩,_⟩ := exactGraph E H P ![T,f] l fn
  simp only [spec] at vals
  obtain ⟨b,hb,high⟩ := shortSequenceBound E H ac k o ik ho ok reg l g hl hg (by
    intro x y h
    obtain ⟨_,t,_,hy⟩ := (vals x y).mp h
    exact into t y hy)
  refine ⟨b,hb,?_⟩
  intro x y h
  obtain ⟨t,ht'⟩ := (hr x).mp (dom hf h)
  exact high t y ((vals t y).mpr ⟨dom ht ht',x,ht',h⟩)

/-- At a union of μ⁺ increasing stages, a simultaneous assignment on any
alphabet of size at most μ already takes all its values in one stage. -/
theorem tupleStage (H : modelsZF E) (ac : satisfies E choiceAx default)
    {μ δ g : M} (succ : isSuccessorCardinal E μ δ)
    (ho : Omega.leastInductive E o) (om : setIncl E o μ)
    (hg : graphOn E g δ)
    (mono : ∀ i j X Y, E i j → graphValue E g i X → graphValue E g j Y → setIncl E X Y)
    (cover : ∀ z, E z d → ∃ i X, graphValue E g i X ∧ E z X)
    (small : injectsInto E a μ) (ht : Stuple E a d T) :
    ∃ i X, graphValue E g i X ∧ Stuple E a X T := by
  obtain ⟨od,reg⟩ := successorRegularity E H ac μ δ o succ ho om
  obtain ⟨l,⟨cl,_⟩,_⟩ := cardinalExists E H ac a
  have hl := ((successorBounds E H μ δ succ).2.2 l).mpr
    ⟨cl.1,injectionTrans H (sizeInjections H cl.2.1).2 small⟩
  have total (x) (hx : E x a) : ∃ y, E y δ ∧ atLevel E T g x y := by
    obtain ⟨z,hz,_⟩ := ht.1.1.2 x hx
    obtain ⟨i,X,hi,hX⟩ := cover z (ht.2 x z hz)
    exact ⟨i,dom hg hi,z,X,hz,hi,hX⟩
  obtain ⟨f,hf,first⟩ := firstLevels H succ.2.1.1 g total
  obtain ⟨b,hb,high⟩ := boundSmallDomain H ac succ.2.1 ho od reg ⟨l,cl,hl⟩ hf
    (fun x y h => (first x y h).1)
  obtain ⟨B,hB,_⟩ := hg.1.2 b hb
  refine ⟨b,B,hB,ht.1,?_⟩
  intro x z hz
  obtain ⟨y,hy,_⟩ := hf.1.2 x (dom ht.1 hz)
  obtain ⟨_,t,Y,ht',hY,ty⟩ := first x y hy
  cases uniq ht.1 hz ht'
  exact mono y b Y B (high x y hy) hY hB z ty

open private buildInjection from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CardinalComparison
open private extSet graphExt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private binarySpace encodeSubsets from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.RankSizes

/-- An entry of the flattened Boolean matrix. The map i indexes rows and j
encodes each domain element by a binary function. -/
def bitAt (E : M → M → Prop) (i j u T z : M) :=
  ∃ x y r t g, graphValue E T x y ∧ graphValue E i x r ∧
    graphValue E j y g ∧ graphValue E g t u ∧ kuratowski E r t z

local notation "up5" x:max => some (some (some (some (some x))))
local notation "w0" => none
local notation "w1" => some none
local notation "w2" => some (some none)
local notation "w3" => some (some (some none))
local notation "w4" => some (some (some (some none)))

def bitForm (i j u T z : α) : Form α :=
  exist (exist (exist (exist (exist
    (Core.eval (up5 T) w4 w3 ⊓ Core.eval (up5 i) w4 w2 ⊓
      Core.eval (up5 j) w3 w0 ⊓ Core.eval w0 w1 (up5 u) ⊓ Core.pair w2 w1 (up5 z))))))

theorem rBit (i j u T z : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (bitForm i j u T z) s ↔
      bitAt E (s i) (s j) (s u) (s T) (s z) := by
  let _ := interpret E
  simp only [bitForm,bitAt,existClause,Formula.realize_inf,realEval,Hartogs.rp,Option.elim,and_assoc]

variable {μ θ S D Q : M}

theorem matrixBound (H : modelsZF E) (ha : injectsInto E a μ) (hd : injectsInto E d B)
    (hs : Sassignments E a d S) (hb : binarySpace E μ D B) (bits : twoSet E z u D)
    (hq : isProduct E μ μ Q) (hp : ∀ X, E X P ↔ setIncl E X Q) :
    injectsInto E S P := by
  obtain ⟨i,hi,ri,ii⟩ := ha
  obtain ⟨j,hj,rj,ij⟩ := hd
  let R (T X : M) := ∀ p, E p X ↔ E p Q ∧ bitAt E i j u T p
  let F : Rel 4 := univ ((Core.mem w0 w1).iff (Core.mem w0 (some (some (some 0))) ⊓
    bitForm (some (some (some 1))) (some (some (some 2))) (some (some (some 3))) w2 w0))
  refine (buildInjection H S P R F ![Q,i,j,u] ?_ ?_ ?_ ?_).1
  · intro T X
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,F,R,univClause,Formula.realize_iff,
      Formula.realize_inf,memReal,rBit,Option.elim]
    rfl
  · intro T _
    obtain ⟨X,hX⟩ := cut H Q (bitAt E i j u T) (bitForm (some 0) (some 1)
      (some 2) (some 3) none) ![i,j,u,T] (fun x =>
        rBit (E := E) (some 0) (some 1) (some 2) (some 3) none
          (fun t => t.elim x ![i,j,u,T]))
    exact ⟨X,hX,fun Y hY => extSet H fun p => (hY p).trans (hX p).symm⟩
  · exact fun T X _ h => (hp X).mpr fun p h' => ((h p).mp h').1
  intro T U X ht hu rt ru
  obtain ⟨ft,it⟩ := (hs T).mp ht
  obtain ⟨fu,iu⟩ := (hs U).mp hu
  have same (x y Y) (ty : graphValue E T x y) (uy : graphValue E U x Y) : y = Y := by
    obtain ⟨r,hr,_⟩ := hi.1.2 x (dom ft ty)
    obtain ⟨g,hg,_⟩ := hj.1.2 y (it x y ty)
    obtain ⟨G,hG,_⟩ := hj.1.2 Y (iu x Y uy)
    have decode (L v f t p) (fl : graphOn E L a) (rl : R L X)
        (lv : graphValue E L x v) (jv : graphValue E j v f)
        (tm : E t μ) (pair : kuratowski E r t p) : graphValue E f t u ↔ E p X := by
      constructor
      · exact fun h => (rl p).mpr ⟨(hq p).mpr ⟨r,ri x r hr,t,tm,pair⟩,x,v,r,t,f,lv,hr,jv,h,pair⟩
      · intro h
        obtain ⟨_,x',v',r',t',f',lv',hr',jv',h',pair'⟩ := (rl p).mp h
        obtain ⟨rfl,rfl⟩ := Arithmetic.coords H pair pair'
        cases ii x x' _ hr hr'
        cases uniq fl lv lv'
        cases uniq hj jv jv'
        exact h'
    obtain ⟨fg,ag⟩ := (hb g).mp (rj y g hg)
    obtain ⟨fG,aG⟩ := (hb G).mp (rj Y G hG)
    have eq (t) (tm : E t μ) : ∃ v, graphValue E g t v ∧ graphValue E G t v := by
      obtain ⟨p,hp,_⟩ := pairExists E H r t
      have e := (decode T y g t p ft rt ty hg tm hp).trans
        (decode U Y G t p fu ru uy hG tm hp).symm
      obtain ⟨v,hv,h⟩ := ag t tm
      obtain ⟨w,hw,h'⟩ := aG t tm
      rcases (bits v).mp hv with rfl|rfl
      · rcases (bits w).mp hw with rfl|rfl
        · exact ⟨_,h,h'⟩
        · exact ⟨_,e.mpr h',h'⟩
      · exact ⟨_,h,e.mp h⟩
    have eg : g = G := by
      apply graphExt H fg fG
      intro t v
      constructor
      · intro h
        obtain ⟨w,h₁,h₂⟩ := eq t (dom fg h)
        exact uniq fg h₁ h ▸ h₂
      · intro h
        obtain ⟨w,h₁,h₂⟩ := eq t (dom fG h)
        exact uniq fG h₂ h ▸ h₁
    exact ij y Y G (eg ▸ hg) hG
  apply graphExt H ft fu
  intro x y
  constructor
  · intro h
    obtain ⟨Y,hY,_⟩ := fu.1.2 x (dom ft h)
    exact (same x y Y h hY).symm ▸ hY
  · intro h
    obtain ⟨Y,hY,_⟩ := ft.1.2 x (dom fu h)
    exact same x Y y hY h ▸ hY

theorem assignmentSize (H : modelsZF E) (ac : satisfies E choiceAx default)
    (inf : satisfies E (infiniteCardinal (0 : Fin 1)) ![μ])
    (pow : satisfies E (twoPower (0 : Fin 2) 1) ![μ,θ])
    (ha : injectsInto E a μ) (hd : injectsInto E d θ)
    (hs : Sassignments E a d S) : injectsInto E S θ := by
  obtain ⟨im,o,ho,om⟩ := (sizeRealize E ![μ] 0 0).2.2.2.mp inf
  obtain ⟨Q,hq,cq⟩ := infiniteSquare E H ac μ o im ho om
  obtain ⟨P,hp⟩ := power H Q
  let _ := interpret E
  simp only [Core.satisfies,Core.twoPower,Core.cardinalPow,Core.functionSet,Core.ball,Core.bex,
    existClause,univClause,Formula.realize_inf,Formula.realize_iff,Formula.realize_imp,rNum,
    realCard,realGraph,realEval,memReal,initReal,Option.elim] at pow
  obtain ⟨D,⟨u,⟨z,hz,hu⟩,hD⟩,_,B,hB,cb⟩ := pow
  have bits : twoSet E z u D := by
    intro v
    rw [hD,hu,or_iff_right (hz v)]
  have fs : binarySpace E μ D B := hB
  have maps := sizeInjections H cb.2.1
  have sub := matrixBound H ha (injectionTrans H hd maps.2) hs fs bits hq hp
  have enc := encodeSubsets H hp (sizeInjections H cq.2.1).1 fs
    ((bits z).mpr (.inl rfl)) ((bits u).mpr (.inr rfl))
    (fun e => hz z (e ▸ (hu z).mpr (.inr rfl)))
  exact injectionTrans H sub (injectionTrans H enc maps.1)

theorem stagesBound (H : modelsZF E) (ac : satisfies E choiceAx default)
    {δ g : M} (succ : isSuccessorCardinal E μ δ)
    (inf : satisfies E (infiniteCardinal (0 : Fin 1)) ![μ])
    (pow : satisfies E (twoPower (0 : Fin 2) 1) ![μ,θ])
    (hg : graphOn E g δ)
    (each : ∀ x X, graphValue E g x X → injectsInto E X θ) :
    ∃ d, (∀ z, E z d ↔ ∃ i X, graphValue E g i X ∧ E z X) ∧ injectsInto E d θ ∧
      (∀ a T, injectsInto E a μ → Stuple E a d T →
        (∀ i j X Y, E i j → graphValue E g i X → graphValue E g j Y → setIncl E X Y) →
        ∃ i X, graphValue E g i X ∧ Stuple E a X T) := by
  obtain ⟨_,o,ho,om⟩ := (sizeRealize E ![μ] 0 0).2.2.2.mp inf
  obtain ⟨P,hp⟩ := power H μ
  let _ := interpret E
  simp only [Core.satisfies,Core.twoPower,Core.cardinalPow,Core.functionSet,Core.ball,Core.bex,
    existClause,univClause,Formula.realize_inf,Formula.realize_iff,Formula.realize_imp,rNum,
    realCard,realGraph,realEval,memReal,initReal,Option.elim] at pow
  obtain ⟨D,⟨u,⟨z,hz,hu⟩,hD⟩,_,B,hB,cb⟩ := pow
  have ct : isCardOf E B θ := cb
  have fs : binarySpace E μ D B := hB
  have enc := encodeSubsets H hp (inclusionInjection H (show setIncl E μ μ from fun _ h => h))
    fs ((hD z).mpr (.inl ((hu z).mpr (.inr rfl)))) ((hD u).mpr (.inr rfl))
    (fun e => hz z (e ▸ (hu z).mpr (.inr rfl)))
  have big : ¬ injectsInto E θ μ := fun h => (cantorPower E H μ P hp).2.1
    (injectionTrans H enc (injectionTrans H (sizeInjections H ct.2.1).1 h))
  have dt := (ordinalComparison E H δ θ succ.2.1.1 ct.1).2.2.2.1.mpr
    ((successorBounds E H μ δ succ).2.1 θ ct.1 big)
  have ot : setIncl E o θ := fun t ht => dt t (succ.2.1.1.1 μ succ.2.2.1 t (om t ht))
  obtain ⟨d,hd,sz⟩ := boundedUnion E H ac θ o (cardInitial H ct) ho ot δ g hg
    (inclusionInjection H dt) each
  exact ⟨d,hd,sz,fun _ _ ha ht mono =>
    tupleStage H ac succ ho om hg mono (fun z => (hd z).mp) ha ht⟩

/-- Package a model on a bounded ordinal domain. No extra rank premises on
its interpretations, assignments, or satisfaction witnesses are needed. -/
theorem packageModel (H : modelsZF E) (ac : satisfies E choiceAx default)
    (s : α → M) (k : α) (hi : satisfies E (stronglyInaccessible k) s)
    (hh : hierarchy E R (instanceRel E q params)) (hk : instanceRel E q params (s k) K)
    (im : Prefix.image E T a h) (ht : E h K) (hf : E f K) (hp : E p K)
    (sf : setIncl E f F) (sp : setIncl E p P)
    (th : satisfies E (theory (0 : Fin 4) 1 2 3) ![s k,f,p,h])
    (hm : E μ (s k)) (inf : satisfies E (infiniteCardinal (0 : Fin 1)) ![μ])
    (bound : Prefix.bounded E μ f p h) (hθ : E θ (s k))
    (pow : satisfies E (twoPower (0 : Fin 2) 1) ![μ,θ])
    (od : isOrdSet E d) (sd : setIncl E d θ) (model : Prefix.model E f p d c i j)
    (all : ∀ z, E z h → Prefix.holds E z d c i j) :
    Prefix.smallModel E (s k) K F P T a := by
  have rs := rankSizes E H ac s k hi q params R hh
  have incl := ordinalsInLevel H hh hk rs.1
  let _ := interpret E
  simp only [Core.satisfies,Core.stronglyInaccessible,Core.uncountableRegular,
    Formula.realize_inf] at hi
  obtain ⟨ic,_⟩ := (cofinalRealize E s k k).2.2.mp hi.1.1
  obtain ⟨ik,w,hw,sw⟩ := (sizeRealize E s k k).2.2.2.mp ic
  have cl := closedLevel H hh hk (infiniteInitialLimit E H (s k) w ik hw sw)
  have hd := cl.sub (incl θ hθ) sd
  obtain ⟨hc,hI,hJ⟩ := modelMem cl hf hp hd model
  exact ⟨h,f,p,d,c,i,j,μ,θ,im,ht,hf,hp,sf,sp,th,hm,inf,bound,hθ,pow,od,sd,
    hd,hc,hI,hJ,model,fun z hz => ⟨all z hz,checkedOfHolds H cl (cl.trans h ht z hz)
      hd (all z hz)⟩⟩

theorem transportImage (ht : graphOn E T k) (hu : graphOn E U k)
    (im : Prefix.image E T a A) (im' : Prefix.image E U a B)
    (tr : Prefix.transports E f p T F P U) (sat : Sat E f p A) : Sat E F P B := by
  obtain ⟨d,c,i,j,m,all⟩ := sat
  obtain ⟨I,J,M,eq⟩ := tr d c i j m
  refine ⟨d,c,I,J,M,?_⟩
  intro Z hZ
  obtain ⟨x,hx,hXZ⟩ := (im' Z).mp hZ
  obtain ⟨z,hz,_⟩ := ht.1.2 x (dom hu hXZ)
  exact (eq x z Z hz hXZ).mp (all z ((im z).mpr ⟨x,hx,hz⟩))


namespace Hull
open Core.Recursion
open private eqReal two unionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private Arithmetic.embF Arithmetic.Emb Arithmetic.realEmb from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02
open private restrOn from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private higher from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
variable {δ g X Y : M}

/-- Arithmetic parameters for a closure of length δ = μ⁺. -/
structure Scale (E : M → M → Prop) [Nonempty M] (μ θ δ o : M) : Prop where
  inf : satisfies E (Core.infiniteCardinal (0 : Fin 1)) ![μ]
  pow : satisfies E (Core.twoPower (0 : Fin 2) 1) ![μ,θ]
  succ : isSuccessorCardinal E μ δ
  init : isInitial E θ
  omega : Omega.leastInductive E o
  om : setIncl E o μ
  dt : setIncl E δ θ

theorem scaleExists (H : modelsZF E)
    (inf : satisfies E (Core.infiniteCardinal (0 : Fin 1)) ![μ])
    (pow : satisfies E (Core.twoPower (0 : Fin 2) 1) ![μ,θ]) :
    ∃ δ o, Scale E μ θ δ o := by
  obtain ⟨im,o,ho,om⟩ := (sizeRealize E ![μ] 0 0).2.2.2.mp inf
  obtain ⟨δ,succ,_⟩ := hartogsSuccessor E H μ im
  obtain ⟨P,hp⟩ := power H μ
  let _ := interpret E
  have hpw := pow
  simp only [Core.satisfies,Core.twoPower,Core.cardinalPow,Core.functionSet,Core.ball,Core.bex,
    existClause,univClause,Formula.realize_inf,Formula.realize_iff,Formula.realize_imp,rNum,
    realCard,realGraph,realEval,memReal,initReal,Option.elim] at hpw
  obtain ⟨D,⟨u,⟨z,hz,hu⟩,hD⟩,_,B,hB,cb⟩ := hpw
  have ct : isCardOf E B θ := cb
  have fs : binarySpace E μ D B := hB
  have enc := encodeSubsets H hp (inclusionInjection H (show setIncl E μ μ from fun _ h => h))
    fs ((hD z).mpr (.inl ((hu z).mpr (.inr rfl)))) ((hD u).mpr (.inr rfl))
    (fun e => hz z (e ▸ (hu z).mpr (.inr rfl)))
  have big : ¬ injectsInto E θ μ := fun h => (cantorPower E H μ P hp).2.1
    (injectionTrans H enc (injectionTrans H (sizeInjections H ct.2.1).1 h))
  exact ⟨δ,o,inf,pow,succ,cardInitial H ct,ho,om,
    (ordinalComparison E H δ θ succ.2.1.1 ct.1).2.2.2.1.mpr
      ((successorBounds E H μ δ succ).2.1 θ ct.1 big)⟩

theorem Scale.mt (s : Scale E μ θ δ o) : setIncl E μ θ :=
  fun t ht => s.dt t (s.succ.2.1.1.1 μ s.succ.2.2.1 t ht)

theorem Scale.ot (s : Scale E μ θ δ o) : setIncl E o θ :=
  fun t ht => s.mt t (s.om t ht)

def Small (E : M → M → Prop) (θ : M) (P : M → Prop) :=
  ∃ X, (∀ y, E y X ↔ P y) ∧ injectsInto E X θ

theorem Small.bound (H : modelsZF E) {P : M → Prop} (small : Small E θ P)
    (sub : ∀ x, E x X → P x) : injectsInto E X θ := by
  obtain ⟨Y,hY,hy⟩ := small
  exact Hartogs.restrictInjection H (fun x hx => (hY x).mpr (sub x hx)) hy

theorem family (H : modelsZF E) (ac : satisfies E choiceAx default)
    (s : Scale E μ θ δ o) (hi : injectsInto E i θ)
    (R : M → M → Prop) {m : ℕ} (φ : Rel m) (u : Fin m → M)
    (spec : ∀ x Y, instanceRel E φ u x Y ↔ ∀ y, E y Y ↔ R x y)
    (each : ∀ x, E x i → Small E θ (R x)) :
    Small E θ (fun y => ∃ x, E x i ∧ R x y) := by
  have total (x) (hx : E x i) : ∃! Y, instanceRel E φ u x Y := by
    obtain ⟨Y,hY,_⟩ := each x hx
    exact ⟨Y,(spec x Y).mpr hY,fun Z hZ =>
      extSet H fun y => ((spec x Z).mp hZ y).trans (hY y).symm⟩
  obtain ⟨g,⟨hg,vals⟩,_⟩ := exactGraph E H φ u i total
  simp only [spec] at vals
  obtain ⟨X,hX,sz⟩ := boundedUnion E H ac θ o s.init s.omega s.ot i g hg hi (by
    intro x Y h
    obtain ⟨hx,hY⟩ := (vals x Y).mp h
    exact (each x hx).bound H fun y hy => (hY y).mp hy)
  refine ⟨X,fun y => (hX y).trans ?_,sz⟩
  constructor
  · rintro ⟨x,Y,h,hy⟩
    obtain ⟨hx,hY⟩ := (vals x Y).mp h
    exact ⟨x,hx,(hY y).mp hy⟩
  · rintro ⟨x,hx,hy⟩
    obtain ⟨Y,h,_⟩ := hg.1.2 x hx
    exact ⟨x,Y,h,((vals x Y).mp h).2 y |>.mpr hy⟩

theorem pairSize (H : modelsZF E) (s : Scale E μ θ δ o)
    (h : twoSet E x y X) : injectsInto E X θ := by
  obtain ⟨z,hz,empty⟩ := s.omega.1.1
  obtain ⟨u,hu,next⟩ := s.omega.1.2 z hz
  have ne : u ≠ z := fun e => empty z (e ▸ (next z).mpr (.inr rfl))
  let R (t v : M) := (t = x ∧ v = z) ∨ (t ≠ x ∧ v = u)
  let φ : Rel 3 :=
    (Core.eq w1 (some (some 0)) ⊓ Core.eq w0 (some (some 1))) ⊔
    ((Core.eq w1 (some (some 0))).not ⊓ Core.eq w0 (some (some 2)))
  refine (buildInjection H X θ R φ ![x,z,u] ?_ ?_ ?_ ?_).1
  · intro t v
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,φ,Formula.realize_sup,Formula.realize_inf,
      Formula.realize_not,eqReal,Option.elim,R,ne_eq]
    rfl
  · intro t _
    by_cases ht : t = x <;> simp [R,ht]
  · rintro t v _ (⟨_,rfl⟩|⟨_,rfl⟩)
    · exact s.ot _ hz
    · exact s.ot _ hu
  · intro a b t ha hb ra rb
    rcases ra with ⟨rfl,rfl⟩|⟨na,rfl⟩ <;> rcases rb with ⟨e,e'⟩|⟨nb,e'⟩
    · exact e.symm
    · exact (ne e'.symm).elim
    · exact (ne e').elim
    · exact ((h a).mp ha |>.resolve_left na).trans (((h b).mp hb).resolve_left nb).symm

theorem smallOr (H : modelsZF E) (ac : satisfies E choiceAx default)
    (s : Scale E μ θ δ o) {P Q : M → Prop} (hp : Small E θ P) (hq : Small E θ Q) :
    Small E θ (fun y => P y ∨ Q y) := by
  obtain ⟨X,hX,sx⟩ := hp
  obtain ⟨Y,hY,sy⟩ := hq
  obtain ⟨I,hI⟩ := two H X Y
  have h := family H ac s (pairSize H s hI) (fun a t => E t a)
    (m := 1) (univ ((Core.mem w0 w1).iff (Core.mem w0 w2))) (fun _ => X) (by
      intro x y
      let _ := interpret E
      simp only [instanceRel,Core.satisfies,univClause,Formula.realize_iff,memReal,Option.elim])
    (by
      intro x hx
      rcases (hI x).mp hx with rfl|rfl
      · exact ⟨_,fun _ => Iff.rfl,sx⟩
      · exact ⟨_,fun _ => Iff.rfl,sy⟩)
  obtain ⟨U,hU,sz⟩ := h
  refine ⟨U,fun z => (hU z).trans ?_,sz⟩
  constructor
  · rintro ⟨x,hx,hz⟩
    rcases (hI x).mp hx with rfl|rfl
    · exact .inl ((hX z).mp hz)
    · exact .inr ((hY z).mp hz)
  · rintro (h|h)
    · exact ⟨X,(hI X).mpr (.inl rfl),(hX z).mpr h⟩
    · exact ⟨Y,(hI Y).mpr (.inr rfl),(hY z).mpr h⟩

/-- The entire family of tuples, allowing any of the index sets in A. -/
def TupleIn (E : M → M → Prop) (A X T : M) := ∃ v, E v A ∧ Stuple E v X T

def tupleInForm (A X T : α) : Form α :=
  Core.bex A (Core.Inf.tuple w0 (some X) (some T))

theorem rTupleIn (A X T : α) (v : α → M) :
    @Formula.Realize L M (interpret E) α (tupleInForm A X T) v ↔
    TupleIn E (v A) (v X) (v T) := by
  let _ := interpret E
  simp only [TupleIn,tupleInForm,Core.bex,existClause,Formula.realize_inf,memReal,rtuple,Option.elim]

theorem allTuples (H : modelsZF E) (ac : satisfies E choiceAx default)
    (s : Scale E μ θ δ o) (tr : Core.transSet E A) (size : injectsInto E A μ)
    (hx : injectsInto E X θ) : Small E θ (TupleIn E A X) := by
  refine family H ac s (injectionTrans H size (inclusionInjection H s.mt))
    (fun v t => Stuple E v X t) (m := 1) (assignments w1 (some (some 0)) w0)
    (fun _ => X) ?_ ?_
  · intro v Y
    exact rassignments _ _ _ _
  · intro v hv
    obtain ⟨B,hB,_⟩ := tuples H v X
    exact ⟨B,hB,assignmentSize H ac s.inf s.pow (Hartogs.restrictInjection H (tr v hv) size) hx hB⟩

/-- W is a possibly multivalued graph from tuples to elements of d. -/
def Extend (E : M → M → Prop) (A d c W X y : M) :=
  E y d ∧ (y = c ∨ E y X ∨ ∃ T, TupleIn E A X T ∧ graphValue E W T y)

def extendForm (A d c W X y : α) : Form α :=
  Core.mem y d ⊓ (Core.eq y c ⊔ (Core.mem y X ⊔
    exist (tupleInForm (some A) (some X) w0 ⊓ Core.eval (some W) w0 (some y))))

theorem rExtend (A d c W X y : α) (v : α → M) :
    @Formula.Realize L M (interpret E) α (extendForm A d c W X y) v ↔
    Extend E (v A) (v d) (v c) (v W) (v X) (v y) := by
  let _ := interpret E
  simp only [extendForm,Extend,Formula.realize_inf,Formula.realize_sup,existClause,
    memReal,eqReal,rTupleIn,realEval,Option.elim]

theorem extendExists (H : modelsZF E) (A d c W X : M) :
    ∃! Y, ∀ y, E y Y ↔ Extend E A d c W X y := by
  obtain ⟨Y,hY⟩ := cut H d (Extend E A d c W X)
    (extendForm (some 0) (some 1) (some 2) (some 3) (some 4) w0)
    ![A,d,c,W,X] (by
      intro y
      simp only [Core.satisfies,rExtend]
      rfl)
  have val (y) : E y Y ↔ Extend E A d c W X y :=
    (hY y).trans ⟨And.right,fun h => ⟨h.1,h⟩⟩
  exact ⟨Y,val,fun Z hz => extSet H fun y => (hz y).trans (val y).symm⟩

theorem extendBound (H : modelsZF E) (ac : satisfies E choiceAx default)
    (s : Scale E μ θ δ o) (tr : Core.transSet E A) (size : injectsInto E A μ)
    (fibers : ∀ T, TupleIn E A d T → Small E θ (fun y => graphValue E W T y))
    (sub : setIncl E X d) (hx : injectsInto E X θ)
    (hy : ∀ y, E y Y ↔ Extend E A d c W X y) : injectsInto E Y θ := by
  obtain ⟨B,hB,sB⟩ := allTuples H ac s tr size hx
  have step := family H ac s sB (graphValue E W) (m := 1)
    (univ ((Core.mem w0 w1).iff (Core.eval (some (some (some 0))) w2 w0)))
    (fun _ => W) (by
      intro x y
      let _ := interpret E
      simp only [instanceRel,Core.satisfies,univClause,Formula.realize_iff,memReal,realEval,Option.elim])
    (by
      intro T ht
      obtain ⟨v,hv,ft,into⟩ := (hB T).mp ht
      exact fibers T ⟨v,hv,ft,fun x y h => sub y (into x y h)⟩)
  obtain ⟨C,hC⟩ := two H c c
  have singleton : Small E θ (fun y => y = c) :=
    ⟨C,fun y => (hC y).trans (by simp),pairSize H s hC⟩
  have orig : Small E θ (fun y => E y X) := ⟨X,fun _ => Iff.rfl,hx⟩
  apply (smallOr H ac s singleton (smallOr H ac s orig step)).bound H
  intro y h
  rcases ((hy y).mp h).2 with e|e|⟨T,hT,w⟩
  · exact .inl e
  · exact .inr (.inl e)
  · exact .inr (.inr ⟨T,(hB T).mpr hT,w⟩)

def stepRule : Rule 4 :=
  exist (joinFamily w3 w2 w0 ⊓ univ ((Core.mem w0 w2).iff
    (extendForm (up5 0) (up5 1) (up5 2) (up5 3) w1 w0)))

theorem stepIff (A d c W x g Y : M) :
    ruleValue E stepRule ![A,d,c,W] x g Y ↔
    ∃ X, SjoinFamily E x g X ∧ ∀ y, E y Y ↔ Extend E A d c W X y := by
  let _ := interpret E
  simp only [ruleValue,stepRule,Core.satisfies,existClause,Formula.realize_inf,rjoinFamily,
    univClause,Formula.realize_iff,memReal,rExtend,Option.elim]
  rfl

theorem stepTotal (H : modelsZF E) (A d c W : M) :
    total E stepRule ![A,d,c,W] := by
  intro x _ g hg
  obtain ⟨r,hr,_⟩ := existsRange E H g
  obtain ⟨X,hX⟩ := unionSet H r
  have join : SjoinFamily E x g X := by
    refine ⟨hg,fun y => (hX y).trans ?_⟩
    constructor
    · rintro ⟨Z,hZ,hy⟩
      obtain ⟨t,ht⟩ := (hr Z).mp hZ
      exact ⟨t,Z,ht,hy⟩
    · rintro ⟨t,Z,ht,hy⟩
      exact ⟨Z,(hr Z).mpr ⟨t,ht⟩,hy⟩
  obtain ⟨Y,hY,un⟩ := extendExists H A d c W X
  refine ⟨Y,(stepIff _ _ _ _ _ _ _).mpr ⟨X,join,hY⟩,?_⟩
  intro Z hz
  obtain ⟨U,hU,hZ⟩ := (stepIff _ _ _ _ _ _ _).mp hz
  have e : U = X := extSet H fun y => (hU.2 y).trans (join.2 y).symm
  exact un Z (e ▸ hZ)

def Chain (E : M → M → Prop) (A d c W δ g : M) :=
  onSegment E stepRule ![A,d,c,W] δ g

theorem Chain.stage (h : Chain E A d c W δ g) (hy : graphValue E g x Y) :
    ∃ f X, isRestriction E g x f ∧ SjoinFamily E x f X ∧
      ∀ y, E y Y ↔ Extend E A d c W X y := by
  obtain ⟨f,hf,Z,hz,rule⟩ := h.2 x (dom h.1 hy)
  cases uniq h.1 hy hz
  obtain ⟨X,hX,hY⟩ := (stepIff _ _ _ _ _ _ _).mp rule
  exact ⟨f,X,hf,hX,hY⟩

theorem Chain.inside (h : Chain E A d c W δ g) (hy : graphValue E g x Y) :
    setIncl E Y d := by
  obtain ⟨_,_,_,_,hy'⟩ := h.stage hy
  exact fun y e => ((hy' y).mp e).1

theorem Chain.increasing (H : modelsZF E) (h : Chain E A d c W δ g)
    (hij : E i j) (hi : graphValue E g i X) (hj : graphValue E g j Y) :
    setIncl E X Y := by
  obtain ⟨f,U,hf,hU,hY⟩ := h.stage hj
  intro z hz
  exact (hY z).mpr ⟨h.inside hi z hz,.inr (.inl ((hU.2 z).mpr
    ⟨i,X,(restrictedValue H hf i X).mpr ⟨hij,hi⟩,hz⟩))⟩

theorem Chain.small (H : modelsZF E) (ac : satisfies E choiceAx default)
    (s : Scale E μ θ δ o) (tr : Core.transSet E A) (size : injectsInto E A μ)
    (fibers : ∀ T, TupleIn E A d T → Small E θ (fun y => graphValue E W T y))
    (h : Chain E A d c W δ g) : ∀ x Y, graphValue E g x Y → injectsInto E Y θ := by
  let bad (x : M) := ∃ Y, graphValue E g x Y ∧ ¬ injectsInto E Y θ
  let φ : Form (Option (Fin 2)) :=
    exist (Core.eval (some (some 0)) w1 w0 ⊓
      (exist (Arithmetic.embF w1 (some (some (some 1))) w0)).not)
  obtain ⟨D,hD⟩ := cut H δ bad φ ![g,θ] (by
    intro x
    let _ := interpret E
    simp only [bad,φ,Core.satisfies,existClause,Formula.realize_inf,Formula.realize_not,
      realEval,Arithmetic.realEmb,Option.elim]
    rfl)
  intro x Y hy
  by_contra no
  obtain ⟨i,hi,minimal⟩ := s.succ.2.1.1.2.1 D (fun t ht => ((hD t).mp ht).1)
    ⟨x,(hD x).mpr ⟨dom h.1 hy,Y,hy,no⟩⟩
  obtain ⟨id',Z,hz,large⟩ := (hD i).mp hi
  obtain ⟨f,U,hf,hU,hZ⟩ := h.stage hz
  have le : setIncl E i θ := fun j hj => s.dt j (s.succ.2.1.1.1 i id' j hj)
  obtain ⟨B,hB,sB⟩ := boundedUnion E H ac θ o s.init s.omega s.ot i f hU.1
    (inclusionInjection H le) (by
      intro j V hj
      obtain ⟨ji,jv⟩ := (restrictedValue H hf j V).mp hj
      by_contra fail
      exact minimal j ((hD j).mpr ⟨dom h.1 jv,V,jv,fail⟩) ji)
  have e : B = U := extSet H fun y => (hB y).trans (hU.2 y).symm
  apply large
  refine extendBound H ac s tr size fibers ?_ (e ▸ sB : injectsInto E U θ) hZ
  intro z hzu
  obtain ⟨j,V,hj,hv⟩ := (hU.2 z).mp hzu
  exact h.inside ((restrictedValue H hf j V).mp hj).2 z hv

/-- The multivalued relation may include all coordinates of simultaneous
witnesses. At each step all earlier stages are united before applying it. -/
theorem closure (H : modelsZF E) (ac : satisfies E choiceAx default)
    (s : Scale E μ θ δ o) (tr : Core.transSet E A) (size : injectsInto E A μ)
    (hc : E c d)
    (fibers : ∀ T, TupleIn E A d T → Small E θ (fun y => graphValue E W T y)) :
    ∃ X, setIncl E X d ∧ E c X ∧ injectsInto E X θ ∧
      ∀ T, TupleIn E A X T → ∀ y, E y d → graphValue E W T y → E y X := by
  obtain ⟨_,recursion⟩ := transfiniteRecursion.{w} stepRule
  obtain ⟨g,hg,_⟩ := (recursion E H ![A,d,c,W] (stepTotal H A d c W)).2.1 δ s.succ.2.1.1
  have chain : Chain E A d c W δ g := hg
  obtain ⟨X,hX,sX,capture⟩ := stagesBound H ac s.succ s.inf s.pow hg.1
    (chain.small H ac s tr size fibers)
  refine ⟨X,?_,?_,sX,?_⟩
  · intro z hz
    obtain ⟨i,Y,hY,hy⟩ := (hX z).mp hz
    exact chain.inside hY z hy
  · obtain ⟨Y,hY,_⟩ := hg.1.1.2 μ s.succ.2.2.1
    obtain ⟨_,_,_,_,e⟩ := chain.stage hY
    exact (hX c).mpr ⟨μ,Y,hY,(e c).mpr ⟨hc,.inl rfl⟩⟩
  · rintro T ⟨v,hv,ht⟩ y hy wy
    obtain ⟨i,Y,hY,ty⟩ := capture v T (Hartogs.restrictInjection H (tr v hv) size) ht
      (fun _ _ _ _ => Chain.increasing H chain)
    have od : setIncl E o δ :=
      fun z hz => s.succ.2.1.1.1 μ s.succ.2.2.1 z (s.om z hz)
    have lim := infiniteInitialLimit E H δ o s.succ.2.1 s.omega od
    obtain ⟨j,hj,ij⟩ := higher s.succ.2.1.1 lim (dom hg.1 hY)
    obtain ⟨Z,hZ,_⟩ := hg.1.1.2 j hj
    obtain ⟨f,U,hf,hU,e⟩ := chain.stage hZ
    have sub : setIncl E Y U := fun z hz => (hU.2 z).mpr
      ⟨i,Y,(restrictedValue H hf i Y).mpr ⟨ij,hY⟩,hz⟩
    exact (hX y).mpr ⟨j,Z,hZ,(e y).mpr ⟨hy,.inr (.inr
      ⟨T,⟨v,hv,ty.1,fun t z h => sub z (ty.2 t z h)⟩,wy⟩)⟩⟩

open private Arithmetic.uniform from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02

/-- Separation on a product, with the graph membership equivalence available
even when the relation is multivalued. -/
theorem relationSet (H : modelsZF E) (a b : M) (R : M → M → Prop)
    {m : ℕ} (φ : Rel m) (u : Fin m → M)
    (spec : ∀ x y, instanceRel E φ u x y ↔ R x y) :
    ∃ W, ∀ x y, graphValue E W x y ↔ E x a ∧ E y b ∧ R x y := by
  obtain ⟨p,hp,_⟩ := existsProduct E H a b
  let r : Option (Option (Fin m)) → Option (Option (Option (Fin m))) :=
    fun i => i.elim w0 (fun j => j.elim w1 (fun l => some (some (some l))))
  let G : Form (Option (Fin m)) := exist (exist
    (Core.pair w1 w0 w2 ⊓ Formula.relabel r φ))
  obtain ⟨W,hW⟩ := cut H p (fun t => ∃ x y, kuratowski E x y t ∧ R x y) G u (by
    intro t
    let _ := interpret E
    simp only [G,Core.satisfies,existClause,Formula.realize_inf,Hartogs.rp,
      Formula.realize_relabel]
    refine exists_congr fun x => exists_congr fun y => and_congr_right' ?_
    rw [← spec]
    unfold instanceRel Core.satisfies
    apply iff_of_eq
    congr 1
    funext i
    rcases i with _|(_|l) <;> rfl)
  refine ⟨W,?_⟩
  intro x y
  constructor
  · rintro ⟨t,ht,pair⟩
    obtain ⟨hp',x',y',p',rel⟩ := (hW t).mp ht
    obtain ⟨X,hx,Y,hy,p''⟩ := (hp t).mp hp'
    obtain ⟨rfl,rfl⟩ := Arithmetic.coords H pair p'
    obtain ⟨rfl,rfl⟩ := Arithmetic.coords H pair p''
    exact ⟨hx,hy,rel⟩
  · rintro ⟨hx,hy,h⟩
    obtain ⟨t,ht,_⟩ := pairExists E H x y
    exact ⟨t,(hW t).mpr ⟨(hp t).mpr ⟨x,hx,y,hy,ht⟩,x,y,ht,h⟩,ht⟩

theorem tupleUniverse (H : modelsZF E) (tr : Core.transSet E A) (d : M) :
    ∃ B, ∀ T, E T B ↔ TupleIn E A d T := by
  obtain ⟨p,hp,_⟩ := existsProduct E H A d
  obtain ⟨P,hP⟩ := power H p
  obtain ⟨B,hB⟩ := cut H P (TupleIn E A d) (tupleInForm (some 0) (some 1) w0) ![A,d]
    (by intro T; simp only [Core.satisfies,rTupleIn]; rfl)
  refine ⟨B,fun T => (hB T).trans ⟨And.right,fun h => ⟨?_,h⟩⟩⟩
  obtain ⟨v,hv,ft,into⟩ := h
  apply (hP T).mpr
  intro z hz
  obtain ⟨x,hx,y,hy⟩ := ft.2 z hz
  exact (hp z).mpr ⟨x,tr v hv x hx,y,into x y ⟨z,hz,hy⟩,hy⟩

def output (E : M → M → Prop) (f T j y : M) :=
  ∃ p Y, kuratowski E T j p ∧ graphValue E f p Y ∧ E y Y

def outputForm (f T j y : α) :=
  exist (exist (Core.pair (some (some T)) (some (some j)) w1 ⊓
    Core.eval (some (some f)) w1 w0 ⊓ Core.mem (some (some y)) w0))

theorem rOutput (f T j y : α) (v : α → M) :
    @Formula.Realize L M (interpret E) α (outputForm f T j y) v ↔
    output E (v f) (v T) (v j) (v y) := by
  let _ := interpret E
  simp only [outputForm,output,existClause,Formula.realize_inf,Hartogs.rp,
    realEval,memReal,Option.elim,and_assoc]

theorem outputBound (H : modelsZF E) (ac : satisfies E choiceAx default)
    (s : Scale E μ θ δ o) (hi : injectsInto E i θ)
    (hp : isProduct E B i P) (hf : graphOn E f P)
    (each : ∀ x Y, graphValue E f x Y → injectsInto E Y θ) (ht : E T B) :
    Small E θ (fun y => ∃ j, E j i ∧ output E f T j y) := by
  refine family H ac s hi (output E f T) (m := 2)
    (univ ((Core.mem w0 w1).iff
      (outputForm (some (some (some 0))) (some (some (some 1))) w2 w0))) ![f,T] ?_ ?_
  · intro j Y
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,univClause,Formula.realize_iff,memReal,rOutput,Option.elim]
    rfl
  · intro j hj
    obtain ⟨p,hp',_⟩ := pairExists E H T j
    obtain ⟨Y,hy,_⟩ := hf.1.2 p ((hp p).mpr ⟨T,ht,j,hj,hp'⟩)
    refine ⟨Y,fun y => ⟨fun h => ⟨p,Y,hp',hy,h⟩,?_⟩,each p Y hy⟩
    rintro ⟨q,Z,hq,hz,h⟩
    cases Arithmetic.peq H hp' hq
    cases uniq hf hy hz
    exact h

/-- One internal selection over all pairs (tuple, request). Each selected set
can contain every coordinate of a block witness. -/
theorem skolem (H : modelsZF E) (ac : satisfies E choiceAx default)
    (s : Scale E μ θ δ o) (tr : Core.transSet E A) (size : injectsInto E A μ)
    (hc : E c d) (hi : injectsInto E i θ)
    (R : M → M → Prop) {m : ℕ} (φ : Rel m) (u : Fin m → M)
    (spec : ∀ p Y, instanceRel E φ u p Y ↔ R p Y)
    (ex : ∀ T j p, TupleIn E A d T → E j i → kuratowski E T j p →
      ∃ Y, setIncl E Y d ∧ injectsInto E Y θ ∧ R p Y) :
    ∃ X, setIncl E X d ∧ E c X ∧ injectsInto E X θ ∧
      ∀ T j p, TupleIn E A X T → E j i → kuratowski E T j p →
        ∃ Y, setIncl E Y X ∧ R p Y := by
  obtain ⟨B,hB⟩ := tupleUniverse H tr d
  obtain ⟨P,hP,_⟩ := existsProduct E H B i
  obtain ⟨D,hD⟩ := power H d
  obtain ⟨C,hC⟩ := cut H D (fun Y => injectsInto E Y θ)
    (exist (Arithmetic.embF w1 (some (some 0)) w0)) (fun _ : Fin 1 => θ) (by
      intro Y
      let _ := interpret E
      simp only [Core.satisfies,existClause,Arithmetic.realEmb,Option.elim]
      rfl)
  obtain ⟨f,hf,select⟩ := Arithmetic.uniform H ac P C R φ u spec (by
    intro p hp
    obtain ⟨T,ht,j,hj,pair⟩ := (hP p).mp hp
    obtain ⟨Y,yd,sy,rel⟩ := ex T j p ((hB T).mp ht) hj pair
    exact ⟨Y,(hC Y).mpr ⟨(hD Y).mpr yd,sy⟩,rel⟩)
  have chosen (p Y) (h : graphValue E f p Y) :
      setIncl E Y d ∧ injectsInto E Y θ ∧ R p Y := by
    obtain ⟨hy,rel⟩ := select p Y h
    obtain ⟨yd,sy⟩ := (hC Y).mp hy
    exact ⟨(hD Y).mp yd,sy,rel⟩
  obtain ⟨W,hW⟩ := relationSet H B d (fun T y => ∃ j, E j i ∧ output E f T j y)
    (m := 2) (Core.bex (some (some 0)) (outputForm (some (some (some 1))) w2 w0 w1))
    ![i,f] (by
      intro T y
      let _ := interpret E
      simp only [instanceRel,Core.satisfies,Core.bex,existClause,Formula.realize_inf,
        memReal,rOutput,Option.elim]
      rfl)
  have fibers (T) (ht : TupleIn E A d T) : Small E θ (fun y => graphValue E W T y) := by
    have tb := (hB T).mpr ht
    obtain ⟨Y,hY,sy⟩ := outputBound H ac s hi hP hf (fun p Z h => (chosen p Z h).2.1) tb
    refine ⟨Y,fun y => (hY y).trans ⟨fun h => (hW T y).mpr ⟨tb,?_,h⟩,
      fun h => ((hW T y).mp h).2.2⟩,sy⟩
    obtain ⟨_,_,p,Z,_,hz,hy⟩ := h
    exact (chosen p Z hz).1 y hy
  obtain ⟨X,xd,cx,sx,closed⟩ := closure H ac s tr size hc fibers
  refine ⟨X,xd,cx,sx,?_⟩
  intro T j p ht hj pair
  have tb : E T B := by
    obtain ⟨v,hv,ft,into⟩ := ht
    exact (hB T).mpr ⟨v,hv,ft,fun x y h => xd y (into x y h)⟩
  obtain ⟨Y,hy,_⟩ := hf.1.2 p ((hP p).mpr ⟨T,tb,j,hj,pair⟩)
  obtain ⟨yd,_,rel⟩ := chosen p Y hy
  exact ⟨Y,fun y h => closed T ht y (yd y h)
    ((hW T y).mpr ⟨tb,yd y h,j,hj,p,Y,pair,hy,h⟩),rel⟩

/-- The three requests for assignments. At a universal block we need a
counterexample when the block is false. At the root we retain a satisfying
assignment so no free-variable irrelevance lemma is needed. -/
inductive Test where
  | root
  | positive
  | negative

def childTrue (E : M → M → Prop) (a r G x w : M) :=
  ∃ u, E u a ∧ graphValue E r u x ∧ SholdsAt E G u w

def childForm (a r G x w : α) : Form α :=
  Core.bex a (Core.eval (some r) w0 (some x) ⊓ holdsAt (some G) w0 (some w))

theorem rChild (a r G x w : α) (v : α → M) :
    @Formula.Realize L M (interpret E) α (childForm a r G x w) v ↔
    childTrue E (v a) (v r) (v G) (v x) (v w) := by
  let _ := interpret E
  simp only [childForm,childTrue,Core.bex,existClause,Formula.realize_inf,
    memReal,realEval,rholdsAt,Option.elim]

def passes (E : M → M → Prop) (a r t n G x T w : M) : Test → Prop
  | .root => SholdsAt E G t w
  | .positive => Svariant E n x T w ∧ childTrue E a r G x w
  | .negative => Svariant E n x T w ∧ ¬ childTrue E a r G x w

def passesForm (a r t n G x T w : α) : Test → Form α
  | .root => holdsAt G t w
  | .positive => variant n x T w ⊓ childForm a r G x w
  | .negative => variant n x T w ⊓ (childForm a r G x w).not

theorem rPasses (a r t n G x T w : α) (mode : Test) (v : α → M) :
    @Formula.Realize L M (interpret E) α (passesForm a r t n G x T w mode) v ↔
    passes E (v a) (v r) (v t) (v n) (v G) (v x) (v T) (v w) mode := by
  let _ := interpret E
  cases mode <;> simp only [passesForm,passes,Formula.realize_inf,Formula.realize_not,
    rvariant,rChild,rholdsAt]

def possible (E : M → M → Prop) (d c i j z x T Y : M) (mode : Test) :=
  ∃ a r t v o l n b e G w, TreeCode E z a r t v o l n b e ∧
    Sevaluation E a r o l n v d c i j G ∧
    Stuple E v Y w ∧ passes E a r t n G x T w mode

local notation "w5" => up5 none
local notation "w6" => up5 (some none)
local notation "w7" => up5 (some (some none))
local notation "w8" => up5 (some (some (some none)))
local notation "w9" => up5 (some (some (some (some none))))
local notation "w10" => up5 (up5 none)
local notation "up11" x:max => some (up5 (up5 x))

def possibleForm (d c i j z x T Y : α) (mode : Test) : Form α :=
  exist (exist (exist (exist (exist (exist (exist (exist (exist (exist (exist
    (codeTree w10 w9 w8 w7 w6 w5 w4 w3 w2 (up11 z) ⊓
      evaluation w10 w9 w6 w5 w4 w7 (up11 d) (up11 c) (up11 i) (up11 j) w1 ⊓
      Core.Inf.tuple w7 (up11 Y) w0 ⊓ passesForm w10 w9 w8 w4 w1 (up11 x) (up11 T) w0 mode)))))))))))

theorem rPossible (d c i j z x T Y : α) (mode : Test) (v : α → M) :
    @Formula.Realize L M (interpret E) α (possibleForm d c i j z x T Y mode) v ↔
    possible E (v d) (v c) (v i) (v j) (v z) (v x) (v T) (v Y) mode := by
  let _ := interpret E
  simp only [possibleForm,possible,existClause,Formula.realize_inf,rTree,revaluation,
    rtuple,rPasses,Option.elim,and_assoc]

def request (E : M → M → Prop) (d c i j z x T Y : M) (mode : Test) :=
  possible E d c i j z x T d mode → possible E d c i j z x T Y mode

def requestForm (d c i j z x T Y : α) (mode : Test) : Form α :=
  (possibleForm d c i j z x T d mode).imp (possibleForm d c i j z x T Y mode)

theorem rRequest (d c i j z x T Y : α) (mode : Test) (v : α → M) :
    @Formula.Realize L M (interpret E) α (requestForm d c i j z x T Y mode) v ↔
    request E (v d) (v c) (v i) (v j) (v z) (v x) (v T) (v Y) mode := by
  let _ := interpret E
  simp only [requestForm,request,Formula.realize_imp,rPossible]

def tasks (E : M → M → Prop) (d c i j p Y : M) :=
  ∃ T u z x, kuratowski E T u p ∧ kuratowski E z x u ∧
    ((∃ y, E y d ∧ Soperation E i c x T y) → ∃ y, E y Y ∧ Soperation E i c x T y) ∧
    request E d c i j z x T Y .root ∧ request E d c i j z x T Y .positive ∧
    request E d c i j z x T Y .negative

local notation "up6" x:max => some (up5 x)

def tasksForm : Rel 4 :=
  exist (exist (exist (exist
    (Core.pair w3 w2 w5 ⊓ Core.pair w1 w0 w2 ⊓
      ((Core.bex (up6 0) (operation (some (up6 2)) (some (up6 1)) w1 w4 w0)).imp
       (Core.bex w4 (operation (some (up6 2)) (some (up6 1)) w1 w4 w0))) ⊓
      requestForm (up6 0) (up6 1) (up6 2) (up6 3) w1 w0 w3 w4 .root ⊓
      requestForm (up6 0) (up6 1) (up6 2) (up6 3) w1 w0 w3 w4 .positive ⊓
      requestForm (up6 0) (up6 1) (up6 2) (up6 3) w1 w0 w3 w4 .negative))))

theorem rTasks (d c i j p Y : M) :
    instanceRel E tasksForm ![d,c,i,j] p Y ↔ tasks E d c i j p Y := by
  let _ := interpret E
  simp only [instanceRel,Core.satisfies,tasksForm,tasks,Core.bex,existClause,Formula.realize_inf,
    Formula.realize_imp,Hartogs.rp,memReal,roperation,rRequest,Option.elim,and_assoc]
  rfl

theorem rangeSmall (H : modelsZF E) (ac : satisfies E choiceAx default)
    (s : Scale E μ θ δ o) (sv : injectsInto E v θ) (hf : graphOn E f v) :
    Small E θ (fun y => ∃ x, E x v ∧ graphValue E f x y) := by
  refine family H ac s sv (graphValue E f) (m := 1)
    (univ ((Core.mem w0 w1).iff (Core.eval (some (some (some 0))) w2 w0))) (fun _ => f) ?_ ?_
  · intro x Y
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,univClause,Formula.realize_iff,memReal,realEval,Option.elim]
  · intro x hx
    obtain ⟨y,hy,_⟩ := hf.1.2 x hx
    obtain ⟨P,hP⟩ := two H y y
    refine ⟨P,fun t => (hP t).trans ?_,pairSize H s hP⟩
    exact ⟨fun e => e.elim (fun e => e.symm ▸ hy) (fun e => e.symm ▸ hy),
      fun h => .inl (uniq hf h hy)⟩

def CanMeet (E : M → M → Prop) (d θ : M) (P : M → Prop) :=
  ∃ Y, setIncl E Y d ∧ injectsInto E Y θ ∧ ∀ Z, setIncl E Y Z → P Z

theorem combine (H : modelsZF E) (ac : satisfies E choiceAx default)
    (s : Scale E μ θ δ o) {P Q : M → Prop}
    (p : CanMeet E d θ P) (q : CanMeet E d θ Q) :
    CanMeet E d θ (fun Z => P Z ∧ Q Z) := by
  obtain ⟨X,xd,sx,hx⟩ := p
  obtain ⟨Y,yd,sy,hy⟩ := q
  obtain ⟨U,hU,su⟩ := smallOr H ac s (P := fun z => E z X) (Q := fun z => E z Y)
    ⟨X,fun _ => Iff.rfl,sx⟩ ⟨Y,fun _ => Iff.rfl,sy⟩
  exact ⟨U,fun z hz => ((hU z).mp hz).elim (xd z) (yd z),su,fun Z sub =>
    ⟨hx Z (fun t ht => sub t ((hU t).mpr (.inl ht))),
      hy Z (fun t ht => sub t ((hU t).mpr (.inr ht)))⟩⟩

theorem meetSingle (H : modelsZF E) (s : Scale E μ θ δ o)
    (hc : E c d) {P : M → Prop} (h : ∀ Z, E c Z → P Z) : CanMeet E d θ P := by
  obtain ⟨C,hC⟩ := two H c c
  refine ⟨C,?_,pairSize H s hC,fun Z sub => h Z (sub c ((hC c).mpr (.inl rfl)))⟩
  intro x hx
  rw [((hC x).mp hx).elim id id]
  exact hc

omit [Nonempty M] in
theorem treeSets (tr : Core.transSet E A) (hz : E z A)
    (tree : TreeCode E z a r t v o l n b e) : E a A ∧ E v A := by
  obtain ⟨_,p₁,_,p₂,_,p₃,_,p₄,_⟩ := tree
  obtain ⟨aa,za⟩ := parts tr hz p₁
  exact ⟨aa,(parts tr (parts tr (parts tr za p₂).2 p₃).2 p₄).1⟩

theorem meetRequest (H : modelsZF E) (ac : satisfies E choiceAx default)
    (s : Scale E μ θ δ o) (tr : Core.transSet E A) (size : injectsInto E A μ)
    (hc : E c d) (hz : E z A) (i j x T : M) (mode : Test) :
    CanMeet E d θ (fun Y => request E d c i j z x T Y mode) := by
  by_cases h : possible E d c i j z x T d mode
  · obtain ⟨a,r,t,v,O,l,n,b,e,G,w,tree,ev,⟨fw,into⟩,pass⟩ := h
    have sv := Hartogs.restrictInjection H (tr v (treeSets tr hz tree).2) size
    obtain ⟨Y,hY,sy⟩ := rangeSmall H ac s (injectionTrans H sv (inclusionInjection H s.mt)) fw
    refine ⟨Y,?_,sy,fun Z sub _ =>
      ⟨a,r,t,v,O,l,n,b,e,G,w,tree,ev,⟨fw,?_⟩,pass⟩⟩
    · intro y hy
      obtain ⟨u,_,hu⟩ := (hY y).mp hy
      exact into u y hu
    · intro u y hu
      exact sub y ((hY y).mpr ⟨u,dom fw hu,hu⟩)
  · exact meetSingle H s hc fun _ _ no => (h no).elim

theorem meetTasks (H : modelsZF E) (ac : satisfies E choiceAx default)
    (s : Scale E μ θ δ o) (tr : Core.transSet E A) (size : injectsInto E A μ)
    (hc : E c d) (hz : E z A) (i j : M)
    (hzx : kuratowski E z x u) (ht : kuratowski E T u p) :
    ∃ Y, setIncl E Y d ∧ injectsInto E Y θ ∧ tasks E d c i j p Y := by
  have ask := meetRequest H ac s tr size hc hz i j x T
  have op : CanMeet E d θ (fun Y =>
      (∃ y, E y d ∧ Soperation E i c x T y) → ∃ y, E y Y ∧ Soperation E i c x T y) := by
    by_cases h : ∃ y, E y d ∧ Soperation E i c x T y
    · obtain ⟨y,hy,op⟩ := h
      exact meetSingle H s hy fun _ e _ => ⟨y,e,op⟩
    · exact meetSingle H s hc fun _ _ no => (h no).elim
  obtain ⟨Y,yd,sy,hY⟩ := combine H ac s op
    (combine H ac s (ask .root) (combine H ac s (ask .positive) (ask .negative)))
  exact ⟨Y,yd,sy,T,u,z,x,ht,hzx,hY Y (fun _ h => h)⟩

/-- Uniform closure for every code z and node or symbol x in the transitive
cover, with unrestricted original evaluations on d. -/
structure Preserves (E : M → M → Prop) (A d c i j X : M) : Prop where
  sub : setIncl E X d
  seed : E c X
  op : ∀ x T, E x A → TupleIn E A X T →
    (∃ y, E y d ∧ Soperation E i c x T y) → ∃ y, E y X ∧ Soperation E i c x T y
  tests : ∀ z x T, E z A → E x A → TupleIn E A X T →
    ∀ mode, request E d c i j z x T X mode

theorem hullExists (H : modelsZF E) (ac : satisfies E choiceAx default)
    (s : Scale E μ θ δ o) (tr : Core.transSet E A) (size : injectsInto E A μ)
    (hc : E c d) (i j : M) :
    ∃ X, Preserves E A d c i j X ∧ injectsInto E X θ := by
  obtain ⟨I,hI,_⟩ := existsProduct E H A A
  obtain ⟨Q,hQ,sQ⟩ := infiniteSquare E H ac μ o s.succ.1 s.omega s.om
  have si := injectionTrans H (Arithmetic.squareMap H hI hQ size)
    (injectionTrans H (sizeInjections H sQ.2.1).1 (inclusionInjection H s.mt))
  obtain ⟨X,xd,cx,sx,closed⟩ := skolem H ac s tr size hc si (tasks E d c i j)
    tasksForm ![d,c,i,j] (rTasks d c i j) (by
      intro T u p _ hu hp
      obtain ⟨z,hz,x,_,hp'⟩ := (hI u).mp hu
      exact meetTasks H ac s tr size hc hz i j hp' hp)
  have doneTasks (z x T) (hz : E z A) (hx : E x A) (ht : TupleIn E A X T) :
      ((∃ y, E y d ∧ Soperation E i c x T y) → ∃ y, E y X ∧ Soperation E i c x T y) ∧
      ∀ mode, request E d c i j z x T X mode := by
    obtain ⟨u,hu,_⟩ := pairExists E H z x
    obtain ⟨p,hp,_⟩ := pairExists E H T u
    obtain ⟨Y,yx,U,v,Z,b,hp',hu',op,root,pos,neg⟩ :=
      closed T u p ht ((hI u).mpr ⟨z,hz,x,hx,hu⟩) hp
    obtain ⟨rfl,rfl⟩ := Arithmetic.coords H hp hp'
    obtain ⟨rfl,rfl⟩ := Arithmetic.coords H hu hu'
    constructor
    · intro h
      obtain ⟨y,hy,ho⟩ := op h
      exact ⟨y,yx y hy,ho⟩
    · intro mode h
      have req : request E d c i j z x T Y mode := by
        cases mode
        · exact root
        · exact pos
        · exact neg
      obtain ⟨a,r,t,V,O,l,n,b,e,G,w,tree,ev,⟨fw,into⟩,pass⟩ := req h
      exact ⟨a,r,t,V,O,l,n,b,e,G,w,tree,ev,⟨fw,fun t y h => yx y (into t y h)⟩,pass⟩
  exact ⟨X,⟨xd,cx,fun x T hx ht => (doneTasks x x T hx hx ht).1,
    fun z x T hz hx ht => (doneTasks z x T hz hx ht).2⟩,sx⟩

open private Truth.tagNe Truth.termClause from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Infinitary

/-- Facts needed about child types and the order of arguments. -/
structure Shape (E : M → M → Prop) (f a r O l n b : M) : Prop where
  wf : Swf E a r
  tags : graphOn E O a
  names : graphOn E n a
  terms : ∀ x, E x a → E x b → Sop0 E O x ∨ Sop1 E O x
  app : ∀ x h q s, E x a → Sop1 E O x → Sargs E l x h q → graphValue E n x s →
    graphValue E f s h
  arg : ∀ x h q, E x a → (Sop1 E O x ∨ Sop2 E O x) → Sargs E l x h q →
    graphOn E q h ∧ ∀ i y, graphValue E q i y → E y b
  equal : ∀ x u v, E x a → Sop3 E O x → Sargs E l x u v → E u b

variable {O w : M}

theorem argsUnique (H : modelsZF E) {m q : M} (hl : graphOn E l a)
    (h₁ : Sargs E l x h q) (h₂ : Sargs E l x m t) : h = m ∧ q = t := by
  obtain ⟨z,hz,p⟩ := h₁
  obtain ⟨y,hy,p'⟩ := h₂
  exact (pairEquality E H _ _ _ _ _ _ p p').mp (uniq hl hz hy)

def AtomicData (E : M → M → Prop) (f l n b x : M) :=
  ∃ s h q, graphValue E n x s ∧ graphValue E f s h ∧ Sargs E l x h q ∧
    graphOn E q h ∧ ∀ i y, graphValue E q i y → E y b

def ShapeAt (E : M → M → Prop) (f p v O l n b x : M) :=
  (Sop0 E O x ∧ E x b ∧ ∃ z, graphValue E n x z ∧ E z v) ∨
  (Sop1 E O x ∧ E x b ∧ AtomicData E f l n b x) ∨
  (¬ E x b ∧ ((Sop2 E O x ∧ AtomicData E p l n b x) ∨
    (Sop3 E O x ∧ ∃ u v, Sargs E l x u v ∧ E u b) ∨
    (Sop4 E O x ∨ Sop5 E O x ∨ Sop6 E O x ∨ Sop7 E O x ∨ Sop8 E O x)))

structure Typed (E : M → M → Prop) (f p a r v O l n b : M) : Prop where
  shape : Shape E f a r O l n b
  varName : ∀ x, E x a → Sop0 E O x → ∃ z, graphValue E n x z ∧ E z v
  predName : ∀ x h q s, E x a → Sop2 E O x → Sargs E l x h q → graphValue E n x s →
    graphValue E p s h

theorem shapeOf (H : modelsZF E) (wf : Swf E a r) (ho : graphOn E O a)
    (hl : graphOn E l a) (hn : graphOn E n a)
    (data : ∀ x, E x a → ShapeAt E f p v O l n b x) : Typed E f p a r v O l n b := by
  have cutHigh (x) {k : ℕ} (lt : k < 4) (hk : ∃ z, Num E k z ∧ Stag E O x z)
      (hi : Sop4 E O x ∨ Sop5 E O x ∨ Sop6 E O x ∨ Sop7 E O x ∨ Sop8 E O x) : False := by
    rcases hi with h|h|h|h|h
    · exact Truth.tagNe H ho lt hk h
    · exact Truth.tagNe H ho (j := 5) (by omega) hk h
    · exact Truth.tagNe H ho (j := 6) (by omega) hk h
    · exact Truth.tagNe H ho (j := 7) (by omega) hk h
    · exact Truth.tagNe H ho (j := 8) (by omega) hk h
  have app (x) (hx : E x a) (tag : Sop1 E O x) : AtomicData E f l n b x := by
    rcases data x hx with ⟨h,_⟩|⟨_,_,h⟩|⟨_,⟨h,_⟩|⟨h,_⟩|h⟩
    · exact (Truth.tagNe H ho (k := 0) (j := 1) (by decide) h tag).elim
    · exact h
    · exact (Truth.tagNe H ho (k := 1) (j := 2) (by decide) tag h).elim
    · exact (Truth.tagNe H ho (k := 1) (j := 3) (by decide) tag h).elim
    · exact (cutHigh x (k := 1) (by decide) tag h).elim
  have rel (x) (hx : E x a) (tag : Sop2 E O x) : AtomicData E p l n b x := by
    rcases data x hx with ⟨h,_⟩|⟨h,_⟩|⟨_,⟨_,h⟩|⟨h,_⟩|h⟩
    · exact (Truth.tagNe H ho (k := 0) (j := 2) (by decide) h tag).elim
    · exact (Truth.tagNe H ho (k := 1) (j := 2) (by decide) h tag).elim
    · exact h
    · exact (Truth.tagNe H ho (k := 2) (j := 3) (by decide) tag h).elim
    · exact (cutHigh x (k := 2) (by decide) tag h).elim
  refine ⟨?_,?_,?_⟩
  case refine_2 =>
    intro x hx tag
    rcases data x hx with ⟨_,_,h⟩|⟨h,_⟩|⟨_,⟨h,_⟩|⟨h,_⟩|h⟩
    · exact h
    · exact (Truth.tagNe H ho (k := 0) (j := 1) (by decide) tag h).elim
    · exact (Truth.tagNe H ho (k := 0) (j := 2) (by decide) tag h).elim
    · exact (Truth.tagNe H ho (k := 0) (j := 3) (by decide) tag h).elim
    · exact (cutHigh x (k := 0) (by decide) tag h).elim
  case refine_3 =>
    intro x h q s hx tag args name
    obtain ⟨t,m,u,nt,ft,ar,_⟩ := rel x hx tag
    cases uniq hn name nt
    cases (argsUnique H hl args ar).1
    exact ft
  refine ⟨wf,ho,hn,?_,?_,?_,?_⟩
  · intro x hx xb
    rcases data x hx with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩
    · exact .inl h
    · exact .inr h
    · exact (h xb).elim
  · intro x h q s hx tag args name
    obtain ⟨t,m,u,nt,ft,ar,_⟩ := app x hx tag
    cases uniq hn name nt
    cases (argsUnique H hl args ar).1
    exact ft
  · intro x h q hx tag args
    have haveData : ∃ F, AtomicData E F l n b x :=
      tag.elim (fun t => ⟨f,app x hx t⟩) (fun t => ⟨p,rel x hx t⟩)
    obtain ⟨_,_,_,_,_,_,ar,hq,kids⟩ := haveData
    obtain ⟨rfl,rfl⟩ := argsUnique H hl args ar
    exact ⟨hq,kids⟩
  · intro x u v hx tag args
    rcases data x hx with ⟨h,_⟩|⟨h,_⟩|⟨_,⟨h,_⟩|⟨_,u',v',ar,ub⟩|h⟩
    · exact (Truth.tagNe H ho (k := 0) (j := 3) (by decide) h tag).elim
    · exact (Truth.tagNe H ho (k := 1) (j := 3) (by decide) h tag).elim
    · exact (Truth.tagNe H ho (k := 2) (j := 3) (by decide) h tag).elim
    · exact (argsUnique H hl args ar).1.symm ▸ ub
    · exact (cutHigh x (k := 3) (by decide) tag h).elim

theorem shapeReal (H : modelsZF E) (s : α → M) (k f p a r t v O l n b e : α)
    (he : satisfies E (expression k f p a r t v O l n b e) s) :
    Typed E (s f) (s p) (s a) (s r) (s v) (s O) (s l) (s n) (s b) := by
  let _ := interpret E
  simp only [Core.satisfies,expression,Formula.realize_inf,Formula.realize_sup,Core.Inf.node,
    atomicNode,Core.bijectionOn,Core.subset,Core.ball,Core.bex,realGraph,realEval,memReal,
    Formula.realize_not,Formula.realize_imp,Formula.realize_iff,univClause,existClause,
    rargs,rkids,rwf,rop0,rop1,rop2,rop3,rop4,rop5,rop6,rop7,rop8,Core.unordered,eqReal,
    Option.elim,and_assoc,or_assoc] at he
  obtain ⟨_,_,_,_,wf,_,_,ho,hl,hn,_,_,all⟩ := he
  apply shapeOf H wf ho hl hn
  intro x hx
  obtain ⟨S,_,_,nd,_⟩ := all x hx
  rcases nd with ⟨tag,xb,_,label⟩|⟨tag,xb,u,h,q,ns,fs,args,gq,range,_,st⟩|⟨no,rest⟩
  · exact .inl ⟨tag,xb,label⟩
  · exact .inr (.inl ⟨tag,xb,u,h,q,ns,fs,args,gq,fun i y hy =>
      st y ((range y).mpr ⟨i,dom gq hy,hy⟩)⟩)
  refine .inr (.inr ⟨no,?_⟩)
  rcases rest with ⟨tag,u,h,q,ns,fs,args,gq,range,_,st⟩|⟨tag,st,u,v,args,_,pair⟩|⟨_,rest⟩
  · exact .inl ⟨tag,u,h,q,ns,fs,args,gq,fun i y hy =>
      st y ((range y).mpr ⟨i,dom gq hy,hy⟩)⟩
  · exact .inr (.inl ⟨tag,u,v,args,st u ((pair u).mpr (.inl rfl))⟩)
  apply Or.inr
  apply Or.inr
  rcases rest with ⟨h,_⟩|h|h|⟨h,_⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

theorem treeUnique (H : modelsZF E) {a' r' t' v' O' l' n' b' e' : M}
    (h : TreeCode E z a r t v O l n b e) (h' : TreeCode E z a' r' t' v' O' l' n' b' e') :
    a = a' ∧ r = r' ∧ t = t' ∧ v = v' ∧ O = O' ∧ l = l' ∧ n = n' ∧ b = b' ∧ e = e' := by
  obtain ⟨_,h1,_,h2,_,h3,_,h4,_,h5,_,h6,_,h7,h8⟩ := h
  obtain ⟨_,p1,_,p2,_,p3,_,p4,_,p5,_,p6,_,p7,p8⟩ := h'
  obtain ⟨rfl,rfl⟩ := Arithmetic.coords H h1 p1
  obtain ⟨rfl,rfl⟩ := Arithmetic.coords H h2 p2
  obtain ⟨rfl,rfl⟩ := Arithmetic.coords H h3 p3
  obtain ⟨rfl,rfl⟩ := Arithmetic.coords H h4 p4
  obtain ⟨rfl,rfl⟩ := Arithmetic.coords H h5 p5
  obtain ⟨rfl,rfl⟩ := Arithmetic.coords H h6 p6
  obtain ⟨rfl,rfl⟩ := Arithmetic.coords H h7 p7
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,Arithmetic.coords H h8 p8⟩

theorem witness (H : modelsZF E) (pr : Preserves E A d c i j X)
    (hz : E z A) (hx : E x A) (input : TupleIn E A X T)
    (tree : TreeCode E z a r t v O l n b e) (wf : Swf E a r)
    (ev : Sevaluation E a r O l n v d c i j G) (mode : Test)
    (w : M) (hw : Stuple E v d w) (pass : passes E a r t n G x T w mode) :
    ∃ W, Stuple E v X W ∧ passes E a r t n G x T W mode := by
  obtain ⟨_,_,_,_,_,_,_,_,_,F,W,code,eval,hw',ok⟩ := pr.tests z x T hz hx input mode
    ⟨a,r,t,v,O,l,n,b,e,G,w,tree,ev,hw,pass⟩
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := treeUnique H tree code
  cases (evalExists H wf O l n v d c i j).unique ev eval
  exact ⟨W,hw',ok⟩

def Agrees (E : M → M → Prop) (b X F G x T : M) :=
  (∀ y, E y X → (SreadAt E F x T y ↔ SreadAt E G x T y)) ∧
  (E x b → ∀ y, SreadAt E F x T y → E y X) ∧
  (SholdsAt E F x T ↔ SholdsAt E G x T)

def agreesForm (b X F G x T : α) : Form α :=
  (Core.ball X ((readAt (some F) (some x) (some T) w0).iff
    (readAt (some G) (some x) (some T) w0))) ⊓
  ((Core.mem x b).imp (univ ((readAt (some F) (some x) (some T) w0).imp
    (Core.mem w0 (some X))))) ⊓ ((holdsAt F x T).iff (holdsAt G x T))

theorem rAgrees (b X F G x T : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (agreesForm b X F G x T) s ↔
    Agrees E (s b) (s X) (s F) (s G) (s x) (s T) := by
  let _ := interpret E
  simp only [agreesForm,Agrees,Core.ball,Formula.realize_inf,Formula.realize_imp,
    Formula.realize_iff,univClause,memReal,rreadAt,rholdsAt,Option.elim,and_assoc]

theorem agreeInduction (H : modelsZF E) (wf : Swf E a r)
    (step : ∀ x, E x a →
      (∀ y, E y a → graphValue E r y x → ∀ T, Stuple E v X T → Agrees E b X F G y T) →
      ∀ T, Stuple E v X T → Agrees E b X F G x T) :
    ∀ x, E x a → ∀ T, Stuple E v X T → Agrees E b X F G x T := by
  let P (x : M) := ∀ T, Stuple E v X T → Agrees E b X F G x T
  obtain ⟨D,hD⟩ := cut H a (fun x => ¬ P x) (k := 5)
    (univ ((Core.Inf.tuple (some (some 0)) (some (some 1)) w0).imp
      (agreesForm (some (some 2)) (some (some 1)) (some (some 3)) (some (some 4)) w1 w0))).not
    ![v,X,b,F,G] (by
      intro x
      let _ := interpret E
      simp only [Core.satisfies,Formula.realize_not,univClause,Formula.realize_imp,
        rtuple,rAgrees,Option.elim]
      rfl)
  intro x hx
  change P x
  by_contra fail
  obtain ⟨y,hy,miny⟩ := wf D ⟨fun t ht => ((hD t).mp ht).1,x,(hD x).mpr ⟨hx,fail⟩⟩
  obtain ⟨ya,no⟩ := (hD y).mp hy
  apply no
  apply step y ya
  intro t ht edge
  change P t
  by_contra bad
  exact miny t ((hD t).mpr ⟨ht,bad⟩) edge

omit [Nonempty M] in
theorem widen (sub : setIncl E X d) (ht : Stuple E v X T) : Stuple E v d T :=
  ⟨ht.1,fun i y h => sub y (ht.2 i y h)⟩

omit [Nonempty M] in
theorem inputsIff {q : M} (sub : setIncl E X d)
    (kids : ∀ y, Agrees E b X g G y T) (hq : graphOn E q h)
    (terms : ∀ i y, graphValue E q i y → E y b) :
    Sinputs E g T h q d u ↔ Sinputs E G T h q X u := by
  constructor
  · rintro ⟨tu,feed⟩
    have bound (i y) (hy : graphValue E u i y) : E y X := by
      obtain ⟨x,hx,_⟩ := hq.1.2 i (dom tu.1 hy)
      exact (kids x).2.1 (terms i x hx) y (feed i x y ⟨hx,hy⟩)
    exact ⟨⟨tu.1,bound⟩,fun i x y h => ((kids x).1 y (bound i y h.2)).mp (feed i x y h)⟩
  · rintro ⟨tu,feed⟩
    exact ⟨widen sub tu,fun i x y h => ((kids x).1 y (tu.2 i y h.2)).mpr (feed i x y h)⟩

omit [Nonempty M] in
theorem clauseEquiv (shape : Shape E f a r O l n b) (hx : E x a)
    (sub : setIncl E X d) (kids : ∀ y, Agrees E b X g G y T)
    (doms : ∀ y, (∃ u, graphValue E g y u) ↔ ∃ u, graphValue E G y u)
    (bg : BoundedOutputs E G X)
    (pos : (∃ w, E w B ∧ Svariant E n x T w ∧ ∃ u, SholdsAt E g u w) ↔
           (∃ w, E w D ∧ Svariant E n x T w ∧ ∃ u, SholdsAt E G u w))
    (neg : (∀ w, E w B ∧ Svariant E n x T w → ∃ u, SholdsAt E g u w) ↔
           (∀ w, E w D ∧ Svariant E n x T w → ∃ u, SholdsAt E G u w)) :
    Sclause E O l n d c i j B x g T y ↔ Sclause E O l n X c i j D x G T y := by
  have holds : (∃ u, SholdsAt E g u T) ↔ ∃ u, SholdsAt E G u T :=
    exists_congr fun u => (kids u).2.2
  unfold Sclause
  refine or_congr Iff.rfl (or_congr (and_congr_right ?_) (or_congr (and_congr_right ?_)
    (or_congr (and_congr_right ?_) (or_congr (and_congr_right' (not_congr holds))
      (or_congr (and_congr_right' ?_) (or_congr (and_congr_right' holds)
        (or_congr (and_congr_right' pos) (and_congr_right' neg))))))))
  · intro tag
    unfold SappCase
    refine exists_congr fun h => exists_congr fun q => exists_congr fun u =>
      exists_congr fun s => and_congr_right fun args => and_congr_left' ?_
    obtain ⟨hq,terms⟩ := shape.arg x h q hx (.inl tag) args
    exact inputsIff sub kids hq terms
  · intro tag
    unfold SrelCase
    refine exists_congr fun h => exists_congr fun q => exists_congr fun u =>
      exists_congr fun s => and_congr_right fun args => and_congr_left' ?_
    obtain ⟨hq,terms⟩ := shape.arg x h q hx (.inr tag) args
    exact inputsIff sub kids hq terms
  · intro tag
    refine exists_congr fun u => exists_congr fun v => exists_congr fun z =>
      and_congr_right fun args => ?_
    constructor
    · rintro ⟨h,h'⟩
      have hz := (kids u).2.1 (shape.equal x u v hx tag args) z h
      exact ⟨((kids u).1 z hz).mp h,((kids v).1 z hz).mp h'⟩
    · rintro ⟨h,h'⟩
      have hz := bg _ _ _ h
      exact ⟨((kids u).1 z hz).mpr h,((kids v).1 z hz).mpr h'⟩
  · exact forall_congr' fun u => imp_congr (doms u) (kids u).2.2

theorem childIff (H : modelsZF E) {s : M} (hs : Skids E a r x s)
    (hg : isRestriction E F s g) :
    (∃ u, SholdsAt E g u w) ↔ childTrue E a r F x w := by
  constructor
  · rintro ⟨u,y,h⟩
    obtain ⟨hu,hy⟩ := (restrictedRead H hg u w y).mp h
    exact ⟨u,((hs u).mp hu).1,((hs u).mp hu).2,y,hy⟩
  · rintro ⟨u,ua,ur,y,hy⟩
    exact ⟨u,y,(restrictedRead H hg u w y).mpr ⟨(hs u).mpr ⟨ua,ur⟩,hy⟩⟩

omit [Nonempty M] in
theorem opBound (pr : Preserves E A d c i j X) (fa : E f A) (tr : Core.transSet E A)
    (model : SstructureOn E f p d c i j) (sym : graphValue E f t h)
    (tu : Stuple E h X u) (hy : E y d) (op : Soperation E i c t u y) : E y X := by
  obtain ⟨ta,ha⟩ := coords tr fa sym
  obtain ⟨z,hz,opz⟩ := pr.op t u ta ⟨h,ha,tu⟩ ⟨y,hy,op⟩
  have e := (operationTotal model sym (widen pr.sub tu)).unique ⟨pr.sub z hz,opz⟩ ⟨hy,op⟩
  exact e ▸ hz

theorem evaluateHull (H : modelsZF E) (pr : Preserves E A d c i j X)
    (tr : Core.transSet E A) (fa : E f A) (hz : E z A)
    (model : SstructureOn E f p d c i j)
    (tree : TreeCode E z a r t v O l n b e) (shape : Shape E f a r O l n b)
    (ev : Sevaluation E a r O l n v d c i j F)
    (ev' : Sevaluation E a r O l n v X c i j G) :
    ∀ x, E x a → ∀ T, Stuple E v X T → Agrees E b X F G x T := by
  obtain ⟨aa,va⟩ := treeSets tr hz tree
  obtain ⟨B,w,hB,rw,tab⟩ := ev
  obtain ⟨D,W,hD,rW,tab'⟩ := ev'
  have full := bounded H rw tab
  have small := bounded H rW tab'
  apply agreeInduction H shape.wf
  intro x hx ih T ht
  obtain ⟨s,g,u,hs,hg,hu,step⟩ := tab.2 x hx
  obtain ⟨s',g',u',hs',hg',hu',step'⟩ := tab'.2 x hx
  have se : s' = s := extSet H fun t => (hs' t).trans (hs t).symm
  subst s'
  have kids (U) (hU : Stuple E v X U) (y) : Agrees E b X g g' y U := by
    have child (hy : E y s) : Agrees E b X F G y U :=
      ih y ((hs y).mp hy).1 ((hs y).mp hy).2 U hU
    refine ⟨?_,?_,?_⟩
    · intro Y hYx
      rw [restrictedRead H hg,restrictedRead H hg']
      exact and_congr_right fun hy => (child hy).1 Y hYx
    · intro yb Y h
      obtain ⟨hy,hY⟩ := (restrictedRead H hg y U Y).mp h
      exact (child hy).2.1 yb Y hY
    · constructor
      · rintro ⟨Y,h⟩
        obtain ⟨hy,hY⟩ := (restrictedRead H hg y U Y).mp h
        obtain ⟨Z,hZ⟩ := (child hy).2.2.mp ⟨Y,hY⟩
        exact ⟨Z,(restrictedRead H hg' y U Z).mpr ⟨hy,hZ⟩⟩
      · rintro ⟨Y,h⟩
        obtain ⟨hy,hY⟩ := (restrictedRead H hg' y U Y).mp h
        obtain ⟨Z,hZ⟩ := (child hy).2.2.mpr ⟨Y,hY⟩
        exact ⟨Z,(restrictedRead H hg y U Z).mpr ⟨hy,hZ⟩⟩
  have doms (y) : (∃ V, graphValue E g y V) ↔ ∃ V, graphValue E g' y V := by
    have ss : Omega.incl E s a := fun t h => ((hs t).mp h).1
    exact ((restrOn H tab.1 ss hg).1.1 y).symm.trans ((restrOn H tab'.1 ss hg').1.1 y)
  have bg : BoundedOutputs E g' X := fun y T z h =>
    small y T z ((restrictedRead H hg' y T z).mp h).2
  have test := witness H pr hz (tr a aa x hx) (show TupleIn E A X T from ⟨v,va,ht⟩)
    tree shape.wf (show Sevaluation E a r O l n v d c i j F from ⟨B,w,hB,rw,tab⟩)
  have equalKids (U) (hU : Stuple E v X U) :
      (∃ y, SholdsAt E g y U) ↔ ∃ y, SholdsAt E g' y U :=
    exists_congr fun y => (kids U hU y).2.2
  have same (y) : Sclause E O l n d c i j B x g T y ↔
      Sclause E O l n X c i j D x g' T y := by
    apply clauseEquiv shape hx pr.sub (kids T ht) doms bg
    · constructor
      · rintro ⟨U,ub,var,holds⟩
        obtain ⟨V,hv,hvar,pass⟩ := test .positive U ((hB U).mp ub)
          ⟨var,(childIff H hs hg).mp holds⟩
        exact ⟨V,(hD V).mpr hv,hvar,(equalKids V hv).mp ((childIff H hs hg).mpr pass)⟩
      · rintro ⟨U,ud,var,holds⟩
        have h := (hD U).mp ud
        exact ⟨U,(hB U).mpr (widen pr.sub h),var,(equalKids U h).mpr holds⟩
    · constructor
      · rintro all U ⟨ud,var⟩
        have h := (hD U).mp ud
        exact (equalKids U h).mp (all U ⟨(hB U).mpr (widen pr.sub h),var⟩)
      · rintro all U ⟨ub,var⟩
        by_contra no
        obtain ⟨V,hv,hvar,fail⟩ := test .negative U ((hB U).mp ub)
          ⟨var,fun h => no ((childIff H hs hg).mpr h)⟩
        exact fail ((childIff H hs hg).mp ((equalKids V hv).mpr (all V ⟨(hD V).mpr hv,hvar⟩)))
  have calcF (y) (hy : E y d) := computation H rw tab.1 hu step
    ((hB T).mpr (widen pr.sub ht)) hy
  have corr (y) (hy : E y X) : SreadAt E F x T y ↔ SreadAt E G x T y :=
    (calcF y (pr.sub y hy)).trans ((same y).trans
      (computation H rW tab'.1 hu' step' ((hD T).mpr ht) hy).symm)
  have app (y) (hy : E y d) (tag : Sop1 E O x) (appCaseData : SappCase E l n d i c g x T y) :
      E y X := by
    obtain ⟨h,q,U,S,args,inp,ns,op⟩ := appCaseData
    obtain ⟨hq,terms⟩ := shape.arg x h q hx (.inl tag) args
    have smallInput := ((inputsIff (G := g') pr.sub (kids T ht) hq terms).mp inp).1
    exact opBound pr fa tr model (shape.app x h q S hx tag args ns) smallInput hy op
  refine ⟨corr,?_,?_⟩
  · intro xb y hy
    have yd := full x T y hy
    rcases Truth.termClause H shape.tags (shape.terms x hx xb) ((calcF y yd).mp hy) with
      ⟨_,t,_,val⟩|⟨tag,h⟩
    · exact ht.2 t y val
    · exact app y yd tag h
  · constructor
    · rintro ⟨y,hy⟩
      have yd := full x T y hy
      rcases (calcF y yd).mp hy with ⟨_,t,_,val⟩|⟨tag,h⟩|h
      · exact ⟨y,(corr y (ht.2 t y val)).mp hy⟩
      · exact ⟨y,(corr y (app y yd tag h)).mp hy⟩
      · exact ⟨c,(corr c pr.seed).mp ((calcF c model.1).mpr (.inr (.inr h)))⟩
    · rintro ⟨y,hy⟩
      exact ⟨y,(corr y (small x T y hy)).mpr hy⟩

theorem constantTuple (H : modelsZF E) (v : M) (hc : E c X) :
    ∃ T, Stuple E v X T := by
  let φ : Rel 1 := Core.eq w0 (some (some 0))
  have spec (x y) : instanceRel E φ (fun _ => c) x y ↔ y = c := Iff.rfl
  obtain ⟨T,⟨ht,val⟩,_⟩ := exactGraph E H φ (fun _ => c) v
    (fun _ _ => ⟨c,rfl,fun _ h => h⟩)
  exact ⟨T,ht,fun x y h => ((spec x y).mp ((val x y).mp h).2).symm ▸ hc⟩

theorem trueHull (H : modelsZF E) (pr : Preserves E A d c i j X)
    (tr : Core.transSet E A) (fa : E f A) (hz : E z A)
    (model : SstructureOn E f p d c i j)
    (tree : TreeCode E z a r t v O l n b e) (shape : Shape E f a r O l n b)
    (ht : E t a) (truth : TrueCode E z d c i j) : TrueCode E z X c i j := by
  obtain ⟨_,_,_,_,_,_,_,_,_,F,code,ev,U,hU⟩ := truth
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := treeUnique H tree code
  have tu : Stuple E v d U := by
    obtain ⟨B,W,hB,rw,tab⟩ := ev
    exact (hB U).mp (validInput H rw tab hU)
  obtain ⟨G,ev',_⟩ := evalExists H shape.wf O l n v X c i j
  obtain ⟨T,tt⟩ := constantTuple H v pr.seed
  obtain ⟨aa,va⟩ := treeSets tr hz tree
  obtain ⟨V,tv,hV⟩ := witness H pr hz (tr a aa t ht)
    (show TupleIn E A X T from ⟨v,va,tt⟩) tree shape.wf ev .root U tu hU
  exact ⟨a,r,t,v,O,l,n,b,e,G,tree,ev',V,
    (evaluateHull H pr tr fa hz model tree shape ev ev' t ht V tv).2.2.mp hV⟩

theorem sentenceInfo (H : modelsZF E) (s : α → M) (k f p z : α)
    (hs : satisfies E (sentence k f p z) s) :
    ∃ a r t v O l n b e, TreeCode E (s z) a r t v O l n b e ∧
      E t a ∧ Typed E (s f) (s p) a r v O l n b := by
  let _ := interpret E
  simp only [Core.satisfies,sentence,existClause,Formula.realize_inf,rTree,Option.elim,and_assoc] at hs
  obtain ⟨a,r,t,v,O,l,n,b,e,_,tree,expr,_⟩ := hs
  have typed := shapeReal H _ _ _ _ _ _ _ _ _ _ _ _ _ expr
  simp only [expression,Formula.realize_inf,memReal,and_assoc] at expr
  exact ⟨a,r,t,v,O,l,n,b,e,tree,expr.2.2.1,typed⟩

/-- The old interpretation graphs can be larger than the new domain. Only
their action on tuples in the domain is used in copying a structure. -/
def TotalOn (E : M → M → Prop) (f X c i : M) :=
  ∀ s h, graphValue E f s h → ∀ u, Stuple E h X u →
    ∃! y, E y X ∧ Soperation E i c s u y

omit [Nonempty M] in
theorem hullTotal (pr : Preserves E A d c i j X) (tr : Core.transSet E A) (fa : E f A)
    (model : SstructureOn E f p d c i j) : TotalOn E f X c i := by
  intro t h hf u tu
  obtain ⟨y,⟨yd,op⟩,un⟩ := operationTotal model hf (widen pr.sub tu)
  exact ⟨y,⟨opBound pr fa tr model hf tu yd op,op⟩,
    fun z hz => un z ⟨pr.sub z hz.1,hz.2⟩⟩

variable {M₀ I J C : M}

theorem matchUnique (H : modelsZF E) (hm : SisoMap E M₀ X D)
    (hf : graphOn E U h) (ht : Stuple E h X T) (hu : Stuple E h X u)
    (mt : Smatched E M₀ T U) (mu : Smatched E M₀ u U) : T = u := by
  have eq (x y z) (hy : graphValue E T x y) (hz : graphValue E u x z) : y = z := by
    obtain ⟨Y,hY,ey⟩ := mt x y hy
    obtain ⟨Z,hZ,ez⟩ := mu x z hz
    cases uniq hf hY hZ
    exact hm.left ey ez
  apply graphExt H ht.1 hu.1
  intro x y
  constructor
  · intro hy
    obtain ⟨z,hz,_⟩ := hu.1.1.2 x (dom ht.1 hy)
    exact (eq x y z hy hz).symm ▸ hz
  · intro hy
    obtain ⟨z,hz,_⟩ := ht.1.1.2 x (dom hu.1 hy)
    exact eq x z y hz hy ▸ hz

def mappedValue (E : M → M → Prop) (m X c i s h U Y : M) :=
  ∃ u y, Stuple E h X u ∧ Smatched E m u U ∧ graphValue E m y Y ∧ Soperation E i c s u y

def mappedForm (m X c i s h U Y : α) :=
  exist (exist (Core.Inf.tuple (some (some h)) (some (some X)) w1 ⊓
    matched (some (some m)) w1 (some (some U)) ⊓
    Core.eval (some (some m)) w0 (some (some Y)) ⊓
    operation (some (some i)) (some (some c)) (some (some s)) w1 w0))

theorem rMapped (m X c i s h U Y : α) (v : α → M) :
    @Formula.Realize L M (interpret E) α (mappedForm m X c i s h U Y) v ↔
    mappedValue E (v m) (v X) (v c) (v i) (v s) (v h) (v U) (v Y) := by
  let _ := interpret E
  simp only [mappedForm,mappedValue,existClause,Formula.realize_inf,rtuple,rmatched,realEval,
    roperation,Option.elim,and_assoc]

theorem mappedIff (H : modelsZF E) (hm : SisoMap E M₀ X D)
    (hu : Stuple E h X u) (hU : Stuple E h D U) (mu : Smatched E M₀ u U)
    (my : graphValue E M₀ y Y) :
    mappedValue E M₀ X c i t h U Y ↔ Soperation E i c t u y := by
  constructor
  · rintro ⟨v,z,hv,mv,mz,op⟩
    cases matchUnique H hm hU.1 hu hv mu mv
    cases hm.left my mz
    exact op
  · exact fun op => ⟨u,y,hu,mu,my,op⟩

def opGraph (E : M → M → Prop) (m X D c i s h g : M) :=
  ∃ B, Sassignments E h D B ∧ Stuple E B D g ∧
    ∀ U Y, graphValue E g U Y ↔ E U B ∧ mappedValue E m X c i s h U Y

def opForm (m X D c i s h g : α) :=
  exist (assignments (some h) (some D) w0 ⊓ Core.Inf.tuple w0 (some D) (some g) ⊓
    univ (univ ((Core.eval (some (some (some g))) w1 w0).iff
      (Core.mem w1 w2 ⊓ mappedForm (some (some (some m))) (some (some (some X)))
       (some (some (some c))) (some (some (some i))) (some (some (some s)))
       (some (some (some h))) w1 w0))))

theorem rOp (m X D c i s h g : α) (v : α → M) :
    @Formula.Realize L M (interpret E) α (opForm m X D c i s h g) v ↔
    opGraph E (v m) (v X) (v D) (v c) (v i) (v s) (v h) (v g) := by
  let _ := interpret E
  simp only [opForm,opGraph,existClause,univClause,Formula.realize_iff,Formula.realize_inf,
    rassignments,rtuple,realEval,memReal,rMapped,Option.elim,and_assoc]

theorem opExists (H : modelsZF E) (hm : SisoMap E M₀ X D)
    (tot : TotalOn E f X c i) (hf : graphValue E f t h) :
    ∃! g, opGraph E M₀ X D c i t h g := by
  obtain ⟨B,hB,only⟩ := tuples H h D
  let φ : Rel 6 := mappedForm (some (some 0)) (some (some 1)) (some (some 2))
    (some (some 3)) (some (some 4)) (some (some 5)) w1 w0
  let v := ![M₀,X,c,i,t,h]
  have spec (U Y) : instanceRel E φ v U Y ↔ mappedValue E M₀ X c i t h U Y := by
    simp only [instanceRel,Core.satisfies,φ,rMapped,Option.elim]
    rfl
  have fn (U) (hu : E U B) : ∃! Y, instanceRel E φ v U Y := by
    simp only [spec]
    have hU := (hB U).mp hu
    obtain ⟨u,tu,mu⟩ := tupleBackward H hm hU
    obtain ⟨y,⟨yx,op⟩,un⟩ := tot t h hf u tu
    obtain ⟨Y,my,_⟩ := hm.1.1.2 y yx
    refine ⟨Y,⟨u,y,tu,mu,my,op⟩,?_⟩
    rintro Z ⟨v,z,tv,mv,mz,op'⟩
    cases matchUnique H hm hU.1 tu tv mu mv
    cases un z ⟨dom hm.1 mz,op'⟩
    exact uniq hm.1 mz my
  obtain ⟨g,⟨hg,val⟩,un⟩ := exactGraph E H φ v B fn
  simp only [spec] at val un
  refine ⟨g,⟨B,hB,⟨hg,?_⟩,val⟩,?_⟩
  · intro U Y hY
    obtain ⟨_,_,_,_,_,mY,_⟩ := (val U Y).mp hY
    exact hm.into mY
  · rintro G ⟨B',hb,tg,vals⟩
    cases only B' hb
    exact un G ⟨tg.1,vals⟩

def predGraph (E : M → M → Prop) (m X D j t h g : M) :=
  ∀ U, E U g ↔ Stuple E h D U ∧
    ∃ u, Stuple E h X u ∧ Smatched E m u U ∧ Spredicate E j t u

def predForm (m X D j t h g : α) :=
  univ ((Core.mem w0 (some g)).iff (Core.Inf.tuple (some h) (some D) w0 ⊓
    exist (Core.Inf.tuple (some (some h)) (some (some X)) w0 ⊓
      matched (some (some m)) w0 w1 ⊓ predicate (some (some j)) (some (some t)) w0)))

theorem rPred (m X D j t h g : α) (v : α → M) :
    @Formula.Realize L M (interpret E) α (predForm m X D j t h g) v ↔
    predGraph E (v m) (v X) (v D) (v j) (v t) (v h) (v g) := by
  let _ := interpret E
  simp only [predForm,predGraph,existClause,univClause,Formula.realize_iff,Formula.realize_inf,
    rtuple,rmatched,rpredicate,memReal,Option.elim,and_assoc]

theorem predExists (H : modelsZF E) (m X D j t h : M) :
    ∃! g, predGraph E m X D j t h g := by
  obtain ⟨B,hB,_⟩ := tuples H h D
  obtain ⟨g,hg⟩ := cut H B (fun U =>
      ∃ u, Stuple E h X u ∧ Smatched E m u U ∧ Spredicate E j t u)
    (exist (Core.Inf.tuple (some (some 0)) (some (some 1)) w0 ⊓
      matched (some (some 2)) w0 w1 ⊓ predicate (some (some 3)) (some (some 4)) w0))
    ![h,X,m,j,t] (by
      intro U
      let _ := interpret E
      simp only [Core.satisfies,existClause,Formula.realize_inf,rtuple,rmatched,rpredicate,
        Option.elim,and_assoc]
      rfl)
  have h' : predGraph E m X D j t h g := fun U => (hg U).trans (and_congr_left' (hB U))
  exact ⟨g,h',fun G hG => extSet H fun U => (hG U).trans (h' U).symm⟩

/-- Select one interpretation per symbol, indexed by the original arity map. -/
theorem byArity (H : modelsZF E) (ar : SarityMap E k f) (P : M → M → M → Prop)
    {n : ℕ} (φ : Rel n) (u : Fin n → M)
    (spec : ∀ t g, instanceRel E φ u t g ↔ ∃ h, graphValue E f t h ∧ P t h g)
    (ex : ∀ t h, graphValue E f t h → ∃! g, P t h g) :
    ∃ I, Spart E f I ∧ (∀ t h, graphValue E f t h →
      ∃ g, graphValue E I t g ∧ P t h g) := by
  obtain ⟨S,hf,_⟩ := ar
  have fn (t) (ht : E t S) : ∃! g, instanceRel E φ u t g := by
    simp only [spec]
    obtain ⟨h,hh,_⟩ := hf.1.2 t ht
    obtain ⟨g,hg,un⟩ := ex t h hh
    refine ⟨g,⟨h,hh,hg⟩,?_⟩
    rintro G ⟨h',hh',hG⟩
    cases uniq hf hh hh'
    exact un G hG
  obtain ⟨I,⟨hi,val⟩,_⟩ := exactGraph E H φ u S fn
  refine ⟨I,⟨S,hi,fun x => (hf.1.1 x).mp⟩,?_⟩
  intro t h th
  obtain ⟨g,hg,_⟩ := ex t h th
  exact ⟨g,(val t g).mpr ⟨dom hf th,(spec t g).mpr ⟨h,th,hg⟩⟩,hg⟩

structure Matches (E : M → M → Prop) (m f p X D c C i I j J : M) : Prop where
  iso : SisoMap E m X D
  op : ∀ s h, graphValue E f s h → SfunMatch E m X D i I c C s s h
  pred : ∀ s h, graphValue E p s h → SrelMatch E m X D j J s s h

omit [Nonempty M] in
theorem activeOp (part : Spart E f I) (hg : graphValue E I t g) :
    Soperation E I C t U Y ↔ graphValue E g U Y := by
  obtain ⟨_,hi,_⟩ := part
  constructor
  · rintro (⟨G,hG,h⟩|⟨no,_⟩)
    · cases uniq hi hg hG
      exact h
    · exact (no ⟨g,hg⟩).elim
  · exact fun h => .inl ⟨g,hg,h⟩

theorem copyStructure (H : modelsZF E) (hm : SisoMap E M₀ X D)
    (sig : Ssignature E k f p) (tot : TotalOn E f X c i) (hc : E c X) (j : M) :
    ∃ C I J, SstructureOn E f p D C I J ∧ Matches E M₀ f p X D c C i I j J := by
  obtain ⟨C,hC,_⟩ := hm.1.1.2 c hc
  obtain ⟨I,part,ops⟩ := byArity H sig.1 (opGraph E M₀ X D c i)
    (exist (Core.eval (some (some (some 0))) w2 w0 ⊓
      opForm (some (some (some 1))) (some (some (some 2))) (some (some (some 3)))
       (some (some (some 4))) (some (some (some 5))) w2 w0 w1)) ![f,M₀,X,D,c,i] (by
      intro t g
      let _ := interpret E
      simp only [instanceRel,Core.satisfies,existClause,Formula.realize_inf,realEval,rOp,Option.elim]
      rfl) (fun _ _ h => opExists H hm tot h)
  obtain ⟨J,part',preds⟩ := byArity H sig.2 (predGraph E M₀ X D j)
    (exist (Core.eval (some (some (some 0))) w2 w0 ⊓
      predForm (some (some (some 1))) (some (some (some 2))) (some (some (some 3)))
       (some (some (some 4))) w2 w0 w1)) ![p,M₀,X,D,j] (by
      intro t g
      let _ := interpret E
      simp only [instanceRel,Core.satisfies,existClause,Formula.realize_inf,realEval,rPred,Option.elim]
      rfl) (fun t h _ => predExists H M₀ X D j t h)
  have unique {F I t g G : M} (part : Spart E F I)
      (hg : graphValue E I t g) (hG : graphValue E I t G) : g = G := by
    obtain ⟨_,hi,_⟩ := part
    exact uniq hi hg hG
  refine ⟨C,I,J,⟨hm.into hC,part,part',?_,?_⟩,hm,?_,?_⟩
  · rintro t h g ⟨th,hg⟩
    obtain ⟨G,hG,B,hB,tg,_⟩ := ops t h th
    cases unique part hg hG
    exact ⟨B,hB,tg⟩
  · rintro t h g ⟨th,hg⟩
    obtain ⟨G,hG,hp⟩ := preds t h th
    cases unique part' hg hG
    exact fun u hu => ((hp u).mp hu).1
  · rintro t h th u U y Y ⟨tu,tU,mu,my⟩
    obtain ⟨g,hg,B,hB,_,vals⟩ := ops t h th
    rw [activeOp part hg,vals, mappedIff H hm tu tU mu my]
    exact ⟨fun h => ⟨(hB U).mpr tU,h⟩,And.right⟩
  · rintro t h th u U ⟨tu,tU,mu⟩
    obtain ⟨g,hg,hp⟩ := preds t h th
    constructor
    · exact fun h => ⟨g,hg,(hp U).mpr ⟨tU,u,tu,mu,h⟩⟩
    · rintro ⟨G,hG,h⟩
      cases unique part' hg hG
      obtain ⟨_,v,tv,mv,hv⟩ := (hp U).mp h
      cases matchUnique H hm tU.1 tu tv mu mv
      exact hv

theorem identityIso (H : modelsZF E) (v : M) :
    ∃ P, SisoMap E P v v ∧ ∀ x y, graphValue E P x y ↔ E x v ∧ y = x := by
  let φ : Rel 1 := Core.eq w0 w1
  obtain ⟨P,⟨hp,h⟩,_⟩ := exactGraph E H φ (fun _ => v) v
    (fun x _ => ⟨x,rfl,fun _ h => h⟩)
  change ∀ x y, graphValue E P x y ↔ E x v ∧ y = x at h
  refine ⟨P,⟨hp,?_,?_⟩,h⟩
  · intro x
    simp only [h]
    exact ⟨fun hx => ⟨x,hx,rfl⟩,by rintro ⟨_,hx,rfl⟩; exact hx⟩
  · rintro x y z ⟨hx,hy⟩
    exact ((h x z).mp hx).2.symm.trans ((h y z).mp hy).2

theorem sameNames (H : modelsZF E) (matchData : Matches E M₀ f p X D c C i I j J)
    (typed : Typed E f p a r v O l n b) :
    ∃ P, SrenameData E a O l n n v v P M₀ X D c C i I j J := by
  obtain ⟨P,hp,h⟩ := identityIso H v
  have hn := typed.shape.names
  refine ⟨P,hp,matchData.iso,hn,hn,?_⟩
  intro x hx
  refine ⟨?_,?_,?_⟩
  · intro tag
    obtain ⟨u,hu,hv⟩ := typed.varName x hx tag
    exact ⟨u,u,hu,hu,(h u u).mpr ⟨hv,rfl⟩⟩
  · intro _
    obtain ⟨u,hu,_⟩ := hn.1.2 x hx
    refine ⟨u,u,hu,hu,?_⟩
    intro z Z e
    cases ((h z Z).mp e).2
    rfl
  · rintro m q t T ⟨args,name,name'⟩
    cases uniq hn name name'
    exact ⟨fun tag => matchData.op t m (typed.shape.app x m q t hx tag args name),
      fun tag => matchData.pred t m (typed.predName x m q t hx tag args name)⟩

theorem trueCopy (H : modelsZF E) (matchData : Matches E M₀ f p X D c C i I j J)
    (tree : TreeCode E z a r t v O l n b e) (ht : E t a)
    (typed : Typed E f p a r v O l n b)
    (truth : TrueCode E z X c i j) : TrueCode E z D C I J := by
  obtain ⟨_,_,_,_,_,_,_,_,_,F,code,ev,U,hU⟩ := truth
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := treeUnique H tree code
  obtain ⟨P,ren⟩ := sameNames H matchData typed
  obtain ⟨G,ev',_⟩ := evalExists H typed.shape.wf O l n v D C I J
  obtain ⟨B,hB,_⟩ := tuples H v X
  obtain ⟨B',hB',_⟩ := tuples H v D
  have same := compareEvaluations H typed.shape.wf ren hB hB' ev ev' t ht
  obtain ⟨B₀,w,hB₀,rw,tab⟩ := ev
  obtain ⟨B₁,W,hB₁,rW,tab'⟩ := ev'
  have tu := (hB₀ U).mp (validInput H rw tab hU)
  obtain ⟨V,tv,al⟩ := forward H ren.1 matchData.iso tu
  obtain ⟨y,hy⟩ := hU
  obtain ⟨Y,my,_⟩ := matchData.iso.1.1.2 y (bounded H rw tab t U y hy)
  exact ⟨a,r,t,v,O,l,n,b,e,G,tree,⟨B₁,W,hB₁,rW,tab'⟩,V,Y,
    (same U V y Y ⟨(hB U).mpr tu,(hB' V).mpr tv,al,my⟩).mp hy⟩

theorem modelIff : Prefix.model E f p d c i j ↔ SstructureOn E f p d c i j :=
  rstructureOn (E := E) (0 : Fin 6) 1 2 3 4 5 ![f,p,d,c,i,j]

theorem holdsIff : Prefix.holds E z d c i j ↔ TrueCode E z d c i j :=
  rTrue (E := E) (0 : Fin 5) 1 2 3 4 ![z,d,c,i,j]

theorem typedTheory (H : modelsZF E) (s : α → M) (k f p h : α)
    (th : satisfies E (theory k f p h) s) :
    Ssignature E (s k) (s f) (s p) ∧ ∀ z, E z (s h) →
      ∃ a r t v O l n b e, TreeCode E z a r t v O l n b e ∧
        E t a ∧ Typed E (s f) (s p) a r v O l n b := by
  let _ := interpret E
  simp only [Core.satisfies,theory,Formula.realize_inf,rsignature,univClause,
    Formula.realize_imp,memReal,Option.elim] at th
  exact ⟨th.1,fun z hz => sentenceInfo H _ _ _ _ _ (th.2 z hz)⟩

/-- Downward Löwenheim-Skolem for a satisfiable set of codes in a common
transitive cover of size at most μ, with all function names in that cover. -/
theorem downward (H : modelsZF E) (ac : satisfies E choiceAx default)
    (inf : satisfies E (Core.infiniteCardinal (0 : Fin 1)) ![μ])
    (pow : satisfies E (Core.twoPower (0 : Fin 2) 1) ![μ,θ])
    (tr : Core.transSet E A) (size : injectsInto E A μ)
    (fa : E f A) (ha : E h A)
    (th : satisfies E (theory (0 : Fin 4) 1 2 3) ![k,f,p,h])
    (sat : Sat E f p h) :
    ∃ D C I J, isOrdSet E D ∧ setIncl E D θ ∧ Prefix.model E f p D C I J ∧
      ∀ z, E z h → Prefix.holds E z D C I J := by
  obtain ⟨d,c,i,j,model,all⟩ := sat
  have hm := modelIff.mp model
  obtain ⟨δ,o,s⟩ := scaleExists H inf pow
  obtain ⟨X,pr,sx⟩ := hullExists H ac s tr size hm.1 i j
  obtain ⟨D,⟨cd,_⟩,_⟩ := cardinalExists E H ac X
  have sd := (ordinalComparison E H D θ cd.1 s.init.1).2.2.2.1.mpr
    ((cardinalComparison E H X θ D θ cd (selfCard H s.init)).1.mp sx)
  obtain ⟨m,hg,rg,inj⟩ := cd.2.1
  have iso : SisoMap E m X D := ⟨hg,rg,fun _ _ _ h => inj _ _ _ h.1 h.2⟩
  obtain ⟨sig,valid⟩ := typedTheory H ![k,f,p,h] 0 1 2 3 th
  obtain ⟨C,I,J,copied,matchData⟩ := copyStructure H iso sig (hullTotal pr tr fa hm) pr.seed j
  refine ⟨D,C,I,J,cd.1,sd,modelIff.mpr copied,?_⟩
  intro z hz
  obtain ⟨a,r,t,v,O,l,n,b,e,tree,ht,typed⟩ := valid z hz
  have small := trueHull H pr tr fa (tr h ha z hz) hm tree typed.shape ht (holdsIff.mp (all z hz))
  exact holdsIff.mpr (trueCopy H matchData tree ht typed small)

end Hull

theorem smallModelOfSat (H : modelsZF E) (ac : satisfies E choiceAx default)
    (s : α → M) (k : α) (hi : satisfies E (stronglyInaccessible k) s)
    (hh : hierarchy E R (instanceRel E q params)) (hk : instanceRel E q params (s k) K)
    (im : Prefix.image E T a h) (ht : E h K) (hf : E f K) (hp : E p K)
    (sf : setIncl E f F) (sp : setIncl E p P)
    (th : satisfies E (theory (0 : Fin 4) 1 2 3) ![s k,f,p,h]) (sat : Sat E f p h) :
    Prefix.smallModel E (s k) K F P T a := by
  obtain ⟨μ,θ,hm,inf,bd,hθ,pow,A,tr,fa,_,ha,cm⟩ := prefixCoverBound H ac s k hi hh hk hf hp ht
  obtain ⟨D,C,I,J,od,sd,model,all⟩ := Hull.downward H ac inf pow tr (sizeInjections H cm.2.1).1
    fa ha th sat
  exact packageModel H ac s k hi hh hk im ht hf hp sf sp th hm inf bd hθ pow od sd model all

namespace Reduct
open private eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

def Keeps (E : M → M → Prop) (A F f : M) :=
  ∀ x h, E x A → E h A → graphValue E F x h → graphValue E f x h

omit [Nonempty M] in
theorem extend (sf : setIncl E f F) (h : graphValue E f x y) : graphValue E F x y := by
  obtain ⟨z,hz,hp⟩ := h
  exact ⟨z,sf z hz,hp⟩

theorem restrictMap (H : modelsZF E) (cl : Closed E K) (ha : E A K)
    (sig : SarityMap E k F) :
    ∃ f, E f K ∧ setIncl E f F ∧ SarityMap E k f ∧ Keeps E A F f := by
  obtain ⟨C,hC,bound⟩ := cl.pairs ha ha
  obtain ⟨f,hf⟩ := cut H F (fun t => E t C)
    (Core.mem w0 (some 0)) (fun _ : Fin 1 => C) (fun _ => Iff.rfl)
  have sub : setIncl E f F := fun t ht => ((hf t).mp ht).1
  obtain ⟨d,hd,_⟩ := existsDomain E H f
  obtain ⟨D,gF,into⟩ := sig
  refine ⟨f,cl.sub hC (fun t ht => ((hf t).mp ht).2),sub,
    ⟨d,⟨⟨hd,?_⟩,?_⟩,fun x y h => into x y (extend sub h)⟩,?_⟩
  · intro x hx
    obtain ⟨y,hy⟩ := (hd x).mp hx
    exact ⟨y,hy,fun z hz => uniq gF (extend sub hz) (extend sub hy)⟩
  · intro t ht
    obtain ⟨x,_,y,hp⟩ := gF.2 t (sub t ht)
    exact ⟨x,(hd x).mpr ⟨y,t,ht,hp⟩,y,hp⟩
  · rintro x y hx hy ⟨t,ht,hp⟩
    exact ⟨t,(hf t).mpr ⟨ht,bound x y t hx hy hp⟩,hp⟩

theorem atomicLocal (s : α → M) (F f n l x u b : α) (tr : Core.transSet E A)
    (keep : Keeps E A (s F) (s f)) (hn : E (s n) A) (hl : E (s l) A)
    (h : satisfies E (atomicNode F n l x u b) s) :
    satisfies E (atomicNode f n l x u b) s := by
  let _ := interpret E
  simp only [Core.satisfies,atomicNode,existClause,Formula.realize_inf,realEval,rargs,
    Option.elim,and_assoc] at h ⊢
  obtain ⟨t,m,q,nt,ft,args,rest⟩ := h
  have ht := (coords tr hn nt).2
  have hm : E m A := by
    obtain ⟨z,hz,hp⟩ := args
    exact (parts tr (coords tr hl hz).2 hp).1
  exact ⟨t,m,q,nt,keep t m ht hm ft,args,rest⟩

theorem nodeLocal (s : α → M) (F P f p v O l n b x u : α) (tr : Core.transSet E A)
    (kf : Keeps E A (s F) (s f)) (kp : Keeps E A (s P) (s p))
    (hn : E (s n) A) (hl : E (s l) A)
    (h : satisfies E (Core.Inf.node F P v O l n b x u) s) :
    satisfies E (Core.Inf.node f p v O l n b x u) s := by
  let _ := interpret E
  simp only [Core.satisfies,Core.Inf.node,Formula.realize_inf,Formula.realize_sup,
    and_assoc,or_assoc] at h ⊢
  rcases h with var|⟨tag,term,atF⟩|⟨neg,⟨tag,atP⟩|rest⟩
  · exact .inl var
  · exact .inr (.inl ⟨tag,term,atomicLocal s F f n l x u b tr kf hn hl atF⟩)
  · exact .inr (.inr ⟨neg,.inl ⟨tag,atomicLocal s P p n l x u b tr kp hn hl atP⟩⟩)
  · exact .inr (.inr ⟨neg,.inr rest⟩)

theorem exprLocal (s : α → M) (k F P f p a r t v O l n b e : α)
    (sig : Ssignature E (s k) (s f) (s p)) (tr : Core.transSet E A)
    (kf : Keeps E A (s F) (s f)) (kp : Keeps E A (s P) (s p))
    (hn : E (s n) A) (hl : E (s l) A)
    (h : satisfies E (expression k F P a r t v O l n b e) s) :
    satisfies E (expression k f p a r t v O l n b e) s := by
  let _ := interpret E
  simp only [Core.satisfies,expression,Formula.realize_inf,rsignature,Formula.realize_imp,
    univClause,existClause,memReal,Option.elim,and_assoc] at h ⊢
  obtain ⟨_,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,nodes⟩ := h
  refine ⟨sig,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,?_⟩
  intro x hx
  obtain ⟨u,w,hu,node,rest⟩ := nodes x hx
  refine ⟨u,w,hu,?_,rest⟩
  exact nodeLocal _ (some (some (some F))) (some (some (some P))) _ _ _ _ _ _ _ _ _
    tr kf kp hn hl node

omit [Nonempty M] in
theorem fields (tr : Core.transSet E A) (hz : E z A)
    (tree : TreeCode E z a r t v o l n b e) : E n A ∧ E l A := by
  obtain ⟨_,p1,_,p2,_,p3,_,p4,_,p5,_,p6,_,p7,_⟩ := tree
  have h1 := (parts tr hz p1).2
  have h2 := (parts tr h1 p2).2
  have h3 := (parts tr h2 p3).2
  have h4 := (parts tr h3 p4).2
  have h5 := (parts tr h4 p5).2
  obtain ⟨hl,h6⟩ := parts tr h5 p6
  exact ⟨(parts tr h6 p7).1,hl⟩

local notation "up10" x:max => up5 (up5 x)

theorem sentenceLocal (s : α → M) (k F P f p z : α)
    (sig : Ssignature E (s k) (s f) (s p)) (tr : Core.transSet E A)
    (kf : Keeps E A (s F) (s f)) (kp : Keeps E A (s P) (s p))
    (hz : E (s z) A) (h : satisfies E (sentence k F P z) s) :
    satisfies E (sentence k f p z) s := by
  let _ := interpret E
  simp only [Core.satisfies,sentence,Formula.realize_inf,existClause,rTree,Option.elim,and_assoc]
    at h ⊢
  obtain ⟨a,r,t,v,O,l,n,b,e,w,tree,expr,rest⟩ := h
  obtain ⟨hn,hl⟩ := fields tr hz tree
  refine ⟨a,r,t,v,O,l,n,b,e,w,tree,?_,rest⟩
  exact exprLocal _ _ (up10 F) (up10 P) _ _ _ _ _ _ _ _ _ _ _ sig tr kf kp hn hl expr

variable {β : Type}

theorem nodeCongr (s : α → M) (S : β → M) (f p v O l n b x u : α)
    (F P V O' L' N B X U : β) (ef : s f = S F) (ep : s p = S P)
    (ev : s v = S V) (eo : s O = S O') (el : s l = S L') (en : s n = S N)
    (eb : s b = S B) (ex : s x = S X) (eu : s u = S U) :
    satisfies E (Core.Inf.node f p v O l n b x u) s ↔
    satisfies E (Core.Inf.node F P V O' L' N B X U) S := by
  let _ := interpret E
  simp only [Core.satisfies,Core.Inf.node,atomicNode,Core.bijectionOn,Core.subset,Core.ball,
    Core.bex,oneChild,Core.unordered,Core.empty,Formula.realize_inf,Formula.realize_sup,
    Formula.realize_imp,Formula.realize_iff,Formula.realize_not,existClause,univClause,
    rop0,rop1,rop2,rop3,rop4,rop5,rop6,rop7,rop8,rargs,realEval,realGraph,memReal,
    eqReal,Option.elim,ef,ep,ev,eo,el,en,eb,ex,eu]

theorem exprCongr (s : α → M) (S : β → M) (k f p a r t v O l n b e : α)
    (K F P A R T V O' L' N B E' : β) (ek : s k = S K) (ef : s f = S F) (ep : s p = S P)
    (ea : s a = S A) (er : s r = S R) (et : s t = S T)
    (ev : s v = S V) (eo : s O = S O') (el : s l = S L') (en : s n = S N)
    (eb : s b = S B) (ee : s e = S E') :
    satisfies E (expression k f p a r t v O l n b e) s ↔
    satisfies E (expression K F P A R T V O' L' N B E') S := by
  let _ := interpret E
  simp only [Core.satisfies,expression,Core.relationOn,Core.subset,Core.ball,Core.bex,scopeAt,
    Formula.realize_inf,Formula.realize_imp,Formula.realize_sup,existClause,univClause,
    rsignature,rshort,rwf,rOmega,rlayered,rkids,realGraph,realEval,Hartogs.rp,memReal,
    eqReal,rop0,rop7,rop8,Option.elim,ek,ef,ep,ea,er,et,ev,eo,el,en,eb,ee]
  apply and_congr_right'
  refine forall_congr' fun _ => imp_congr Iff.rfl (exists_congr fun _ => exists_congr fun _ => ?_)
  refine and_congr_left' (and_congr_left' (and_congr_left' (and_congr_right' ?_)))
  exact nodeCongr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ef ep ev eo el en eb rfl rfl

theorem sentenceCongr (s : α → M) (S : β → M) (k f p z : α) (K F P Z : β)
    (ek : s k = S K) (ef : s f = S F) (ep : s p = S P) (ez : s z = S Z) :
    satisfies E (sentence k f p z) s ↔ satisfies E (sentence K F P Z) S := by
  let _ := interpret E
  simp only [Core.satisfies,sentence,Core.empty,Formula.realize_inf,Formula.realize_not,
    existClause,univClause,rTree,realEval,memReal,Option.elim,ez]
  iterate 10 (apply exists_congr; intro)
  refine and_congr_left' (and_congr_left' (and_congr_left' (and_congr_right' ?_)))
  exact exprCongr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ek ef ep
    rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem localTheory (tr : Core.transSet E A) (ha : E h A) (sub : setIncl E h B)
    (sig : Ssignature E k f p) (kf : Keeps E A F f) (kp : Keeps E A P p)
    (th : satisfies E (theory (0 : Fin 4) 1 2 3) ![k,F,P,B]) :
    satisfies E (theory (0 : Fin 4) 1 2 3) ![k,f,p,h] := by
  let _ := interpret E
  simp only [Core.satisfies,theory,Formula.realize_inf,rsignature,univClause,
    Formula.realize_imp,memReal,Option.elim] at th ⊢
  refine ⟨sig,?_⟩
  intro z hz
  let s := ![k,F,P,f,p,z]
  have full := (sentenceCongr (E := E) (fun t : Option (Fin 4) => t.elim z ![k,F,P,B]) s
    (some 0) (some 1) (some 2) none 0 1 2 5 rfl rfl rfl rfl).mp (th.2 z (sub z hz))
  have loc := sentenceLocal s 0 1 2 3 4 5 sig tr kf kp (tr h ha z hz) full
  exact (sentenceCongr (E := E) s (fun t : Option (Fin 4) => t.elim z ![k,f,p,h])
    0 3 4 5 (some 0) (some 1) (some 2) none rfl rfl rfl rfl).mp loc

open Hull

theorem localSat (H : modelsZF E) (sf : setIncl E f F)
    (th : satisfies E (theory (0 : Fin 4) 1 2 3) ![k,f,p,h]) (sat : Sat E F P h) :
    Sat E f p h := by
  obtain ⟨d,c,i,j,m,all⟩ := sat
  have hm := modelIff.mp m
  obtain ⟨sig,valid⟩ := typedTheory H ![k,f,p,h] 0 1 2 3 th
  have tot : TotalOn E f d c i :=
    fun _ _ h _ hu => operationTotal hm (extend sf h) hu
  obtain ⟨m,iso,_⟩ := identityIso H d
  obtain ⟨C,I,J,model,matchData⟩ := copyStructure H iso sig tot hm.1 j
  refine ⟨d,C,I,J,modelIff.mpr model,?_⟩
  intro z hz
  obtain ⟨a,r,t,v,O,l,n,b,e,tree,ht,typed⟩ := valid z hz
  exact holdsIff.mpr (trueCopy H matchData tree ht typed (holdsIff.mp (all z hz)))

end Reduct

/-- Every satisfiable short prefix of an already recoded list admits the
required small local model, including all its evaluation witnesses. -/
theorem recodedPrefix (H : modelsZF E) (ac : satisfies E choiceAx default)
    (s : α → M) (k : α) (hi : satisfies E (stronglyInaccessible k) s)
    (hh : hierarchy E R (instanceRel E q params)) (hk : instanceRel E q params (s k) K)
    (ht : graphOn E T (s k)) (hr : isRange E T B) (into : setIncl E B K)
    (th : satisfies E (theory (0 : Fin 4) 1 2 3) ![s k,F,P,B])
    (ha : E a (s k)) (im : Prefix.image E T a h) (sat : Sat E F P h) :
    Prefix.smallModel E (s k) K F P T a := by
  have hK := imageMem H ac s k hi hh hk ht
    (fun x z hx => into z ((hr z).mpr ⟨x,hx⟩)) ha im
  have sub : setIncl E h B := by
    intro z hz
    obtain ⟨x,_,hx⟩ := (im z).mp hz
    exact (hr z).mpr ⟨x,hx⟩
  have cl : Closed E K := by
    let _ := interpret E
    simp only [Core.satisfies,Core.stronglyInaccessible,Core.uncountableRegular,
      Formula.realize_inf] at hi
    obtain ⟨ic,_⟩ := (cofinalRealize E s k k).2.2.mp hi.1.1
    obtain ⟨ik,o,ho,so⟩ := (sizeRealize E s k k).2.2.2.mp ic
    exact closedLevel H hh hk (infiniteInitialLimit E H (s k) o ik ho so)
  obtain ⟨A,ha,tr,hA,_⟩ := cl.common h h hK hK
  have sig : Ssignature E (s k) F P := (Hull.typedTheory H ![s k,F,P,B] 0 1 2 3 th).1
  obtain ⟨f,hf,sf,af,kf⟩ := Reduct.restrictMap H cl ha sig.1
  obtain ⟨p,hp,sp,ap,kp⟩ := Reduct.restrictMap H cl ha sig.2
  have localTh := Reduct.localTheory tr hA sub ⟨af,ap⟩ kf kp th
  exact smallModelOfSat H ac s k hi hh hk im hK hf hp sf sp localTh
    (Reduct.localSat H sf localTh sat)

namespace Recode
open private Arithmetic.chooseInj from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02
open private eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
local notation "w5" => up5 none
local notation "w6" => up5 (some none)
local notation "w7" => up5 (some (some none))
local notation "w8" => up5 (some (some (some none)))
local notation "w9" => up5 (some (some (some (some none))))
local notation "w10" => up5 (up5 none)
local notation "up3" x:max => some (some (some x))
local notation "up4" x:max => some (up3 x)

theorem rangeBound (H : modelsZF E) (ac : satisfies E choiceAx default)
    (hf : graphOn E f a) (hr : isRange E f b) : injectsInto E b a := by
  apply Arithmetic.chooseInj H ac b a (fun y x => graphValue E f x y)
    (Core.eval (some (some 0)) w0 w1) (fun _ : Fin 1 => f)
  · intro x y
    exact realEval _ _ _ _
  · intro y hy
    obtain ⟨x,hx⟩ := (hr y).mp hy
    exact ⟨x,dom hf hx,hx⟩
  · exact fun _ _ _ _ _ hx hy => uniq hf hx hy

def Labels (E : M → M → Prop) (z Y : M) :=
  ∃ a r t v o l n b e, TreeCode E z a r t v o l n b e ∧ isRange E n Y

def labelsForm : Rel 0 :=
  exist (exist (exist (exist (exist (exist (exist (exist (exist
    (codeTree w8 w7 w6 w5 w4 w3 w2 w1 w0 w10 ⊓
      univ ((Core.mem w0 w10).iff (exist (Core.eval w4 w0 w1))))))))))))

theorem rLabels (z Y : M) :
    instanceRel E labelsForm Fin.elim0 z Y ↔ Labels E z Y := by
  let _ := interpret E
  simp only [instanceRel,labelsForm,Core.satisfies,Labels,isRange,existClause,
    Formula.realize_inf,univClause,Formula.realize_iff,memReal,realEval,rTree,Option.elim]

theorem codeBounds (H : modelsZF E) (ac : satisfies E choiceAx default)
    (s : α → M) (k f p z : α) (ik : isInitial E (s k)) (ho : Omega.leastInductive E o)
    (ok : E o (s k)) (reg : isCofinality E (s k) (s k))
    (hs : satisfies E (sentence k f p z) s) :
    ∃ a r t v O l n b e, TreeCode E (s z) a r t v O l n b e ∧
      graphOn E n a ∧ Sshort E (s k) a ∧ Sshort E (s k) v := by
  let _ := interpret E
  simp only [Core.satisfies,sentence,existClause,Formula.realize_inf,rTree,Option.elim,and_assoc] at hs
  obtain ⟨a,r,t,v,O,l,n,b,e,_,tree,expr,_⟩ := hs
  simp only [expression,Formula.realize_inf,existClause,rOmega,rshort,rlayered,realGraph,
    Option.elim,and_assoc] at expr
  obtain ⟨_,sv,_,_,_,_,⟨W,g,hw,lay⟩,_,_,hn,_⟩ := expr
  have ew : W = o := extSet H fun x => ⟨hw.2 o ho.1 x,ho.2 W hw.1 x⟩
  subst W
  exact ⟨a,r,t,v,O,l,n,b,e,tree,hn,depthBound H ac ik ho ok reg lay,sv⟩

/-- One injection works for the operation and relation namespaces. Bounding
all values of n at once also covers unused labels and binding sets. -/
theorem labelMap (H : modelsZF E) (ac : satisfies E choiceAx default)
    (s : α → M) (k f p h : α) (hi : satisfies E (Core.stronglyInaccessible k) s)
    (th : satisfies E (theory k f p h) s) (size : sameSize E (s h) (s k)) :
    ∃ A B m, SisoMap E m A B ∧ setIncl E B (s k) ∧
      ∀ z, E z (s h) → ∀ a r t v O l n b e, TreeCode E z a r t v O l n b e →
        ∀ x y, graphValue E n x y → E y A := by
  let _ := interpret E
  simp only [Core.satisfies,Core.stronglyInaccessible,Formula.realize_inf] at hi
  simp only [Core.uncountableRegular,Formula.realize_inf,Core.bex,existClause,
    memReal,rOmega,Option.elim] at hi
  obtain ⟨inf,cf⟩ := (cofinalRealize E s k k).2.2.mp hi.1.1
  have ik := ((sizeRealize E s k k).2.2.2.mp inf).1
  obtain ⟨o,ok',ho⟩ := hi.1.2
  have ok := ik.1.1 o ok'
  simp only [Core.satisfies,theory,Formula.realize_inf,univClause,
    Formula.realize_imp,memReal,Option.elim] at th
  have codes (z) (hz : E z (s h)) :
      ∃ a r t v O l n b e, TreeCode E z a r t v O l n b e ∧
        graphOn E n a ∧ Sshort E (s k) a ∧ Sshort E (s k) v := by
    exact codeBounds H ac (fun u : Option α => u.elim z s) (some k) (some f) (some p)
      none ik ho ok' cf (th.2 z hz)
  have fn (z) (hz : E z (s h)) : ∃! Y, instanceRel E labelsForm Fin.elim0 z Y := by
    simp only [rLabels]
    obtain ⟨a,r,t,v,O,l,n,b,e,tree,_⟩ := codes z hz
    obtain ⟨Y,hr,un⟩ := existsRange E H n
    refine ⟨Y,⟨a,r,t,v,O,l,n,b,e,tree,hr⟩,?_⟩
    rintro Z ⟨_,_,_,_,_,_,_,_,_,code,hZ⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := Hull.treeUnique H tree code
    exact un Z hZ
  obtain ⟨g,⟨hg,vals⟩,_⟩ := exactGraph E H labelsForm Fin.elim0 (s h) fn
  simp only [rLabels] at vals
  obtain ⟨A,hA,small⟩ := boundedUnion E H ac (s k) o ik ho ok (s h) g hg
    (sizeInjections H size).1 (by
      intro z Y hY
      obtain ⟨hz,_,_,_,_,_,_,_,_,_,code,hr⟩ := (vals z Y).mp hY
      obtain ⟨a,r,t,v,O,l,n,b,e,tree,hn,⟨m,cm,hm⟩,_⟩ := codes z hz
      obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := Hull.treeUnique H tree code
      exact injectionTrans H (rangeBound H ac hn hr)
        (injectionTrans H (sizeInjections H cm.2.1).1 (inclusionInjection H (ik.1.1 m hm))))
  obtain ⟨m,hm,into,inj⟩ := small
  obtain ⟨B,hB,_⟩ := existsRange E H m
  refine ⟨A,B,m,⟨hm,hB,fun _ _ _ h => inj _ _ _ h.1 h.2⟩,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx⟩ := (hB y).mp hy
    exact into x y hx
  intro z hz a r t v O l n b e tree x y hy
  obtain ⟨Y,hr,_⟩ := existsRange E H n
  exact (hA y).mpr ⟨z,Y,(vals z Y).mpr ⟨hz,a,r,t,v,O,l,n,b,e,tree,hr⟩,
    (hr y).mpr ⟨x,hy⟩⟩

variable {m₀ I J C : M}

/-- Rename keys and omit keys outside the source of the partial bijection. -/
def Push (E : M → M → Prop) (m f F : M) :=
  ∀ y h, graphValue E F y h ↔ ∃ x, graphValue E m x y ∧ graphValue E f x h

def SameAt (E : M → M → Prop) (m f F : M) :=
  ∀ x y, graphValue E m x y → ∀ h, graphValue E f x h ↔ graphValue E F y h

omit [Nonempty M] in
theorem Push.same (hm : SisoMap E m₀ A B) (push : Push E m₀ f F) : SameAt E m₀ f F := by
  intro x y xy h
  rw [push]
  constructor
  · exact fun hx => ⟨x,xy,hx⟩
  · rintro ⟨z,zy,hz⟩
    cases hm.left xy zy
    exact hz

theorem pushExists (H : modelsZF E) (hm : SisoMap E m₀ A B) (hf : graphOn E f a) :
    ∃ F b, graphOn E F b ∧ Push E m₀ f F := by
  obtain ⟨r,_,rev⟩ := invert H hm
  obtain ⟨F,hF,_⟩ := existsComposite E H r f
  obtain ⟨b,hb,_⟩ := existsDomain E H F
  have push : Push E m₀ f F := by
    intro y h
    constructor
    · rintro ⟨p,hp,hq⟩
      obtain ⟨Y,x,t,yx,xt,p'⟩ := (hF p).mp hp
      obtain ⟨rfl,rfl⟩ := Arithmetic.coords H hq p'
      exact ⟨x,(rev y x).mp yx,xt⟩
    · rintro ⟨x,xy,xh⟩
      obtain ⟨p,hp,_⟩ := pairExists E H y h
      exact ⟨p,(hF p).mpr ⟨y,x,h,(rev y x).mpr xy,xh,hp⟩,hp⟩
  refine ⟨F,b,⟨⟨hb,?_⟩,?_⟩,push⟩
  · intro y hy
    obtain ⟨h,yh⟩ := (hb y).mp hy
    obtain ⟨x,xy,xh⟩ := (push y h).mp yh
    exact ⟨h,yh,fun t yt => uniq hf ((push.same hm x y xy t).mpr yt) xh⟩
  · intro p hp
    obtain ⟨y,_,h,_,_,pair⟩ := (hF p).mp hp
    exact ⟨y,(hb y).mpr ⟨h,p,hp,pair⟩,h,pair⟩

theorem pushArity (H : modelsZF E) (hm : SisoMap E m₀ A B) (ar : SarityMap E k f) :
    ∃ F, SarityMap E k F ∧ Push E m₀ f F := by
  obtain ⟨a,hf,into⟩ := ar
  obtain ⟨F,b,hF,push⟩ := pushExists H hm hf
  refine ⟨F,⟨b,hF,?_⟩,push⟩
  intro y h hy
  obtain ⟨x,_,hx⟩ := (push y h).mp hy
  exact into x h hx

theorem pushPart (H : modelsZF E) (hm : SisoMap E m₀ A B) (sf : SameAt E m₀ f F)
    (hi : Spart E f i) : ∃ I, Spart E F I ∧ Push E m₀ i I := by
  obtain ⟨a,gi,sub⟩ := hi
  obtain ⟨I,b,gI,push⟩ := pushExists H hm gi
  refine ⟨I,⟨b,gI,?_⟩,push⟩
  intro y hy
  obtain ⟨g,hg,_⟩ := gI.1.2 y hy
  obtain ⟨x,xy,xg⟩ := (push y g).mp hg
  obtain ⟨t,xt⟩ := sub x (dom gi xg)
  exact ⟨t,(sf x y xy t).mp xt⟩

theorem pushModel (H : modelsZF E) (hm : SisoMap E m₀ A B)
    (sf : SameAt E m₀ f F) (sp : SameAt E m₀ p P)
    (model : Prefix.model E f p d c i j) :
    ∃ I J, Prefix.model E F P d c I J ∧ SameAt E m₀ i I ∧ SameAt E m₀ j J := by
  obtain ⟨hc,hi,hj,op,pred⟩ := Hull.modelIff.mp model
  obtain ⟨I,hI,pi⟩ := pushPart H hm sf hi
  obtain ⟨J,hJ,pj⟩ := pushPart H hm sp hj
  refine ⟨I,J,Hull.modelIff.mpr ⟨hc,hI,hJ,?_,?_⟩,pi.same hm,pj.same hm⟩
  · rintro y h g ⟨yh,yg⟩
    obtain ⟨x,xy,xg⟩ := (pi y g).mp yg
    exact op x h g ⟨(sf x y xy h).mpr yh,xg⟩
  · rintro y h g ⟨yh,yg⟩
    obtain ⟨x,xy,xg⟩ := (pj y g).mp yg
    exact pred x h g ⟨(sp x y xy h).mpr yh,xg⟩

open private Arithmetic.uniform from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02

def sameForm (m f F : α) :=
  univ (univ ((Core.eval (some (some m)) w1 w0).imp
    (univ ((Core.eval (up3 f) w2 w0).iff (Core.eval (up3 F) w1 w0)))))

theorem rSame (m f F : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (sameForm m f F) s ↔
    SameAt E (s m) (s f) (s F) := by
  let _ := interpret E
  simp only [sameForm,SameAt,univClause,Formula.realize_imp,Formula.realize_iff,realEval,Option.elim]

def Equivalent (E : M → M → Prop) (m z Z : M) :=
  ∀ d c i j I J, SameAt E m i I → SameAt E m j J →
    (TrueCode E z d c i j ↔ TrueCode E Z d c I J)

local notation "up6" x:max => some (up5 x)

def equivalentForm (m z Z : α) :=
  univ (univ (univ (univ (univ (univ ((sameForm (up6 m) w3 w1).imp
    ((sameForm (up6 m) w2 w0).imp
      ((trueIn (up6 z) w5 w4 w3 w2).iff (trueIn (up6 Z) w5 w4 w1 w0)))))))))

theorem rEquivalent (m z Z : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (equivalentForm m z Z) s ↔
    Equivalent E (s m) (s z) (s Z) := by
  let _ := interpret E
  simp only [equivalentForm,Equivalent,univClause,Formula.realize_imp,Formula.realize_iff,
    rSame,rTrue,Option.elim]

def SentenceAt (E : M → M → Prop) (k f p z : M) :=
  satisfies E (sentence (0 : Fin 4) 1 2 3) ![k,f,p,z]

theorem rSentence (k f p z : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (sentence k f p z) s ↔
    SentenceAt E (s k) (s f) (s p) (s z) :=
  Reduct.sentenceCongr s ![s k,s f,s p,s z] k f p z 0 1 2 3 rfl rfl rfl rfl

theorem rTheory (k f p h : α) (s : α → M) :
    satisfies E (theory k f p h) s ↔ Ssignature E (s k) (s f) (s p) ∧
      ∀ z, E z (s h) → SentenceAt E (s k) (s f) (s p) z := by
  let _ := interpret E
  simp only [Core.satisfies,theory,Formula.realize_inf,rsignature,univClause,
    Formula.realize_imp,memReal,rSentence,Option.elim]

/-- Choice takes place in the model. The defining relation quantifies over
interpretations to retain the entire truth pattern for all corresponding
sparse tables at once. -/
theorem chooseList (H : modelsZF E) (ac : satisfies E choiceAx default)
    (ht : graphOn E T k) (hr : isRange E T h)
    (sig : Ssignature E k F P)
    (each : ∀ z, E z h → ∃ Z, E Z K ∧ SentenceAt E k F P Z ∧ Equivalent E m₀ z Z) :
    ∃ U B, graphOn E U k ∧ isRange E U B ∧ setIncl E B K ∧
      satisfies E (theory (0 : Fin 4) 1 2 3) ![k,F,P,B] ∧
      ∀ x z Z, graphValue E T x z → graphValue E U x Z → Equivalent E m₀ z Z := by
  let R (x Z : M) := SentenceAt E k F P Z ∧ ∃ z, graphValue E T x z ∧ Equivalent E m₀ z Z
  let φ : Rel 5 :=
    sentence (some (some 0)) (some (some 1)) (some (some 2)) w0 ⊓
    exist (Core.eval (up3 3) w2 w0 ⊓ equivalentForm (up3 4) w0 w1)
  obtain ⟨U,hu,vals⟩ := Arithmetic.uniform H ac k K R φ ![k,F,P,T,m₀] (by
    intro x Z
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,φ,R,Formula.realize_inf,rSentence,existClause,
      realEval,rEquivalent,Option.elim]
    rfl) (by
      intro x hx
      obtain ⟨z,hz,_⟩ := ht.1.2 x hx
      obtain ⟨Z,hZ,valid,eq⟩ := each z ((hr z).mpr ⟨x,hz⟩)
      exact ⟨Z,hZ,valid,z,hz,eq⟩)
  obtain ⟨B,hr',_⟩ := existsRange E H U
  refine ⟨U,B,hu,hr',?_,(rTheory _ _ _ _ _).mpr ⟨sig,?_⟩,?_⟩
  · intro Z hZ
    obtain ⟨x,hx⟩ := (hr' Z).mp hZ
    exact (vals x Z hx).1
  · intro Z hZ
    obtain ⟨x,hx⟩ := (hr' Z).mp hZ
    exact (vals x Z hx).2.1
  · intro x z Z hx hX
    obtain ⟨_,_,t,ht',eq⟩ := vals x Z hX
    cases uniq ht hx ht'
    exact eq

theorem listTransport (H : modelsZF E) (hm : SisoMap E m₀ A B)
    (sf : SameAt E m₀ f F) (sp : SameAt E m₀ p P)
    (eq : ∀ x z Z, graphValue E T x z → graphValue E U x Z → Equivalent E m₀ z Z) :
    Prefix.transports E f p T F P U ∧ Prefix.transports E F P U f p T := by
  constructor
  · intro d c i j model
    obtain ⟨I,J,hI,si,sj⟩ := pushModel H hm sf sp model
    exact ⟨I,J,hI,fun x z Z hx hX =>
      Hull.holdsIff.trans ((eq x z Z hx hX d c i j I J si sj).trans Hull.holdsIff.symm)⟩
  · intro d c I J model
    obtain ⟨r,hr,rev⟩ := invert H hm
    obtain ⟨i,j,hi,si,sj⟩ := pushModel H hr
      (show SameAt E r F f from fun y x h t => (sf x y ((rev y x).mp h) t).symm)
      (show SameAt E r P p from fun y x h t => (sp x y ((rev y x).mp h) t).symm) model
    refine ⟨i,j,hi,?_⟩
    intro x Z z hX hx
    have e := eq x z Z hx hX d c i j I J
      (fun a b h t => (si b a ((rev b a).mpr h) t).symm)
      (fun a b h t => (sj b a ((rev b a).mpr h) t).symm)
    exact Hull.holdsIff.trans (e.symm.trans Hull.holdsIff.symm)

/-- Separate the purely local change of syntax from collecting a list and
from the downward model construction. -/
def LocalCoding (E : M → M → Prop) (k K : M) :=
  ∀ f p F P A B m, SisoMap E m A B → setIncl E B k →
    Ssignature E k F P → SameAt E m f F → SameAt E m p P →
    ∀ z, SentenceAt E k f p z →
      (∀ a r t v O l n b e, TreeCode E z a r t v O l n b e →
        ∀ x y, graphValue E n x y → E y A) →
      ∃ Z, E Z K ∧ SentenceAt E k F P Z ∧ Equivalent E m z Z

theorem assemble (code : ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
    satisfies E choiceAx default → ∀ {α : Type} (s : α → M) (k : α),
    satisfies E (stronglyInaccessible k) s → ∀ {n} (q : Rel n) (u : Fin n → M) (R : M → M → Prop),
    hierarchy E R (instanceRel E q u) → ∀ K, instanceRel E q u (s k) K → LocalCoding E (s k) K) :
    Specs.JointFoundations.FND02.smallPrefixes_type.{w} := by
  intro M _ E H ac α s k f p h hi th eq loc n q u R hh K hk
  have size := (sizeRealize E s h k).1.mp eq
  obtain ⟨T,ht,hr,inj⟩ := enumerate H size
  obtain ⟨A,B,m,hm,sub,labels⟩ := labelMap H ac s k f p h hi th size
  obtain ⟨sig,valid⟩ := (rTheory k f p h s).mp th
  obtain ⟨F,af,pf⟩ := pushArity H hm sig.1
  obtain ⟨P,ap,pp⟩ := pushArity H hm sig.2
  obtain ⟨U,L',hu,ru,inK,theory',same⟩ := chooseList H ac ht hr ⟨af,ap⟩
    (fun z hz => code E H ac s k hi q u R hh K hk (s f) (s p) F P A B m hm sub
      ⟨af,ap⟩ (pf.same hm) (pp.same hm) z (valid z hz) (labels z hz))
  obtain ⟨toNew,toOld⟩ := listTransport H hm (pf.same hm) (pp.same hm) same
  refine ⟨T,F,P,U,L',ht,hr,inj,hu,ru,inK,?_,theory',toNew,toOld,?_,?_⟩
  · rintro x t (hF|hP)
    · obtain ⟨_,hx,_⟩ := (pf x t).mp hF
      exact sub x (hm.into hx)
    · obtain ⟨_,hx,_⟩ := (pp x t).mp hP
      exact sub x (hm.into hx)
  · simp only [Core.satisfies,rSat]
    exact ⟨transportSat ht hr ru toNew hu,transportSat hu ru hr toOld ht⟩
  · intro β hβ
    obtain ⟨Y,im⟩ := imageExists H T β
    obtain ⟨Z,im'⟩ := imageExists H U β
    have sat := shortPrefixSat H ac s k f p h (hh.2.1 _ _ hk) loc ht hr inj hβ im
    exact recodedPrefix H ac s k hi hh hk hu ru inK theory' hβ im'
      (transportImage ht hu im im' toNew sat)

variable {g O L' N R' X Y Z s S q' Q' : M}

omit [Nonempty M] in
theorem imageIff (hm : SisoMap E m₀ a A) (im : Prefix.image E m₀ s S)
    (xy : graphValue E m₀ x X) : E X S ↔ E x s := by
  rw [im]
  constructor
  · rintro ⟨y,hy,hY⟩
    exact hm.left hY xy ▸ hy
  · exact fun hx => ⟨x,hx,xy⟩

omit [Nonempty M] in
theorem imageSub (hm : SisoMap E m₀ a A) (im : Prefix.image E m₀ s S) :
    setIncl E S A := by
  intro y hy
  obtain ⟨_,_,h⟩ := (im y).mp hy
  exact hm.into h

def Edges (E : M → M → Prop) (m r R' : M) :=
  ∀ x X y Y, graphValue E m x X → graphValue E m y Y →
    (graphValue E r x y ↔ graphValue E R' X Y)

def Listed (E : M → M → Prop) (m q Q : M) :=
  ∀ i X, graphValue E Q i X ↔ ∃ x, graphValue E q i x ∧ graphValue E m x X

/-- Isomorphism on occurrences after transporting all variable and symbol names.
Only application and equality nodes read the ordered argument field. -/
structure Reindexed (E : M → M → Prop) (m a A r R' o O l L' n N : M) : Prop where
  iso : SisoMap E m a A
  edges : Edges E m r R'
  tags : SameAt E m o O
  names : SameAt E m n N
  leftArgs : graphOn E l a
  rightArgs : graphOn E L' A
  atomic : ∀ x X, graphValue E m x X → (Sop1 E o x ∨ Sop2 E o x) →
    ∃ h q Q, Sargs E l x h q ∧ Sargs E L' X h Q ∧ Listed E m q Q ∧
      ∀ i y, graphValue E q i y → E y a
  equal : ∀ x X, graphValue E m x X → Sop3 E o x →
    ∃ y z Y Z, Sargs E l x y z ∧ Sargs E L' X Y Z ∧ graphValue E m y Y ∧ graphValue E m z Z

omit [Nonempty M] in
theorem tagIff (same : SameAt E m₀ o O) (hx : graphValue E m₀ x X) (k : ℕ) :
    (∃ z, Num E k z ∧ Stag E o x z) ↔ ∃ z, Num E k z ∧ Stag E O X z :=
  exists_congr fun z => and_congr_right' (same x X hx z)

omit [Nonempty M] in
theorem readIff (same : SameAt E m₀ g G) (hx : graphValue E m₀ x X) :
    SreadAt E g x T y ↔ SreadAt E G X T y :=
  exists_congr fun u => and_congr_left' (same x X hx u)

omit [Nonempty M] in
theorem listedInputs (iso : SisoMap E m₀ a A) (same : SameAt E m₀ g G)
    (list : Listed E m₀ q' Q') (sub : ∀ i y, graphValue E q' i y → E y a) :
    Sinputs E g T h q' d u ↔ Sinputs E G T h Q' d u := by
  refine and_congr_right' ⟨?_,?_⟩
  · rintro feed i Y z ⟨hY,hz⟩
    obtain ⟨y,hy,my⟩ := (list i Y).mp hY
    exact (readIff same my).mp (feed i y z ⟨hy,hz⟩)
  · rintro feed i y z ⟨hy,hz⟩
    obtain ⟨Y,my,_⟩ := iso.1.1.2 y (sub i y hy)
    exact (readIff same my).mpr (feed i Y z ⟨(list i Y).mpr ⟨y,hy,my⟩,hz⟩)

theorem atomicIff (H : modelsZF E) (re : Reindexed E m₀ a A r R' o O l L' n N)
    (same : SameAt E m₀ g G) (hx : graphValue E m₀ x X) (tag : Sop1 E o x ∨ Sop2 E o x)
    (P : M → M → Prop) :
    (∃ h q u t, Sargs E l x h q ∧ Sinputs E g T h q d u ∧ graphValue E n x t ∧ P t u) ↔
    (∃ h q u t, Sargs E L' X h q ∧ Sinputs E G T h q d u ∧ graphValue E N X t ∧ P t u) := by
  obtain ⟨h,q,Q,ar,ar',list,sub⟩ := re.atomic x X hx tag
  constructor
  · rintro ⟨h',q',u,t,args,inp,name,op⟩
    obtain ⟨rfl,rfl⟩ := Hull.argsUnique H re.leftArgs ar args
    exact ⟨h,Q,u,t,ar',(listedInputs re.iso same list sub).mp inp,
      (re.names x X hx t).mp name,op⟩
  · rintro ⟨h',q',u,t,args,inp,name,op⟩
    obtain ⟨rfl,rfl⟩ := Hull.argsUnique H re.rightArgs ar' args
    exact ⟨h,q,u,t,ar,(listedInputs re.iso same list sub).mpr inp,
      (re.names x X hx t).mpr name,op⟩

theorem reindexClause (H : modelsZF E) (re : Reindexed E m₀ a A r R' o O l L' n N)
    (push : Push E m₀ g G) (sub : ∀ t u, graphValue E g t u → E t a)
    (hx : graphValue E m₀ x X) :
    Sclause E o l n d c i j b x g T y ↔ Sclause E O L' N d c i j b X G T y := by
  have same := push.same re.iso
  have holds (U) : (∃ z, SholdsAt E g z U) ↔ ∃ Z, SholdsAt E G Z U := by
    constructor
    · rintro ⟨z,v,w,hw,hv⟩
      obtain ⟨Z,hZ,_⟩ := re.iso.1.1.2 z (sub z w hw)
      exact ⟨Z,v,w,(same z Z hZ w).mp hw,hv⟩
    · rintro ⟨Z,v,w,hw,hv⟩
      obtain ⟨z,hz,h⟩ := (push Z w).mp hw
      exact ⟨z,v,w,h,hv⟩
  have var (U) : Svariant E n x T U ↔ Svariant E N X T U :=
    exists_congr fun t => and_congr_left' (re.names x X hx t)
  have tag := tagIff re.tags hx
  unfold Sclause
  refine or_congr (and_congr (tag 0) (exists_congr fun z => and_congr_left' (re.names x X hx z)))
    (or_congr ?_ (or_congr ?_ (or_congr ?_ (or_congr (and_congr (tag 4) (not_congr (holds T)))
      (or_congr (and_congr (tag 5) ?_) (or_congr (and_congr (tag 6) (holds T))
        (or_congr (and_congr (tag 7) ?_) (and_congr (tag 8) ?_))))))))
  · rw [← show Sop1 E o x ↔ Sop1 E O X from tag 1]
    exact and_congr_right fun h => atomicIff H re same hx (.inl h)
      (T := T) (d := d) (fun s u => Soperation E i c s u y)
  · rw [← show Sop2 E o x ↔ Sop2 E O X from tag 2]
    exact and_congr_right fun h => atomicIff H re same hx (.inr h)
      (T := T) (d := d) (Spredicate E j)
  · rw [← show Sop3 E o x ↔ Sop3 E O X from tag 3]
    apply and_congr_right
    intro h
    obtain ⟨u,v,U,V,ar,ar',mu,mv⟩ := re.equal x X hx h
    constructor
    · rintro ⟨_,_,z,args,hu,hv⟩
      obtain ⟨rfl,rfl⟩ := Hull.argsUnique H re.leftArgs ar args
      exact ⟨U,V,z,ar',(readIff same mu).mp hu,(readIff same mv).mp hv⟩
    · rintro ⟨_,_,z,args,hu,hv⟩
      obtain ⟨rfl,rfl⟩ := Hull.argsUnique H re.rightArgs ar' args
      exact ⟨u,v,z,ar,(readIff same mu).mpr hu,(readIff same mv).mpr hv⟩
  · constructor
    · rintro all Z ⟨w,hw⟩
      obtain ⟨z,hz,h⟩ := (push Z w).mp hw
      exact (exists_congr fun _ => readIff same hz).mp (all z ⟨w,h⟩)
    · rintro all z ⟨w,h⟩
      obtain ⟨Z,hz,_⟩ := re.iso.1.1.2 z (sub z w h)
      exact (exists_congr fun _ => readIff same hz).mpr (all Z ⟨w,(same z Z hz w).mp h⟩)
  · exact exists_congr fun u => and_congr_right' (and_congr (var u) (holds u))
  · exact forall_congr' fun u => imp_congr (and_congr_right' (var u)) (holds u)

theorem pushTotal (H : modelsZF E) (hm : SisoMap E m₀ a A) (hf : graphOn E f a) :
    ∃ F, graphOn E F A ∧ Push E m₀ f F := by
  obtain ⟨F,b,hF,push⟩ := pushExists H hm hf
  have e : b = A := by
    apply extSet H
    intro X
    rw [hF.1.1,hm.2.1]
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨x,hx,_⟩ := (push X y).mp hy
      exact ⟨x,hx⟩
    · rintro ⟨x,hx⟩
      obtain ⟨y,hy,_⟩ := hf.1.2 x (dom hm.1 hx)
      exact ⟨y,(push X y).mpr ⟨x,hx,hy⟩⟩
  exact ⟨F,e ▸ hF,push⟩

omit [Nonempty M] in
theorem kidsMap (hm : SisoMap E m₀ a A) (edges : Edges E m₀ r R')
    (hx : graphValue E m₀ x X) (hs : Skids E a r x s) (im : Prefix.image E m₀ s S) :
    Skids E A R' X S := by
  intro Y
  constructor
  · intro hY
    obtain ⟨y,hy,my⟩ := (im Y).mp hY
    exact ⟨hm.into my,(edges y Y x X my hx).mp ((hs y).mp hy).2⟩
  · rintro ⟨hY,edge⟩
    obtain ⟨y,my⟩ := (hm.2.1 Y).mp hY
    exact (im Y).mpr ⟨y,(hs y).mpr ⟨dom hm.1 my,(edges y Y x X my hx).mpr edge⟩,my⟩

theorem pushRestrict (H : modelsZF E) (hm : SisoMap E m₀ a A) (im : Prefix.image E m₀ s S)
    (push : Push E m₀ f F) (hg : isRestriction E f s g) (hG : isRestriction E F S G) :
    Push E m₀ g G := by
  intro X y
  rw [restrictedValue H hG,push]
  constructor
  · rintro ⟨hs,_,mx,hx⟩
    exact ⟨_,mx,(restrictedValue H hg _ _).mpr ⟨(imageIff hm im mx).mp hs,hx⟩⟩
  · rintro ⟨x,mx,hx⟩
    obtain ⟨hs,h⟩ := (restrictedValue H hg x y).mp hx
    exact ⟨(imageIff hm im mx).mpr hs,x,mx,h⟩

theorem reindexEval (H : modelsZF E) (re : Reindexed E m₀ a A r R' o O l L' n N)
    (ev : Sevaluation E a r o l n v d c i j f) :
    ∃ F, Sevaluation E A R' O L' N v d c i j F ∧ SameAt E m₀ f F := by
  obtain ⟨B,W,hb,hw,tab⟩ := ev
  obtain ⟨F,hF,push⟩ := pushTotal H re.iso tab.1
  refine ⟨F,⟨B,W,hb,hw,hF,?_⟩,push.same re.iso⟩
  intro X hX
  obtain ⟨x,hx⟩ := (re.iso.2.1 X).mp hX
  obtain ⟨s,g,u,hs,hg,hu,step⟩ := tab.2 x (dom re.iso.1 hx)
  obtain ⟨S,im⟩ := imageExists H m₀ s
  obtain ⟨G,hG,_⟩ := existsRestriction E H F S
  have child := pushRestrict H re.iso im push hg hG
  have sub (t y) (h : graphValue E g t y) : E t a :=
    dom tab.1 ((restrictedValue H hg t y).mp h).2
  refine ⟨S,G,u,kidsMap re.iso re.edges hx hs im,hG,(push.same re.iso x X hx u).mp hu,?_⟩
  intro z
  refine (step z).trans (and_congr_right' (exists_congr fun T =>
    exists_congr fun y => and_congr_right' ?_))
  exact reindexClause H re child sub hx

theorem truthCodeIff (H : modelsZF E) (tree : TreeCode E z a r t v o l n b e)
    (wf : Swf E a r) (ev : Sevaluation E a r o l n v d c i j f) :
    TrueCode E z d c i j ↔ ∃ T, SholdsAt E f t T := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,g,code,eval,h⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := Hull.treeUnique H tree code
    cases (evalExists H wf o l n v d c i j).unique ev eval
    exact h
  · exact fun h => ⟨a,r,t,v,o,l,n,b,e,f,tree,ev,h⟩

theorem renameTruth (H : modelsZF E) (wf : Swf E a r) (ht : E t a)
    (ren : SrenameData E a o l n N v B p m₀ d D c C i I j J)
    (ev : Sevaluation E a r o l n v d c i j f)
    (ev' : Sevaluation E a r o l N B D C I J F) :
    (∃ T, SholdsAt E f t T) ↔ ∃ U, SholdsAt E F t U := by
  obtain ⟨b,hb,_⟩ := tuples H v d
  obtain ⟨b',hb',_⟩ := tuples H B D
  have eq := compareEvaluations H wf ren hb hb' ev ev' t ht
  obtain ⟨u,w,hu,hw,tab⟩ := ev
  obtain ⟨U,W,hU,hW,tab'⟩ := ev'
  constructor
  · rintro ⟨T,h⟩
    have tu := (hu T).mp (validInput H hw tab h)
    obtain ⟨V,tv,al⟩ := forward H ren.1 ren.2.1 tu
    obtain ⟨y,hy⟩ := h
    obtain ⟨Y,my,_⟩ := ren.2.1.1.1.2 y (bounded H hw tab t T y hy)
    exact ⟨V,Y,(eq T V y Y ⟨(hb T).mpr tu,(hb' V).mpr tv,al,my⟩).mp hy⟩
  · rintro ⟨V,h⟩
    have tv := (hU V).mp (validInput H hW tab' h)
    obtain ⟨T,tu,al⟩ := backward H ren.1 ren.2.1 tv
    obtain ⟨Y,hY⟩ := h
    obtain ⟨y,my⟩ := (ren.2.1.2.1 Y).mp (bounded H hW tab' t V Y hY)
    exact ⟨T,y,(eq T V y Y ⟨(hb T).mpr tu,(hb' V).mpr tv,al,my⟩).mpr hY⟩

variable {m₁ V' : M}

structure Names (E : M → M → Prop) (m p a o n N v V : M) : Prop where
  iso : SisoMap E p v V
  old : graphOn E n a
  new : graphOn E N a
  variableAt : ∀ x, E x a → Sop0 E o x → SvarMatch E p n N x
  blockAt : ∀ x, E x a → Sop7 E o x ∨ Sop8 E o x → SblockMatch E p n N x
  symbolAt : ∀ x s S, E x a → Sop1 E o x ∨ Sop2 E o x →
    graphValue E n x s → graphValue E N x S → graphValue E m s S

theorem matchNames (H : modelsZF E) (names : Names E m₀ p a o n N v V')
    (si : SameAt E m₀ i I) (sj : SameAt E m₀ j J) (d c l : M) :
    ∃ m, SrenameData E a o l n N v V' p m d d c c i I j J := by
  obtain ⟨m,iso,idm⟩ := Hull.identityIso H d
  refine ⟨m,names.iso,iso,names.old,names.new,fun x hx =>
    ⟨names.variableAt x hx,names.blockAt x hx,?_⟩⟩
  rintro h q t T ⟨_,ht,hT⟩
  have unique (u U) (hu : Stuple E h d u) (hU : Stuple E h d U)
      (mU : Smatched E m u U) : u = U :=
    Hull.matchUnique H iso hU.1 hu hU mU (fun z y hy =>
      ⟨y,hy,(idm y y).mpr ⟨hU.2 z y hy,rfl⟩⟩)
  constructor
  · rintro tag u U y Y ⟨hu,hU,mU,my⟩
    cases unique u U hu hU mU
    cases ((idm y Y).mp my).2
    have eq := si t T (names.symbolAt x t T hx (.inl tag) ht hT)
    simp only [Soperation,eq]
  · rintro tag u U ⟨hu,hU,mU⟩
    cases unique u U hu hU mU
    have eq := sj t T (names.symbolAt x t T hx (.inr tag) ht hT)
    simp only [Spredicate,eq]

theorem equivalentOf (H : modelsZF E)
    (tree : TreeCode E z a r t v o l n b e) (wf : Swf E a r) (ht : E t a)
    (code : TreeCode E Z A R' T V' O L' N B Y) (wf' : Swf E A R')
    (mt : graphValue E m₁ t T) (names : Names E m₀ p a o n U v V')
    (re : Reindexed E m₁ a A r R' o O l L' U N) : Equivalent E m₀ z Z := by
  intro d c i j I J si sj
  obtain ⟨m,ren⟩ := matchNames H names si sj d c l
  obtain ⟨f,ev,_⟩ := evalExists H wf o l n v d c i j
  obtain ⟨g,ev',_⟩ := evalExists H wf o l U V' d c I J
  obtain ⟨G,ev'',same⟩ := reindexEval H re ev'
  rw [truthCodeIff H tree wf ev,truthCodeIff H code wf' ev'',renameTruth H wf ht ren ev ev']
  exact exists_congr fun _ => exists_congr fun _ => readIff same mt

/-- Rank bounds needed in the local construction. -/
structure World (E : M → M → Prop) (k K : M) : Prop where
  closed : Closed E K
  ords : setIncl E k K
  omega : ∃ w, Omega.leastInductive E w ∧ E w k
  maps : ∀ a f, E a k → graphOn E f a → (∀ x y, graphValue E f x y → E y K) → E f K

omit [Nonempty M] in
theorem mapMem (cl : Closed E K) (ha : E a K) (hb : E b K) (hf : graphOn E f a)
    (into : ∀ x y, graphValue E f x y → E y b) : E f K := by
  obtain ⟨C,hC,pair⟩ := cl.pairs ha hb
  apply cl.sub hC
  intro t ht
  obtain ⟨x,hx,y,hy⟩ := hf.2 t ht
  exact pair x y t hx (into x y ⟨t,ht,hy⟩) hy

theorem worldOf (H : modelsZF E) (ac : satisfies E choiceAx default)
    (s : α → M) (k : α) (hi : satisfies E (stronglyInaccessible k) s)
    (hh : hierarchy E R (instanceRel E q params)) (hk : instanceRel E q params (s k) K) :
    World E (s k) K := by
  have incl := ordinalsInLevel H hh hk (rankSizes E H ac s k hi q params R hh).1
  have prop := hi
  let _ := interpret E
  simp only [Core.satisfies,Core.stronglyInaccessible,Core.uncountableRegular,
    Formula.realize_inf,Core.bex,existClause,memReal,rOmega,Option.elim] at prop
  obtain ⟨inf,_⟩ := (cofinalRealize E s k k).2.2.mp prop.1.1
  have ik := ((sizeRealize E s k k).2.2.2.mp inf).1
  obtain ⟨o,ok,ho⟩ := prop.1.2
  have cl := closedLevel H hh hk (infiniteInitialLimit E H _ o ik ho (ik.1.1 o ok))
  refine ⟨cl,incl,⟨o,ho,ok⟩,?_⟩
  intro a f ha hf into
  obtain ⟨b,hb⟩ := imageExists H f a
  have bk := imageMemOn H ac s k hi hh hk hf (fun _ h => h) into ha hb
  exact mapMem cl (incl a ha) bk hf fun x y h => (hb y).mpr ⟨x,dom hf h,h⟩

omit [Nonempty M] in
theorem pairMem (cl : Closed E K) (hx : E x K) (hy : E y K) (hp : kuratowski E x y z) :
    E z K := by
  obtain ⟨A,ha,_,xa,ya⟩ := cl.common x y hx hy
  obtain ⟨B,hb,pair⟩ := cl.pairs ha ha
  exact cl.trans B hb z (pair x y z xa ya hp)

theorem treeExists (H : modelsZF E) (cl : Closed E K)
    (ha : E a K) (hr : E r K) (ht : E t K) (hv : E v K) (ho : E o K)
    (hl : E l K) (hn : E n K) (hb : E b K) (he : E e K) :
    ∃ z, E z K ∧ TreeCode E z a r t v o l n b e := by
  obtain ⟨z₇,h7,_⟩ := pairExists E H b e
  obtain ⟨z₆,h6,_⟩ := pairExists E H n z₇
  obtain ⟨z₅,h5,_⟩ := pairExists E H l z₆
  obtain ⟨z₄,h4,_⟩ := pairExists E H o z₅
  obtain ⟨z₃,h3,_⟩ := pairExists E H v z₄
  obtain ⟨z₂,h2,_⟩ := pairExists E H t z₃
  obtain ⟨z₁,h1,_⟩ := pairExists E H r z₂
  obtain ⟨z,h0,_⟩ := pairExists E H a z₁
  exact ⟨z,pairMem cl ha (pairMem cl hr (pairMem cl ht (pairMem cl hv (pairMem cl ho
    (pairMem cl hl (pairMem cl hn (pairMem cl hb he h7) h6) h5) h4) h3) h2) h1) h0,
    z₁,h0,z₂,h1,z₃,h2,z₄,h3,z₅,h4,z₆,h5,z₇,h6,h7⟩

theorem smallIso (H : modelsZF E) (sm : Sshort E k a) :
    ∃ A m, E A k ∧ SisoMap E m a A ∧ Sshort E k A := by
  obtain ⟨A,card,hA⟩ := sm
  obtain ⟨m,hm,rg,inj⟩ := card.2.1
  refine ⟨A,m,hA,⟨hm,rg,fun _ _ _ h => inj _ _ _ h.1 h.2⟩,A,?_,hA⟩
  exact selfCard H (cardInitial H card)

def InternalEdges (E : M → M → Prop) (A r : M) :=
  ∀ p, E p r → ∃ x, E x A ∧ ∃ y, E y A ∧ kuratowski E x y p

def SingleParent (E : M → M → Prop) (r : M) :=
  ∀ x y z, graphValue E r x y ∧ graphValue E r x z → y = z

theorem endPoints (H : modelsZF E) (rel : InternalEdges E A R')
    (h : graphValue E R' X Y) : E X A ∧ E Y A := by
  obtain ⟨p,hp,pair⟩ := h
  obtain ⟨x,hx,y,hy,pair'⟩ := rel p hp
  obtain ⟨rfl,rfl⟩ := Arithmetic.coords H pair pair'
  exact ⟨hx,hy⟩

theorem edgeExists (H : modelsZF E) (cl : Closed E K) (hA : E A K)
    (hm : SisoMap E m₀ a A) (r : M) :
    ∃ R', E R' K ∧ InternalEdges E A R' ∧ Edges E m₀ r R' := by
  obtain ⟨P,hp,_⟩ := existsProduct E H A A
  let φ : Form (Option (Fin 2)) := exist (exist (exist (exist
    (Core.pair w3 w2 w4 ⊓ Core.eval (up5 0) w1 w3 ⊓
      Core.eval (up5 0) w0 w2 ⊓ Core.eval (up5 1) w1 w0))))
  obtain ⟨R',hR⟩ := cut H P (fun p => ∃ X Y x y, kuratowski E X Y p ∧
    graphValue E m₀ x X ∧ graphValue E m₀ y Y ∧ graphValue E r x y) φ ![m₀,r] (by
      intro p
      let _ := interpret E
      simp only [Core.satisfies,φ,existClause,Formula.realize_inf,Hartogs.rp,realEval,
        Option.elim,and_assoc]
      rfl)
  have rel : InternalEdges E A R' := fun p h => (hp p).mp ((hR p).mp h).1
  obtain ⟨B,hb,pairs⟩ := cl.pairs hA hA
  refine ⟨R',cl.sub hb ?_,rel,?_⟩
  · intro p h
    obtain ⟨x,hx,y,hy,pair⟩ := rel p h
    exact pairs x y p hx hy pair
  intro x X y Y hx hy
  constructor
  · intro edge
    obtain ⟨p,h,_⟩ := pairExists E H X Y
    exact ⟨p,(hR p).mpr ⟨(hp p).mpr ⟨X,hm.into hx,Y,hm.into hy,h⟩,X,Y,x,y,h,hx,hy,edge⟩,h⟩
  · rintro ⟨p,h,h'⟩
    obtain ⟨_,U,V,u,v,pair,hu,hv,edge⟩ := (hR p).mp h
    obtain ⟨rfl,rfl⟩ := Arithmetic.coords H h' pair
    cases hm.left hx hu
    cases hm.left hy hv
    exact edge

theorem transferRelation (H : modelsZF E) (hm : SisoMap E m₀ a A)
    (rel : InternalEdges E A R') (edges : Edges E m₀ r R')
    (wf : Swf E a r) (parent : SingleParent E r) :
    Swf E A R' ∧ SingleParent E R' := by
  constructor
  · rintro B ⟨sub,X,hX⟩
    obtain ⟨b,hb⟩ := cut H a (fun x => ∃ Y, graphValue E m₀ x Y ∧ E Y B)
      (exist (Core.eval (some (some 0)) w1 w0 ⊓ Core.mem w0 (some (some 1)))) ![m₀,B] (by
        intro x
        let _ := interpret E
        simp only [Core.satisfies,existClause,Formula.realize_inf,realEval,memReal,Option.elim]
        rfl)
    obtain ⟨x,hx⟩ := (hm.2.1 X).mp (sub X hX)
    obtain ⟨z,hz,minz⟩ := wf b ⟨fun t h => ((hb t).mp h).1,
      x,(hb x).mpr ⟨dom hm.1 hx,X,hx,hX⟩⟩
    obtain ⟨_,Z,mz,hZ⟩ := (hb z).mp hz
    refine ⟨Z,hZ,?_⟩
    intro Y hY hy
    obtain ⟨y,my⟩ := (hm.2.1 Y).mp (sub Y hY)
    exact minz y ((hb y).mpr ⟨dom hm.1 my,Y,my,hY⟩) ((edges y Y z Z my mz).mpr hy)
  · rintro X Y Z ⟨xy,xz⟩
    obtain ⟨x,hx⟩ := (hm.2.1 X).mp (endPoints H rel xy).1
    obtain ⟨y,hy⟩ := (hm.2.1 Y).mp (endPoints H rel xy).2
    obtain ⟨z,hz⟩ := (hm.2.1 Z).mp (endPoints H rel xz).2
    cases parent x y z ⟨(edges x X y Y hx hy).mpr xy,(edges x X z Z hx hz).mpr xz⟩
    exact uniq hm.1 hy hz

def imageForm (m a A : α) :=
  univ ((Core.mem w0 (some A)).iff
    (Core.bex (some a) (Core.eval (some (some m)) w0 w1)))

theorem rImage (m a A : α) (u : α → M) :
    @Formula.Realize L M (interpret E) α (imageForm m a A) u ↔
      Prefix.image E (u m) (u a) (u A) := by
  let _ := interpret E
  simp only [imageForm,Prefix.image,Core.bex,existClause,univClause,Formula.realize_iff,
    Formula.realize_inf,memReal,realEval,Option.elim]

theorem images (H : modelsZF E) (hf : graphOn E f i) (m : M) :
    ∃ F, graphOn E F i ∧
      ∀ x Y, graphValue E F x Y ↔ ∃ y, graphValue E f x y ∧ Prefix.image E m y Y := by
  let φ : Rel 2 := exist (Core.eval (up3 0) w2 w0 ⊓ imageForm (up3 1) w0 w1)
  have val (x Y) : instanceRel E φ ![f,m] x Y ↔
      ∃ y, graphValue E f x y ∧ Prefix.image E m y Y := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,φ,existClause,Formula.realize_inf,realEval,rImage,Option.elim]
    rfl
  have fn (x) (hx : E x i) : ∃! Y, instanceRel E φ ![f,m] x Y := by
    simp only [val]
    obtain ⟨y,hy,_⟩ := hf.1.2 x hx
    obtain ⟨Y,hY⟩ := imageExists H m y
    refine ⟨Y,⟨y,hy,hY⟩,?_⟩
    rintro Z ⟨z,hz,hZ⟩
    cases uniq hf hy hz
    exact extSet H fun w => (hZ w).trans (hY w).symm
  obtain ⟨F,⟨hF,h⟩,_⟩ := exactGraph E H φ ![f,m] i fn
  simp only [val] at h
  exact ⟨F,hF,fun x Y => (h x Y).trans ⟨And.right,fun e =>
    ⟨by obtain ⟨_,hy,_⟩ := e; exact dom hf hy,e⟩⟩⟩

open private restrOn from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

theorem imageIso (H : modelsZF E) (hm : SisoMap E m₀ a A)
    (sub : setIncl E s a) (im : Prefix.image E m₀ s S) :
    ∃ m, SisoMap E m s S ∧ ∀ x X, graphValue E m x X → graphValue E m₀ x X := by
  obtain ⟨m,hr,_⟩ := existsRestriction E H m₀ s
  have val := restrictedValue H hr
  exact ⟨m,⟨restrOn H hm.1 sub hr,fun X => (im X).trans (exists_congr fun x =>
    (val x X).symm),fun x y Z h => hm.left ((val x Z).mp h.1).2 ((val y Z).mp h.2).2⟩,
    fun x X h => ((val x X).mp h).2⟩

theorem moveTier (H : modelsZF E) (ac : satisfies E choiceAx default)
    (ok : isOrdSet E k) (ak : E A k) (hm : SisoMap E m₀ a A) (edges : Edges E m₀ r R')
    (sub : setIncl E i a) (im : Prefix.image E m₀ i I) (um : Prefix.image E m₀ u U)
    (tier : Stier E k a r i u) : Stier E k A R' I U := by
  obtain ⟨f,join,all⟩ := tier
  obtain ⟨g,hg,vals⟩ := images H join.1 m₀
  obtain ⟨m,iso,agree⟩ := imageIso H hm sub im
  obtain ⟨F,hF,push⟩ := pushTotal H iso hg
  refine ⟨F,⟨hF,?_⟩,?_⟩
  · intro Y
    rw [um]
    constructor
    · rintro ⟨y,hy,my⟩
      obtain ⟨x,s,hx,ys⟩ := (join.2 y).mp hy
      obtain ⟨X,mx,_⟩ := iso.1.1.2 x (dom join.1 hx)
      obtain ⟨S,hS⟩ := imageExists H m₀ s
      exact ⟨X,S,(push X S).mpr ⟨x,mx,(vals x S).mpr ⟨s,hx,hS⟩⟩,(hS Y).mpr ⟨y,ys,my⟩⟩
    · rintro ⟨X,S,hX,hY⟩
      obtain ⟨x,_,hx⟩ := (push X S).mp hX
      obtain ⟨s,hs,hS⟩ := (vals x S).mp hx
      obtain ⟨y,hy,my⟩ := (hS Y).mp hY
      exact ⟨y,(join.2 y).mpr ⟨x,s,hs,hy⟩,my⟩
  · intro X S hX
    obtain ⟨x,mx,hx⟩ := (push X S).mp hX
    obtain ⟨s,hs,hS⟩ := (vals x S).mp hx
    exact ⟨kidsMap hm edges (agree x X mx) (all x s hs).1 hS,
      byInj H ac ok ak (inclusionInjection H (imageSub hm hS))⟩

theorem moveLayers (H : modelsZF E) (ac : satisfies E choiceAx default)
    (ok : isOrdSet E k) (ak : E A k) (hm : SisoMap E m₀ a A) (edges : Edges E m₀ r R')
    (mt : graphValue E m₀ t T) (lay : Slayered E k a r t o h) :
    ∃ g, Slayered E k A R' T o g := by
  obtain ⟨g,hg,vals⟩ := images H lay.1 m₀
  have join := lay.2.2.2.2
  refine ⟨g,hg,?_,?_,hg,?_⟩
  · intro z hz
    obtain ⟨s,hs,one⟩ := lay.2.1 z hz
    obtain ⟨S,hS⟩ := imageExists H m₀ s
    refine ⟨S,(vals z S).mpr ⟨s,hs,hS⟩,fun Y => (hS Y).trans ?_⟩
    constructor
    · rintro ⟨y,hy,my⟩
      cases (one y).mp hy
      exact uniq hm.1 my mt
    · rintro rfl
      exact ⟨t,(one t).mpr rfl,mt⟩
  · rintro n m I U ⟨hn,next,hI,hU⟩
    obtain ⟨i,hi,im⟩ := (vals n I).mp hI
    obtain ⟨u,hu,um⟩ := (vals m U).mp hU
    exact moveTier H ac ok ak hm edges (fun y hy => (join y).mpr ⟨n,i,hi,hy⟩)
      im um (lay.2.2.1 n m i u ⟨hn,next,hi,hu⟩)
  · intro Y
    constructor
    · intro hY
      obtain ⟨y,my⟩ := (hm.2.1 Y).mp hY
      obtain ⟨i,s,hi,hs⟩ := (join y).mp (dom hm.1 my)
      obtain ⟨S,hS⟩ := imageExists H m₀ s
      exact ⟨i,S,(vals i S).mpr ⟨s,hi,hS⟩,(hS Y).mpr ⟨y,hs,my⟩⟩
    · rintro ⟨i,S,hi,hS⟩
      obtain ⟨s,_,im⟩ := (vals i S).mp hi
      exact imageSub hm im Y hS

/-! Combine the occurrence bijection with the changes to labels and ordered
arguments. The realization lemmas put the syntax formulas in the concrete
environments used by both premises. -/

namespace Assembly
open Specs.JointFoundations.FND02.PrefixNames (labels recode_type)
open Specs.JointFoundations.FND02.PrefixArguments
open private closeZero closeNext from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

variable {w' m' : M}

private theorem expressionAt (k f p a r t v o l n b e : α) (u : α → M) :
    @Formula.Realize L M (interpret E) α (expression k f p a r t v o l n b e) u ↔
      Rexpression E (u k) (u f) (u p) (u a) (u r) (u t) (u v) (u o) (u l) (u n) (u b) (u e) :=
  Reduct.exprCongr u ![u k,u f,u p,u a,u r,u t,u v,u o,u l,u n,u b,u e]
    k f p a r t v o l n b e 0 1 2 3 4 5 6 7 8 9 10 11
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

private theorem sentenceIff :
    SentenceAt E k f p z ↔ ∃ a r t v o l n b e u,
      TreeCode E z a r t v o l n b e ∧ Rexpression E k f p a r t v o l n b e ∧
      ¬ E t b ∧ graphValue E e t u ∧ ∀ y, ¬ E y u := by
  let _ := interpret E
  simp only [SentenceAt,Core.satisfies,sentence,Core.empty,existClause,univClause,
    Formula.realize_inf,Formula.realize_not,rTree,expressionAt,memReal,realEval,Option.elim,and_assoc]
  exact Iff.rfl

private theorem nodeAt (f p v o l n b x s : α) (u : α → M) :
    @Formula.Realize L M (interpret E) α (Core.Inf.node f p v o l n b x s) u ↔
      Rnode E (u f) (u p) (u v) (u o) (u l) (u n) (u b) (u x) (u s) :=
  Reduct.nodeCongr u ![u f,u p,u v,u o,u l,u n,u b,u x,u s]
    f p v o l n b x s 0 1 2 3 4 5 6 7 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl

private def Scope (E : M → M → Prop) (r o n x u e : M) :=
  satisfies E (scopeAt (0 : Fin 6) 1 2 3 4 5) ![r,o,n,x,u,e]

private theorem scopeReal (r o n x u e : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (scopeAt r o n x u e) s ↔
      Scope E (s r) (s o) (s n) (s x) (s u) (s e) := by
  let _ := interpret E
  simp only [Scope,Core.satisfies,scopeAt,Formula.realize_inf,Formula.realize_imp,
    Formula.realize_sup,existClause,univClause,rop0,rop7,rop8,realEval,memReal,Option.elim]
  exact Iff.rfl

private theorem edgesReal (a r : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (Core.relationOn a r) s ↔
      InternalEdges E (s a) (s r) := by
  let _ := interpret E
  simp only [Core.relationOn,Core.ball,Core.bex,InternalEdges,Formula.realize_imp,
    Formula.realize_inf,existClause,univClause,Hartogs.rp,memReal,Option.elim]

private theorem expressionIff :
    Rexpression E k f p a r t v o l n b e ↔
      Ssignature E k f p ∧ Sshort E k v ∧ E t a ∧ InternalEdges E a r ∧
      Swf E a r ∧ SingleParent E r ∧
      (∃ ω g, Omega.leastInductive E ω ∧ Slayered E k a r t ω g) ∧
      graphOn E o a ∧ graphOn E l a ∧ graphOn E n a ∧ graphOn E e a ∧
      setIncl E b a ∧ ∀ x, E x a → ∃ s u, Skids E a r x s ∧ Rnode E f p v o l n b x s ∧
        graphValue E e x u ∧ setIncl E u v ∧ Scope E r o n x u e := by
  let _ := interpret E
  simp only [Rexpression,Core.satisfies,expression,Core.subset,Core.ball,SingleParent,setIncl,
    Formula.realize_inf,Formula.realize_imp,existClause,univClause,rsignature,rshort,
    edgesReal,rwf,rOmega,rlayered,realGraph,realEval,memReal,eqReal,rkids,nodeAt,
    scopeReal,Option.elim,and_assoc]
  exact Iff.rfl

private theorem numMem (H : modelsZF E) {ω : M} (hω : Omega.leastInductive E ω)
    {j : ℕ} {y : M} (h : Num E j y) : E y ω := by
  induction j generalizing y with
  | zero => exact closeZero H hω.1 h
  | succ j ih =>
    obtain ⟨t,ht,next⟩ := h
    exact closeNext H hω.1 (ih ht) next

private theorem tagMem (H : modelsZF E) {ω y : M} (hω : Omega.leastInductive E ω)
    (ho : graphOn E o a) (hv : graphValue E o x y) (nd : Rnode E f p v o l n b x s) :
    E y ω := by
  have byTag {j : ℕ} (h : ∃ z, Num E j z ∧ Stag E o x z) : E y ω := by
    obtain ⟨z,hz,tag⟩ := h
    exact (uniq ho tag hv) ▸ numMem H hω hz
  let _ := interpret E
  simp only [Rnode,Core.satisfies,Core.Inf.node,Formula.realize_inf,Formula.realize_sup,
    rop0,rop1,rop2,rop3,rop4,rop5,rop6,rop7,rop8,and_assoc,or_assoc] at nd
  rcases nd with ⟨h,_⟩|⟨h,_⟩|⟨_,⟨h,_⟩|⟨h,_⟩|⟨_,⟨h,_⟩|h|h|⟨h|h,_⟩⟩⟩
  · exact byTag (j := 0) h
  · exact byTag (j := 1) h
  · exact byTag (j := 2) h
  · exact byTag (j := 3) h
  · exact byTag (j := 4) h
  · exact byTag (j := 5) h
  · exact byTag (j := 6) h
  · exact byTag (j := 7) h
  · exact byTag (j := 8) h

private theorem realizeIso (h : SisoMap E d a A) : RisoMap E d a A :=
  (risoMap (E := E) (0 : Fin 3) 1 2 ![d,a,A]).mpr h

/-- The name premise works on the original occurrences. Pull the new graph
back along d to obtain exactly the labels required by the argument premise. -/
private theorem alignNames (hd : SisoMap E d a A) (hw : SisoMap E w' v V')
    (hn : graphOn E n a) (lab : labels E a o n w' m' V' C U) (sn : SameAt E d U N) :
    Names E m' w' a o n U v V' ∧
    ∀ x X, graphValue E d x X → ∀ s S, graphValue E n x s → graphValue E N X S →
      (Rop0 E o x → graphValue E w' s S) ∧
      (Rop1 E o x ∨ Rop2 E o x → graphValue E m' s S) ∧
      (Rop7 E o x ∨ Rop8 E o x → setIncl E S V') := by
  let _ := interpret E
  simp only [labels,Rop0,Rop1,Rop2,Rop7,Rop8,Core.satisfies,rop0,rop1,rop2,
    rop7,rop8,rvarMatch,rblockMatch] at lab ⊢
  obtain ⟨hu,_,all⟩ := lab
  constructor
  · exact ⟨hw,hn,hu,fun x hx => (all x hx).1,fun x hx h => ((all x hx).2.1 h).1,
      fun x s S hx h => (all x hx).2.2 h s S⟩
  intro x X hx s S hs hS
  have hU := (sn x X hx S).mpr hS
  obtain ⟨variableName,block,symbol⟩ := all x (dom hd.1 hx)
  refine ⟨?_,fun h => symbol h s S hs hU,fun h => (block h).2 S hU⟩
  intro h
  obtain ⟨y,Y,hy,hY,mapped⟩ := variableName h
  cases uniq hn hs hy
  cases uniq hu hU hY
  exact mapped

/-- Replace each displayed context by its image on variables, and then
transport the context graph along the occurrence bijection. -/
private theorem moveContexts (H : modelsZF E) (hd : SisoMap E d a A)
    (he : graphOn E e a) (w' : M) :
    ∃ Y, graphOn E Y A ∧ ∀ x X u W, graphValue E d x X → graphValue E e x u →
      graphValue E Y X W → Prefix.image E w' u W := by
  obtain ⟨g,hg,im⟩ := images H he w'
  obtain ⟨Y,hY,push⟩ := pushTotal H hd hg
  refine ⟨Y,hY,?_⟩
  intro x X u W hx hu hW
  obtain ⟨v,hv,same⟩ := (im x W).mp ((push.same hd x X hx W).mpr hW)
  cases uniq he hu hv
  exact same

/-- Each new label is a variable, a set of variables, or a renamed symbol.
The rank bound therefore applies even to unused label fields. -/
private theorem namesMem (world : World E k K) (ak : E A k) (vk : E V' k)
    (ck : setIncl E C k) (lab : labels E a o n w' m' V' C U)
    (hN : graphOn E N A) (push : Push E d U N) : E N K := by
  have vK := world.ords V' vk
  apply world.maps A N ak hN
  intro X S hS
  obtain ⟨x,_,hx⟩ := (push X S).mp hS
  rcases lab.2.1 x S hx with h|h|h
  · exact world.closed.trans V' vK S h
  · exact world.closed.sub vK h
  · exact world.ords S (ck S h)

/-- Build one code in the required level. The occurrence and variable
bijections can depend on the sentence. The symbol map is the one already
chosen for the entire theory. -/
theorem localCoding (transfer : transfer_type.{w}) (recode : recode_type.{w})
    (H : modelsZF E) (ac : satisfies E choiceAx default)
    (world : World E k K) (ik : isInitial E k) (reg : isCofinality E k k) :
    LocalCoding E k K := by
  intro f p F P D C m hm ck sig sf sp z hz bound
  obtain ⟨a,r,t,v,o,l,n,b,e,u,tree,expr,nt,eu,empty⟩ := sentenceIff.mp hz
  have into := bound a r t v o l n b e tree
  obtain ⟨_,sv,ht,_,wf,parent,⟨ω,g,hω,lay⟩,ho,hl,hn,he,_,nodes⟩ := expressionIff.mp expr
  obtain ⟨ρ,hρ,ρk⟩ := world.omega
  have eq : ω = ρ := extSet H fun y => ⟨hω.2 ρ hρ.1 y,hρ.2 ω hω.1 y⟩
  have ωk : E ω k := eq.symm ▸ ρk
  obtain ⟨A,d,ak,hd,_⟩ := smallIso H (depthBound H ac ik hω ωk reg lay)
  obtain ⟨V,w',vk,hw,sv'⟩ := smallIso H sv
  have aK := world.ords A ak
  have vK := world.ords V vk
  obtain ⟨T,dt,_⟩ := hd.1.1.2 t ht
  obtain ⟨R,rK,rel,edges⟩ := edgeExists H world.closed aK hd r
  obtain ⟨wf',parent'⟩ := transferRelation H hd rel edges wf parent
  obtain ⟨g',lay'⟩ := moveLayers H ac ik.1 ak hd edges dt lay
  obtain ⟨B,im⟩ := imageExists H d b
  obtain ⟨O,hO,po⟩ := pushTotal H hd ho
  obtain ⟨Y,hY,ctx⟩ := moveContexts H hd he w'

  obtain ⟨⟨U,lab⟩,scopeFor⟩ := recode E H ac k f p a r t v o l n b e d A w' V m D C
    expr (realizeIso hd) (realizeIso hw) (realizeIso hm) into
  obtain ⟨N,hN,pn⟩ := pushTotal H hd lab.1
  obtain ⟨scope,root⟩ := scopeFor U lab R O N Y
    ((edgesReal (E := E) (0 : Fin 2) 1 ![A,R]).mpr rel)
    edges hO hN hY (po.same hd) (pn.same hd) ctx
  obtain ⟨names,links⟩ := alignNames hd hw hn lab (pn.same hd)
  obtain ⟨L',hL,lK,transferred⟩ := transfer E H ac k f p a r t v o l n b e d A w' V m D C
    F P O N B K expr (realizeIso hd) (realizeIso hw) (realizeIso hm) into
    ((rsignature (E := E) (0 : Fin 3) 1 2 ![k,F,P]).mpr sig) sf sp
    hO hN (po.same hd) im links ak world.ords world.closed.trans
    (fun _ _ _ => pairMem world.closed) world.maps
  simp only [Rkids,Rargs,Rop1,Rop2,Rop3,Core.satisfies,rkids,rargs,rop1,rop2,rop3] at transferred
  have re : Reindexed E d a A r R o O l L' U N :=
    ⟨hd,edges,po.same hd,pn.same hd,hl,hL,
      fun x X hx => (transferred x X hx).2.1,fun x X hx => (transferred x X hx).2.2⟩

  have expr' : Rexpression E k F P A R T V O L' N B Y := by
    refine expressionIff.mpr ⟨sig,sv',hd.into dt,rel,wf',parent',⟨ω,g',hω,lay'⟩,
      hO,hL,hN,hY,imageSub hd im,?_⟩
    intro X hX
    obtain ⟨x,hx⟩ := (hd.2.1 X).mp hX
    obtain ⟨s,_,kids,_⟩ := nodes x (dom hd.1 hx)
    obtain ⟨S,imS⟩ := imageExists H d s
    obtain ⟨W,hW,_⟩ := hY.1.2 X hX
    obtain ⟨sub,sc⟩ := scope X W hX hW
    exact ⟨S,W,kidsMap hd edges hx kids imS,(transferred x X hx).1 s S kids imS,hW,sub,sc⟩

  have oK : E O K := by
    apply world.maps A O ak hO
    intro X y hy
    obtain ⟨x,_,hx⟩ := (po X y).mp hy
    obtain ⟨_,_,_,nd,_⟩ := nodes x (dom ho hx)
    exact world.closed.trans ω (world.ords ω ωk) y (tagMem H hω ho hx nd)
  have nK := namesMem world ak vk ck lab hN pn
  have yK := world.maps A Y ak hY fun X W hW =>
    world.closed.sub vK (scope X W (dom hY hW) hW).1
  obtain ⟨Z,zK,code⟩ := treeExists H world.closed aK rK
    (world.closed.trans A aK T (hd.into dt)) vK oK lK nK (world.closed.sub aK (imageSub hd im)) yK
  obtain ⟨W,hW,_⟩ := hY.1.2 T (hd.into dt)
  have nt' : ¬ E T B := fun h => nt ((imageIff hd im dt).mp h)
  exact ⟨Z,zK,sentenceIff.mpr ⟨A,R,T,V,O,L',N,B,Y,W,code,expr',nt',hW,root T u W dt eu empty hW⟩,
    equivalentOf H tree wf ht code wf' dt names re⟩

end Assembly
end Recode
end PrefixProof

/-- Conditional assembly of the small prefix construction from the two
local syntax results. Both are used at the same universe as the model. -/
theorem smallPrefixes_conditional
    (transfer : Specs.JointFoundations.FND02.PrefixArguments.transfer_type.{w})
    (recode : Specs.JointFoundations.FND02.PrefixNames.recode_type.{w}) :
    Specs.JointFoundations.FND02.smallPrefixes_type.{w} := by
  apply PrefixProof.Recode.assemble
  intro M _ E H ac α s k hi n q u R hh K hk
  have world := PrefixProof.Recode.worldOf H ac s k hi hh hk
  let _ := interpret E
  simp only [Core.satisfies,Core.stronglyInaccessible,Core.uncountableRegular,
    Formula.realize_inf] at hi
  obtain ⟨inf,reg⟩ := (cofinalRealize E s k k).2.2.mp hi.1.1
  have ik := ((sizeRealize E s k k).2.2.2.mp inf).1
  exact PrefixProof.Recode.Assembly.localCoding transfer recode H ac world ik reg

end JointFoundations.FND02

universe v8_closure_785fcd56f75674c0_u0
theorem _root_.«JointFoundations».«FND02».«smallPrefixes» : _root_.«Specs».«JointFoundations».«FND02».«smallPrefixes_type».{v8_closure_785fcd56f75674c0_u0} :=
  @_root_.«JointFoundations».«FND02».«smallPrefixes_conditional».{v8_closure_785fcd56f75674c0_u0} (@_root_.«JointFoundations».«FND02».«PrefixArguments».«transfer».{v8_closure_785fcd56f75674c0_u0}) (@_root_.«JointFoundations».«FND02».«PrefixNames».«recode».{v8_closure_785fcd56f75674c0_u0})
