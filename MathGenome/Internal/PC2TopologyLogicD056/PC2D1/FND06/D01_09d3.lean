import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.RankModel
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_09d3
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalTrees
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.HomogeneousTuples
import Batteries.Tactic.OpenPrivate

universe u
namespace PC2D1.FND06.StartingTree
open JointFoundations.FND02 hiding mem univ exist functionGraph
open JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
open JointFoundations.FND02.Core.Recursion
open InternalTrees
open private extSet power from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private indBy valSub restrOn from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private realInitial realOmegaSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MeasurableSize
open private splitZ gather Increasing.binaryAll from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.HomogeneousTuples
open private satMem satGraph satEval satPair satAll satEx satAnd satOr satNot satImp satIff
  seqF satSeq buildGraph separate domainEq graphEq from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalTrees
attribute [local simp] satMem satGraph satEval satPair satAll satEx satAnd satOr satNot satImp satIff satSeq

variable {M : Type u} [Nonempty M] {E : M → M → Prop}
  {o X D F V k U R S n m x s t B A P T : M} {α : Type}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "u1" => Option.some
local notation "u2" x:max => some (some x)
local notation "u3" x:max => some (some (some x))
local notation "u4" x:max => some (some (some (some x)))

open private largerInitial from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SuccessorCardinal
open private selfCard from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
open Collapse
set_option maxHeartbeats 250000

/- The order is on all of ω. Internal induction proves minimality on each finite restriction, even when the model is externally ill founded. -/
structure Linear (E : M → M → Prop) (o R : M) : Prop where
  irr : ∀ i, E i o → ¬ graphValue E R i i
  tr : ∀ i j l, graphValue E R i j → graphValue E R j l → graphValue E R i l
  total : ∀ i, E i o → ∀ j, E j o → i ≠ j → graphValue E R i j ∨ graphValue E R j i

theorem finiteWF (H : modelsZF E) (ho : leastInductive E o) (hn : E n o)
    (L : Linear E o R) : minimalProperty E n R := by
  intro b sub ne
  let P := fun m => (∃ i, E i b ∧ E i m) →
    ∃ i, E i b ∧ E i m ∧ ∀ j, E j b → E j m → ¬ graphValue E R j i
  have all : ∀ m, E m o → P m := by
    refine indBy H ho P
      ((exist (mem v0 (u2 0) ⊓ mem v0 v1)).imp
        (exist (mem v0 (u2 0) ⊓ mem v0 v1 ⊓ univ ((mem v0 (u3 0)).imp
          ((mem v0 v2).imp (Core.eval (u3 1) v0 v1).not))))) ![b,R] ?_ ?_ ?_
    · intro x
      simp [Option.elim,P,and_assoc]
    · rintro z hz ⟨i,_,hi⟩
      exact (hz i hi).elim
    intro m q hm hq ih h
    by_cases old : ∃ i, E i b ∧ E i m
    · obtain ⟨i,hi,im,mi⟩ := ih old
      by_cases bad : E m b ∧ graphValue E R m i
      · refine ⟨m,bad.1,(hq m).mpr (.inr rfl),fun j hj jq ji => ?_⟩
        rcases (hq j).mp jq with jm|rfl
        · exact mi j hj jm (L.tr j m i ji bad.2)
        · exact L.irr _ hm ji
      refine ⟨i,hi,(hq i).mpr (.inl im),fun j hj jq ji => ?_⟩
      rcases (hq j).mp jq with jm|rfl
      · exact mi j hj jm ji
      · exact bad ⟨hj,ji⟩
    obtain ⟨i,hi,iq⟩ := h
    have eq (j) (hj : E j b) (jq : E j q) := ((hq j).mp jq).resolve_left
      (fun jm => old ⟨j,hj,jm⟩)
    refine ⟨i,hi,iq,fun j hj jq => ?_⟩
    rw [eq j hj jq,eq i hi iq]
    exact L.irr _ hm
  obtain ⟨i,hi⟩ := ne
  obtain ⟨j,hj,_,w⟩ := all n hn ⟨i,hi,sub i hi⟩
  exact ⟨j,hj,fun a ha => w a ha (sub a ha)⟩

theorem sorted (H : modelsZF E) (L : Linear E o R) (sub : setIncl E n o)
    (wf : minimalProperty E n R) (ik : isInitial E k) (nk : E n k) :
    ∃ m f, E m k ∧ setIso E n R m f := by
  obtain ⟨m,f,om,h,_⟩ := ordinalOrderType E H n R wf
    (fun i hi => L.irr i (sub i hi))
    (fun i hi j hj => or_iff_not_imp_left.mpr (L.total i (sub i hi) j (sub j hj)))
    (fun i _ j _ l _ => L.tr i j l)
  have sz : sameSize E n m := ⟨f,h.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩
  refine ⟨m,f,?_,h⟩
  by_contra hn
  have le := (ordinalComparison E H k m ik.1 om).2.2.2.1.mpr
    (by rcases (ordinalComparison E H k m ik.1 om).1 with a|a|a; exact .inl a; exact .inr a; exact (hn a).elim)
  exact largerInitial H ik nk (injectionTrans H (inclusionInjection H le)
    (sizeInjections H sz).2)

/- A label is a graph on n taking values in B and preserving the strict order. Linearity then forces injectivity and reflection. -/
def Fits (E : M → M → Prop) (n R B t : M) :=
  finiteSeq E B n t ∧ ∀ i j a b, graphValue E R i j →
    graphValue E t i a → graphValue E t j b → E a b

def fitsF (n R B t : α) : Form α :=
  seqF B n t ⊓ univ (univ (univ (univ ((Core.eval (u4 R) v3 v2).imp
    ((Core.eval (u4 t) v3 v1).imp ((Core.eval (u4 t) v2 v0).imp (mem v1 v0)))))))

@[local simp] theorem satFits (v : α → M) (n R B t : α) :
    Core.satisfies E (fitsF n R B t) v ↔ Fits E (v n) (v R) (v B) (v t) := by
  simp [fitsF,Fits,Option.elim]


variable (H : modelsZF E)

include H in
theorem orderOnSubset (B : M) :
    ∃ r, ∀ i, E i B → ∀ j, E j B → (graphValue E r i j ↔ E i j) := by
  obtain ⟨p,hp,_⟩ := existsProduct E H B B
  obtain ⟨r,hr⟩ := separate H p (fun z => ∃ i j, kuratowski E i j z ∧ E i j)
    (exist (exist (Core.pair v1 v0 v2 ⊓ mem v1 v0))) ![B]
    (by intro z; simp [Option.elim])
  refine ⟨r,fun i hi j hj => ⟨?_,fun h => ?_⟩⟩
  · rintro ⟨z,hz,q⟩
    obtain ⟨a,b,w,ab⟩ := ((hr z).mp hz).2
    obtain ⟨rfl,rfl⟩ := (pairEquality E H i j a b z z q w).mp rfl
    exact ab
  obtain ⟨z,q,_⟩ := pairExists E H i j
  exact ⟨z,(hr z).mpr ⟨(hp z).mpr ⟨i,hi,j,hj,q⟩,i,j,q,h⟩,q⟩

include H in
theorem largeOrder (ok : isOrdSet E k) (sub : setIncl E B k) (sz : isCardOf E B k) :
    ∃ g, (∀ i, E i k → ∃! a, graphValue E g a i) ∧
      (∀ a i, graphValue E g a i → E a B) ∧
      ∀ a b i j, graphValue E g a i → graphValue E g b j → E i j → E a b := by
  obtain ⟨r,w⟩ := orderOnSubset H B
  obtain ⟨wf,ir,tot,tr⟩ := ordinalsWellOrdered H (a := B) (fun i hi => ordMember ok (sub i hi))
  have m : minimalProperty E B r := by
    intro d h ne
    obtain ⟨a,ha,mi⟩ := wf d h ne
    exact ⟨a,ha,fun b hb e => mi b hb ((w b (h b hb) a (h a ha)).mp e)⟩
  obtain ⟨l,g,ol,⟨hg,_,dom,_,ran,inj,rel⟩,_⟩ := ordinalOrderType E H B r m
    (fun i hi h => ir i hi ((w i hi i hi).mp h))
    (fun i hi j hj => by rw [w i hi j hj,w j hj i hi]; exact tot i hi j hj)
    (fun i hi j hj l hl => by
      rw [w i hi j hj,w j hj l hl,w i hi l hl]
      exact fun a b => tr i hi j hj l hl ⟨a,b⟩)
  have le : setIncl E k l := by
    apply (ordinalComparison E H k l ok ol).2.2.2.1.mpr
    rcases (ordinalComparison E H k l ok ol).1 with h|h|h
    · exact .inl h
    · exact .inr h
    exact (sz.2.2 l h ⟨g,hg,ran,inj⟩).elim
  refine ⟨g,?_,dom,fun a b i j ai bj ij =>
    (w a (dom a i ai) b (dom b j bj)).mp ((rel a b i j ai bj).mpr ij)⟩
  intro i hi
  obtain ⟨a,ha⟩ := (ran i).mp (le i hi)
  exact ⟨a,ha,fun b hb => inj b a i hb ha⟩

include H in
theorem fitsExists (Z : SetTheory.models E Core.ZFC) (mu : Core.normalMeasure E k U)
    (hb : E B U) (L : Linear E o R) (sub : setIncl E n o)
    (wf : minimalProperty E n R) (nk : E n k) : ∃ t, Fits E n R B t := by
  have ik : isInitial E k := (realInitial () (fun _ => k)).mp mu.1.1
  obtain ⟨m,f,mk,⟨hf,_,_,_,ran,_,rel⟩⟩ := sorted H L sub wf ik nk
  obtain ⟨g,tot,dom,inc⟩ := largeOrder H ik.1 (mu.2.1.1.1.1.1.1 B hb)
    ((sizeRealize E (fun b : Bool => if b then k else B) false true).2.1.mp
      (HomogeneousTuples.fullSize E Z k U mu B hb))
  obtain ⟨t,ht,w⟩ := buildGraph H n (fun i a => ∃ j, graphValue E f i j ∧ graphValue E g a j)
    (exist (Core.eval (u3 0) v2 v0 ⊓ Core.eval (u3 1) v1 v0)) ![f,g]
    (by intro i a; simp [instanceRel,Option.elim]) (by
      intro i hi
      obtain ⟨j,hj,q⟩ := hf.1.2 i hi
      obtain ⟨a,ha,s⟩ := tot j (ik.1.1 m mk j ((ran j).mpr ⟨i,hj⟩))
      refine ⟨a,⟨j,hj,ha⟩,?_⟩
      rintro b ⟨l,hl,v⟩
      exact s b (q l hl ▸ v))
  refine ⟨t,⟨ht,?_⟩,?_⟩
  · intro i a h
    obtain ⟨j,_,v⟩ := ((w i a).mp h).2
    exact dom a j v
  intro i j a b ij ia jb
  obtain ⟨l,il,al⟩ := ((w i a).mp ia).2
  obtain ⟨p,jp,bp⟩ := ((w j b).mp jb).2
  exact inc a b l p al bp ((rel i j l p il jp).mp ij)


/- The collapse f sends an index to its position in sorted order. The test on sorted tuples is formed by Separation. -/
def Reorders (E : M → M → Prop) (f t r : M) :=
  ∀ i j a, graphValue E f i j → (graphValue E t i a ↔ graphValue E r j a)

def reordersF (f t r : α) : Form α :=
  univ (univ (univ ((Core.eval (u3 f) v2 v1).imp
    ((Core.eval (u3 t) v2 v0).iff (Core.eval (u3 r) v1 v0)))))

@[local simp] theorem satReorders (v : α → M) (f t r : α) :
    Core.satisfies E (reordersF f t r) v ↔ Reorders E (v f) (v t) (v r) := by
  simp [reordersF,Reorders,Option.elim]

include H in
theorem reorder {f : M} (iso : setIso E n R m f) (ht : Fits E n R B t) :
    ∃ r, HomogeneousTuples.Increasing.tuple E m B r ∧ Reorders E f t r := by
  obtain ⟨hf,_,dom,_,ran,inj,rel⟩ := iso
  obtain ⟨r,hr,w⟩ := buildGraph H m (fun j a => ∃ i, graphValue E f i j ∧ graphValue E t i a)
    (exist (Core.eval (u3 0) v0 v2 ⊓ Core.eval (u3 1) v0 v1)) ![f,t]
    (by intro j a; simp [instanceRel,Option.elim]) (by
      intro j hj
      obtain ⟨i,hi⟩ := (ran j).mp hj
      obtain ⟨a,ha,q⟩ := ht.1.1.1.2 i (dom i j hi)
      refine ⟨a,⟨i,hi,ha⟩,?_⟩
      rintro b ⟨l,hl,v⟩
      exact q b (inj l i j hl hi ▸ v))
  refine ⟨r,⟨hr,?_,?_⟩,?_⟩
  · intro j a h
    obtain ⟨i,_,ia⟩ := ((w j a).mp h).2
    exact ht.1.2 i a ia
  · intro i j a b ij ia jb
    obtain ⟨l,li,la⟩ := ((w i a).mp ia).2
    obtain ⟨p,pj,pb⟩ := ((w j b).mp jb).2
    exact ht.2 l p a b ((rel l p i j li pj).mpr ij) la pb
  intro i j a h
  rw [w]
  refine ⟨fun ia => ⟨(ran j).mpr ⟨i,h⟩,i,h,ia⟩,?_⟩
  rintro ⟨_,l,hl,la⟩
  exact inj l i j hl h ▸ la

omit [Nonempty M] in
theorem Fits.mono (h : Fits E n R B t) (sub : setIncl E B k) : Fits E n R k t :=
  ⟨⟨h.1.1,fun i a ia => sub a (h.1.2 i a ia)⟩,h.2⟩

variable (Z : SetTheory.models E Core.ZFC) (ho : leastInductive E o)
  (mu : Core.normalMeasure E k U)

include Z ho mu in
theorem homogeneousTest (hn : E n o) (L : Linear E o R) (A : M) :
    ∃ B, E B U ∧ ∀ s t, Fits E n R B s → Fits E n R B t → (E s A ↔ E t A) := by
  obtain ⟨H,ac⟩ := splitZ Z
  have io := omegaInitial H ac ho
  obtain ⟨m,f,hm,iso⟩ := sorted H L (io.1.1 n hn) (finiteWF H ho hn L) io hn
  obtain ⟨P,hP⟩ := streamDomain H m k
  obtain ⟨C,hC⟩ := separate H P (fun r => ∃ t, E t A ∧ graphOn E t n ∧ Reorders E f t r)
    (exist (mem v0 (u2 0) ⊓ functionGraph v0 (u2 1) ⊓ reordersF (u2 2) v0 v1)) ![A,n,f]
    (by intro r; simp [Option.elim,and_assoc])
  obtain ⟨B,hb,w⟩ := Increasing.binaryAll H ac mu ho m hm C
  have read (t) (ht : Fits E n R B t) :
      ∃ r, HomogeneousTuples.Increasing.tuple E m B r ∧ (E r C ↔ E t A) := by
    obtain ⟨r,hr,q⟩ := reorder H iso ht
    refine ⟨r,hr,?_⟩
    rw [hC,hP]
    refine ⟨?_,fun a => ⟨⟨hr.1,fun i y v => mu.2.1.1.1.1.1.1 B hb y (hr.2.1 i y v)⟩,
      t,a,ht.1.1,q⟩⟩
    rintro ⟨_,s,sa,gs,u⟩
    have e : s = t := graphEq H gs ht.1.1 (by
      intro i hi y
      obtain ⟨j,hj,_⟩ := iso.1.1.2 i hi
      exact (u i j y hj).trans (q i j y hj).symm)
    exact e ▸ sa
  refine ⟨B,hb,fun s t hs ht => ?_⟩
  obtain ⟨a,ha,u⟩ := read s hs
  obtain ⟨b,hb',v⟩ := read t ht
  exact u.symm.trans ((w a b ha hb').trans v)

include Z ho mu in
theorem omegaSmall : E o k ∧ Core.sizeBelow E o k := by
  obtain ⟨H,ac⟩ := splitZ Z
  obtain ⟨w,hw,wk⟩ := mu.1.2
  have hw' : leastInductive E w := (realOmegaSet () (fun _ => w)).mp hw
  have e : o = w := extSet H (fun i => ⟨ho.2 w hw'.1 i,hw'.2 o ho.1 i⟩)
  have ok : E o k := e.symm ▸ wk
  exact ⟨ok,o,ok,(sizeRealize E (fun b : Bool => if b then o else o) false true).2.1.mpr
    (selfCard H (omegaInitial H ac ho))⟩


def Test (E : M → M → Prop) (n R A B : M) :=
  ∀ t, Fits E n R B t → E t A

def testF (n R A B : α) : Form α :=
  univ ((fitsF (u1 n) (u1 R) (u1 B) v0).imp (mem v0 (u1 A)))

@[local simp] theorem satTest (v : α → M) (n R A B : α) :
    Core.satisfies E (testF n R A B) v ↔ Test E (v n) (v R) (v A) (v B) := by
  simp [testF,Test,Option.elim]

/- Largeness requires the whole cone of embeddings into a single measure-one set. -/
def Large (E : M → M → Prop) (k U n R A : M) :=
  (∀ t, E t A → finiteSeq E k n t) ∧ ∃ B, E B U ∧ Test E n R A B

def largeF (k U n R A : α) : Form α :=
  univ ((mem v0 (u1 A)).imp (seqF (u1 k) (u1 n) v0)) ⊓
    exist (mem v0 (u1 U) ⊓ testF (u1 n) (u1 R) (u1 A) v0)

@[local simp] theorem satLarge (v : α → M) (k U n R A : α) :
    Core.satisfies E (largeF k U n R A) v ↔ Large E (v k) (v U) (v n) (v R) (v A) := by
  simp [largeF,Large,Option.elim]

def FilterAt (E : M → M → Prop) (k U n R W : M) :=
  ∀ A, E A W ↔ Large E k U n R A

include H in
theorem filterExists (k U n R : M) : ∃! W, FilterAt E k U n R W := by
  obtain ⟨P,hP⟩ := streamDomain H n k
  obtain ⟨Q,hQ⟩ := power H P
  obtain ⟨W,w⟩ := separate H Q (Large E k U n R)
    (largeF (u1 0) (u1 1) (u1 2) (u1 3) v0) ![k,U,n,R]
    (by intro A; simp [Option.elim])
  have eq : FilterAt E k U n R W := fun A => (w A).trans (and_iff_right_of_imp
    fun h => (hQ A).mpr fun t ht => (hP t).mpr (h.1 t ht))
  exact ⟨W,eq,fun W' e => extSet H fun A => (e A).trans (eq A).symm⟩

variable {W : M}
include Z mu in
theorem complete (w : FilterAt E k U n R W) (hp : ∀ t, E t P ↔ finiteSeq E k n t) :
    Core.kappaComplete E k P W := by
  obtain ⟨H,ac⟩ := splitZ Z
  intro A sub small
  let p : Form (Option (Option (Fin 3))) := mem v0 (u2 0) ⊓ testF (u2 1) (u2 2) v1 v0
  have sp (i b) : instanceRel E p ![U,n,R] i b ↔ E b U ∧ Test E n R i b := by
    simp [instanceRel,p,Option.elim]
  obtain ⟨B,hb,q⟩ := gather H ac mu small p ![U,n,R]
    (by simp only [sp]; exact fun i hi => ((w i).mp (sub i hi)).2)
    (fun i _ b h => ((sp i b).mp h).1)
  obtain ⟨C,hC⟩ := separate H P (fun t => ∀ i, E i A → E t i)
    (univ ((mem v0 (u2 0)).imp (mem v1 v0))) ![A] (by intro t; simp [Option.elim])
  refine ⟨C,(w C).mpr ⟨fun t h => (hp t).mp ((hC t).mp h).1,B,hb,?_⟩,hC⟩
  intro t ht
  refine (hC t).mpr ⟨(hp t).mpr (ht.mono (mu.2.1.1.1.1.1.1 B hb)).1,fun i hi => ?_⟩
  obtain ⟨b,h,s⟩ := q i hi
  exact ((sp i b).mp h).2 t (ht.mono s)


include Z ho mu in
theorem ultra (hn : E n o) (L : Linear E o R) (w : FilterAt E k U n R W)
    (hp : ∀ t, E t P ↔ finiteSeq E k n t) : Core.powerUltrafilter E P W := by
  obtain ⟨H,ac⟩ := splitZ Z
  have ok := (omegaSmall Z ho mu).1
  have ik : isInitial E k := (realInitial () (fun _ => k)).mp mu.1.1
  have sub := (omegaOrder E H o ho).1 n hn
  have pos (B) (hb : E B U) := fitsExists H Z mu hb L sub (finiteWF H ho hn L) (ik.1.1 o ok n hn)
  have fil := mu.2.1.1.1.1.1
  refine ⟨⟨⟨?_,?_,?_,?_⟩,?_⟩,?_⟩
  · exact fun a h t ht => (hp t).mpr (((w a).mp h).1 t ht)
  · exact (w P).mpr ⟨fun t => (hp t).mp,k,fil.2.1,fun t ht => (hp t).mpr ht.1⟩
  · intro a b ha h s
    obtain ⟨_,B,hb,q⟩ := (w a).mp ha
    exact (w b).mpr ⟨fun t ht => (hp t).mp (h t ht),B,hb,fun t ht => s t (q t ht)⟩
  · intro a b ha hb
    obtain ⟨s,B,hB,q⟩ := (w a).mp ha
    obtain ⟨_,C,hC,r⟩ := (w b).mp hb
    obtain ⟨D,hD,d⟩ := fil.2.2.2 B C hB hC
    obtain ⟨c,hc⟩ := separate H a (fun t => E t b) (mem v0 (u1 0)) ![b]
      (by intro t; simp [Option.elim])
    exact ⟨c,(w c).mpr ⟨fun t h => s t ((hc t).mp h).1,D,hD,fun t ht =>
      (hc t).mpr ⟨q t (ht.mono fun i h => ((d i).mp h).1),
        r t (ht.mono fun i h => ((d i).mp h).2)⟩⟩,hc⟩
  · intro a ha
    obtain ⟨_,B,hb,q⟩ := (w a).mp ha
    obtain ⟨t,ht⟩ := pos B hb
    exact ⟨t,q t ht⟩
  intro G g u
  refine extSet H fun a => ⟨fun ha => ?_,u a⟩
  obtain ⟨B,hb,q⟩ := homogeneousTest Z ho mu hn L a
  obtain ⟨C,hC⟩ := separate H P (Fits E n R B) (fitsF (u1 0) (u1 1) (u1 2) v0)
    ![n,R,B] (by intro t; simp [Option.elim])
  have c := u C ((w C).mpr ⟨fun t h => (hp t).mp ((hC t).mp h).1,B,hb,
    fun t h => (hC t).mpr ⟨(hp t).mpr (h.mono (fil.1 B hb)).1,h⟩⟩)
  obtain ⟨d,hd,r⟩ := g.1.2.2.2 a C ha c
  obtain ⟨s,hs⟩ := g.2 d hd
  obtain ⟨sa,sc⟩ := (r s).mp hs
  exact (w a).mpr ⟨fun t h => (hp t).mp (g.1.1 a ha t h),B,hb,
    fun t ht => (q s t ((hC s).mp sc).2 ht).mp sa⟩

open Homogeneity

include H in
theorem cutExists (g : graphOn E x n) (sub : setIncl E m n) : ∃ t, cut E x m t := by
  obtain ⟨t,ht,_⟩ := existsRestriction E H x m
  exact ⟨t,restrOn H g sub ht,fun z h => ((ht z).mp h).1⟩

omit [Nonempty M] in
theorem cutAgree (g : graphOn E x n) (c : cut E x m t) : Agree E t x m := by
  intro i hi a
  refine ⟨valSub c.2,fun h => ?_⟩
  obtain ⟨b,hb,_⟩ := c.1.1.2 i hi
  have e := (g.1.2 i ((g.1.1 i).mpr ⟨a,h⟩)).unique (valSub c.2 hb) h
  exact e ▸ hb

include H in
theorem cutEq (g : graphOn E x n) (c : cut E x m t) (d : cut E x m s) : t = s :=
  graphEq H c.1 d.1 fun i hi a => (cutAgree g c i hi a).trans (cutAgree g d i hi a).symm

omit [Nonempty M] in
theorem cutSeq (g : finiteSeq E X n x) (c : cut E x m t) : finiteSeq E X m t :=
  ⟨c.1,fun i a h => g.2 i a (valSub c.2 h)⟩

omit [Nonempty M] in
theorem Fits.truncate (ht : Fits E n R B t) (c : cut E t m s) : Fits E m R B s :=
  ⟨cutSeq ht.1 c,fun i j a b ij ia jb => ht.2 i j a b ij (valSub c.2 ia) (valSub c.2 jb)⟩

def cutF (x m t : α) : Form α :=
  functionGraph t m ⊓ univ ((mem v0 (u1 t)).imp (mem v0 (u1 x)))

@[local simp] theorem satCut (v : α → M) (x m t : α) :
    Core.satisfies E (cutF x m t) v ↔ cut E (v x) (v m) (v t) := by
  simp [cutF,cut,setIncl,Option.elim]


include Z ho mu in
theorem push {W' : M} (hn : E n o) (hm : E m n) (L : Linear E o R)
    (w : FilterAt E k U n R W) (v : FilterAt E k U m R W') : pushes E k m n W' W := by
  obtain ⟨H,_⟩ := splitZ Z
  have ord := omegaOrder E H o ho
  have sub := (ord.2 n hn).1 m hm
  intro A hA
  rw [v]
  constructor
  · rintro ⟨_,B,hb,q⟩
    obtain ⟨P,hP⟩ := streamDomain H n k
    obtain ⟨C,hC⟩ := separate H P (fun r => ∃ t, cut E r m t ∧ E t A)
      (exist (cutF v1 (u2 0) v0 ⊓ mem v0 (u2 1))) ![m,A]
      (by intro r; simp [Option.elim])
    simp only [hP] at hC
    refine ⟨C,(w C).mpr ⟨fun t h => ((hC t).mp h).1,B,hb,?_⟩,hC⟩
    intro t ht
    obtain ⟨r,c⟩ := cutExists H ht.1.1 sub
    exact (hC t).mpr ⟨(ht.mono (mu.2.1.1.1.1.1.1 B hb)).1,r,c,q r (ht.truncate c)⟩
  rintro ⟨C,hc,c⟩
  obtain ⟨_,B,hb,q⟩ := (w C).mp hc
  obtain ⟨D,hd,d⟩ := homogeneousTest Z ho mu (ord.1 n hn m hm) L A
  obtain ⟨J,hj,j⟩ := mu.2.1.1.1.1.1.2.2.2 B D hb hd
  have ik : isInitial E k := (realInitial () (fun _ => k)).mp mu.1.1
  obtain ⟨t,ht⟩ := fitsExists H Z mu hj L (ord.1 n hn) (finiteWF H ho hn L)
    (ik.1.1 o (omegaSmall Z ho mu).1 n hn)
  obtain ⟨s,cs,sa⟩ := ((c t).mp (q t (ht.mono fun i h => ((j i).mp h).1))).2
  exact ⟨hA,D,hd,fun r hr => (d s r ((ht.truncate cs).mono
    fun i h => ((j i).mp h).2) hr).mp sa⟩


/- Only the prefix dependence and linearity of the assigned orders enter the finite construction. -/
structure Frame (E : M → M → Prop) (o X D V : M) : Prop where
  full : ∀ x, E x D ↔ finiteSeq E X o x
  vg : graphOn E V D
  lin : ∀ x R, graphValue E V x R → Linear E o R
  localOrder : ∀ x y R S, graphValue E V x R → graphValue E V y S →
    ∀ n, E n o → Agree E x y n → ∀ i, E i n → ∀ j, E j n →
      (graphValue E R i j ↔ graphValue E S i j)

def AtWord (E : M → M → Prop) (V n s R : M) :=
  ∃ x, graphValue E V x R ∧ cut E x n s

def atF (V n s R : α) : Form α :=
  exist (Core.eval (u1 V) v0 (u1 R) ⊓ cutF v0 (u1 n) (u1 s))

@[local simp] theorem satAt (v : α → M) (V n s R : α) :
    Core.satisfies E (atF V n s R) v ↔ AtWord E (v V) (v n) (v s) (v R) := by
  simp [atF,AtWord,Option.elim]

variable (d : Frame E o X D V) (ne : ∃ a, E a X)

omit [Nonempty M] in
theorem Frame.stream (a : Frame E o X D V) (h : graphValue E V x R) : finiteSeq E X o x :=
  (a.full x).mp ((a.vg.1.1 x).mpr ⟨R,h⟩)

omit [Nonempty M] in
theorem AtWord.graph (h : AtWord E V n s R) : graphOn E s n :=
  h.elim fun _ a => a.2.1

omit [Nonempty M] in
theorem AtWord.shorter (h : AtWord E V n s R) (c : cut E s m t) : AtWord E V m t R := by
  obtain ⟨x,hx,q⟩ := h
  exact ⟨x,hx,c.1,fun z hz => q.2 z (c.2 z hz)⟩

@[local simp] theorem satEq (v : α → M) (i j : α) :
    Core.satisfies E (Core.eq i j) v ↔ v i = v j := Iff.rfl

include H ho d ne in
theorem extendWord (hn : E n o) (hs : finiteSeq E X n s) : ∃ R, AtWord E V n s R := by
  obtain ⟨b,hb⟩ := ne
  obtain ⟨x,hx,q⟩ := buildGraph H o
    (fun i a => graphValue E s i a ∨ (¬ E i n ∧ a = b))
    (Core.eval (u2 0) v1 v0 ⊔ (mem v1 (u2 1)).not ⊓ Core.eq v0 (u2 2)) ![s,n,b]
    (by intro i a; simp [instanceRel,Option.elim]) (by
      intro i _
      by_cases h : E i n
      · simp only [h,not_true,false_and,or_false]
        exact hs.1.1.2 i h
      refine ⟨b,.inr ⟨h,rfl⟩,fun a u => ?_⟩
      exact (u.resolve_left fun g => h ((hs.1.1.1 i).mpr ⟨a,g⟩)).2)
  have seq : finiteSeq E X o x := by
    refine ⟨hx,fun i a g => ?_⟩
    rcases ((q i a).mp g).2 with h|⟨_,rfl⟩
    · exact hs.2 i a h
    · exact hb
  obtain ⟨R,hR,_⟩ := d.vg.1.2 x ((d.full x).mpr seq)
  refine ⟨R,x,hR,hs.1,fun z hz => ?_⟩
  obtain ⟨i,hi,a,p⟩ := hs.1.2 z hz
  obtain ⟨w,hw,r⟩ := (q i a).mpr ⟨(omegaOrder E H o ho).1 n hn i hi,.inl ⟨z,hz,p⟩⟩
  exact (pairExists E H i a).unique r p ▸ hw

omit [Nonempty M] in
theorem transfer (a : Frame E o X D V) (hn : E n o)
    (r : AtWord E V n s R) (q : AtWord E V n s S) (ht : Fits E n R B t) : Fits E n S B t := by
  obtain ⟨x,hx,c⟩ := r
  obtain ⟨y,hy,b⟩ := q
  have ag := (cutAgree (a.stream hx).1 c).flip.chain (cutAgree (a.stream hy).1 b) (fun _ h => h)
  refine ⟨ht.1,fun i j l p ij il jp => ht.2 i j l p ?_ il jp⟩
  exact (a.localOrder x y R S hx hy n hn ag i ((ht.1.1.1.1 i).mpr ⟨l,il⟩)
    j ((ht.1.1.1.1 j).mpr ⟨p,jp⟩)).mpr ij


def filterF (k U n R W : α) : Form α :=
  univ ((mem v0 (u1 W)).iff (largeF (u1 k) (u1 U) (u1 n) (u1 R) v0))

@[local simp] theorem satFilter (v : α → M) (k U n R W : α) :
    Core.satisfies E (filterF k U n R W) v ↔ FilterAt E (v k) (v U) (v n) (v R) (v W) := by
  simp [filterF,FilterAt,Option.elim]

def Row (E : M → M → Prop) (k U V s W : M) :=
  ∀ n R, AtWord E V n s R → FilterAt E k U n R W

def rowF (k U V s W : α) : Form α :=
  univ (univ ((atF (u2 V) v1 (u2 s) v0).imp (filterF (u2 k) (u2 U) v1 v0 (u2 W))))

@[local simp] theorem satRow (v : α → M) (k U V s W : α) :
    Core.satisfies E (rowF k U V s W) v ↔ Row E (v k) (v U) (v V) (v s) (v W) := by
  simp [rowF,Row,Option.elim]

def Rows (E : M → M → Prop) (o X k U V μ : M) :=
  (∃ I, (∀ s, E s I ↔ word E o X s) ∧ graphOn E μ I) ∧
  ∀ s W, graphValue E μ s W ↔ word E o X s ∧ Row E k U V s W

include H ho d ne in
theorem makeRows (k U : M) : ∃ μ, Rows E o X k U V μ := by
  obtain ⟨I,hI,_⟩ := (finiteSequences E H o ho X).1
  obtain ⟨μ,g,w⟩ := buildGraph H I (Row E k U V)
    (rowF (u2 0) (u2 1) (u2 2) v1 v0) ![k,U,V]
    (by intro s W; simp [instanceRel,Option.elim]) (by
      intro s hs
      obtain ⟨n,hn,seq⟩ := (hI s).mp hs
      obtain ⟨R,hR⟩ := extendWord H ho d ne hn seq
      obtain ⟨W,hW,u⟩ := filterExists H k U n R
      refine ⟨W,?_,fun W' w' => u W' (w' n R hR)⟩
      intro m S hS
      have e := domainEq H hS.graph seq.1
      subst m
      intro A
      rw [hW]
      constructor
      · rintro ⟨sub,B,hb,q⟩
        exact ⟨sub,B,hb,fun t ht => q t (transfer d hn hS hR ht)⟩
      rintro ⟨sub,B,hb,q⟩
      exact ⟨sub,B,hb,fun t ht => q t (transfer d hn hR hS ht)⟩)
  exact ⟨μ,⟨I,hI,g⟩,fun s W => (w s W).trans (and_congr_left' (hI s))⟩

def Zip (E : M → M → Prop) (n s t p : M) :=
  graphOn E p n ∧ ∀ i, E i n → ∃ a b c, graphValue E s i a ∧ graphValue E t i b ∧
    graphValue E p i c ∧ kuratowski E a b c

def zipF (n s t p : α) : Form α :=
  functionGraph p n ⊓ univ ((mem v0 (u1 n)).imp (exist (exist (exist
    (Core.eval (u4 s) v3 v2 ⊓ Core.eval (u4 t) v3 v1 ⊓ Core.eval (u4 p) v3 v0 ⊓
      Core.pair v2 v1 v0)))))

@[local simp] theorem satZip (v : α → M) (n s t p : α) :
    Core.satisfies E (zipF n s t p) v ↔ Zip E (v n) (v s) (v t) (v p) := by
  simp [zipF,Zip,Option.elim,and_assoc]

variable {p q : M}
include H in
theorem zipExists (gs : graphOn E s n) (gt : graphOn E t n) : ∃ p, Zip E n s t p := by
  obtain ⟨p,g,w⟩ := buildGraph H n
    (fun i c => ∃ a b, graphValue E s i a ∧ graphValue E t i b ∧ kuratowski E a b c)
    (exist (exist (Core.eval (u4 0) v3 v1 ⊓ Core.eval (u4 1) v3 v0 ⊓ Core.pair v1 v0 v2)))
    ![s,t] (by intro i c; simp [instanceRel,Option.elim,and_assoc]) (by
      intro i hi
      obtain ⟨a,ha,u⟩ := gs.1.2 i hi
      obtain ⟨b,hb,v⟩ := gt.1.2 i hi
      obtain ⟨c,hc,q⟩ := pairExists E H a b
      refine ⟨c,⟨a,b,ha,hb,hc⟩,?_⟩
      rintro l ⟨x,y,hx,hy,h⟩
      rw [u x hx,v y hy] at h
      exact q l h)
  refine ⟨p,g,fun i hi => ?_⟩
  obtain ⟨c,hc,_⟩ := g.1.2 i hi
  obtain ⟨a,b,ha,hb,h⟩ := ((w i c).mp hc).2
  exact ⟨a,b,c,ha,hb,hc,h⟩

include H in
theorem zipUnique {r u : M} (a : Zip E n s t p) (b : Zip E n r u p)
    (gs : graphOn E s n) (gt : graphOn E t n) (gr : graphOn E r n) (gu : graphOn E u n) :
    s = r ∧ t = u := by
  have h (i) (hi : E i n) : (∀ x, graphValue E s i x ↔ graphValue E r i x) ∧
      ∀ y, graphValue E t i y ↔ graphValue E u i y := by
    obtain ⟨l,m,c,hl,hm,hc,v⟩ := a.2 i hi
    obtain ⟨x,y,d,hx,hy,hd,w⟩ := b.2 i hi
    obtain ⟨rfl,rfl⟩ := (pairEquality E H l m x y c d v w).mp ((a.1.1.2 i hi).unique hc hd)
    exact ⟨fun z => ⟨fun g => (gs.1.2 i hi).unique hl g ▸ hx,
      fun g => (gr.1.2 i hi).unique hx g ▸ hl⟩,
      fun z => ⟨fun g => (gt.1.2 i hi).unique hm g ▸ hy,
      fun g => (gu.1.2 i hi).unique hy g ▸ hm⟩⟩
  exact ⟨graphEq H gs gr fun i hi => (h i hi).1,graphEq H gt gu fun i hi => (h i hi).2⟩

/- Tree elements are actual sequences of ordered pairs. Zip relates such a sequence to the two coordinate graphs. -/
def Entry (E : M → M → Prop) (o k V p : M) :=
  ∃ n, E n o ∧ ∃ s t R, AtWord E V n s R ∧ Fits E n R k t ∧ Zip E n s t p

def entryF (o k V p : α) : Form α :=
  exist (mem v0 (u1 o) ⊓ exist (exist (exist
    (atF (u4 V) v3 v2 v0 ⊓ fitsF v3 v0 (u4 k) v1 ⊓ zipF v3 v2 v1 (u4 p)))))

@[local simp] theorem satEntry (v : α → M) (o k V p : α) :
    Core.satisfies E (entryF o k V p) v ↔ Entry E (v o) (v k) (v V) (v p) := by
  simp [entryF,Entry,Option.elim,and_assoc]

omit [Nonempty M] in
theorem entryValues (a : Frame E o X D V) (h : Entry E o k V p) :
    ∃ n, E n o ∧ graphOn E p n ∧
    ∀ i c, graphValue E p i c → ∃ l b, E l X ∧ E b k ∧ kuratowski E l b c := by
  obtain ⟨n,hn,s,t,R,⟨x,hx,c⟩,ht,g,w⟩ := h
  refine ⟨n,hn,g,fun i y hy => ?_⟩
  have hi := (g.1.1 i).mpr ⟨y,hy⟩
  obtain ⟨l,b,z,hl,hb,hz,h⟩ := w i hi
  exact ⟨l,b,(a.stream hx).2 i l (valSub c.2 hl),ht.1.2 i b hb,
    (g.1.2 i hi).unique hz hy ▸ h⟩


def Built (E : M → M → Prop) (o k V T : M) := ∀ p, E p T ↔ Entry E o k V p

include H ho d in
theorem makeTree (k : M) : ∃ T, Built E o k V T ∧ tree E o X k T := by
  obtain ⟨Y,hY,_⟩ := existsProduct E H X k
  obtain ⟨I,hI,_⟩ := (finiteSequences E H o ho Y).1
  obtain ⟨T,hT⟩ := separate H I (Entry E o k V)
    (entryF (u1 0) (u1 1) (u1 2) v0) ![o,k,V] (by intro p; simp [Option.elim])
  have b : Built E o k V T := by
    intro p
    refine (hT p).trans (and_iff_right_of_imp fun h => ?_)
    obtain ⟨n,hn,g,v⟩ := entryValues d h
    refine (hI p).mpr ⟨n,hn,g,fun i c hc => ?_⟩
    obtain ⟨x,y,hx,hy,q⟩ := v i c hc
    exact (hY c).mpr ⟨x,hx,y,hy,q⟩
  refine ⟨T,b,fun p hp => entryValues d ((b p).mp hp),?_⟩
  intro p hp n g m hm q c
  obtain ⟨l,hl,s,t,R,a,h,z⟩ := (b p).mp hp
  have e := domainEq H z.1 g
  subst l
  have ord := omegaOrder E H o ho
  have sub := (ord.2 n hl).1 m hm
  obtain ⟨r,cr⟩ := cutExists H a.graph sub
  obtain ⟨u,cu⟩ := cutExists H h.1.1 sub
  refine (b q).mpr ⟨m,ord.1 n hl m hm,r,u,R,a.shorter cr,h.truncate cu,c.1,fun i hi => ?_⟩
  obtain ⟨x,y,v,hx,hy,hv,w⟩ := z.2 i (sub i hi)
  exact ⟨x,y,v,(cutAgree a.graph cr i hi x).mpr hx,(cutAgree h.1.1 cu i hi y).mpr hy,
    (cutAgree g c i hi v).mpr hv,w⟩

variable (built : Built E o k V T)
include H d built in
theorem nodeIff (hn : E n o) (a : AtWord E V n s R) (gt : graphOn E t n) :
    node E T n s t ↔ Fits E n R k t := by
  constructor
  · rintro ⟨p,hp,z⟩
    obtain ⟨l,_,r,u,S,b,h,w⟩ := (built p).mp hp
    have e := domainEq H w.1 z.1
    subst l
    obtain ⟨rfl,rfl⟩ := zipUnique H z w a.graph gt b.graph h.1.1
    exact transfer d hn b a h
  intro ht
  obtain ⟨p,z⟩ := zipExists H a.graph gt
  exact ⟨p,(built p).mpr ⟨n,hn,s,t,R,a,ht,z⟩,z⟩


include H in
theorem fitsWF (ok : isOrdSet E k) (h : Fits E o R k t) : minimalProperty E o R := by
  intro b sub ne
  obtain ⟨r,hr,_⟩ := existsRestriction E H t b
  have g := restrOn H h.1.1 sub hr
  have c : cut E t b r := ⟨g,fun z hz => ((hr z).mp hz).1⟩
  obtain ⟨A,hA,_⟩ := existsRange E H r
  have sa : setIncl E A k := by
    intro a ha
    obtain ⟨i,hi⟩ := (hA a).mp ha
    exact h.1.2 i a (valSub c.2 hi)
  obtain ⟨l,hl⟩ := ne
  obtain ⟨v,hv,_⟩ := g.1.2 l hl
  obtain ⟨a,ha,w⟩ := ok.2.1 A sa ⟨v,(hA v).mpr ⟨l,hv⟩⟩
  obtain ⟨i,hi⟩ := (hA a).mp ha
  refine ⟨i,(g.1.1 i).mpr ⟨a,hi⟩,fun j hj ji => ?_⟩
  obtain ⟨y,hy,_⟩ := g.1.2 j hj
  exact w y ((hA y).mpr ⟨j,hy⟩) (h.2 j i y a ji (valSub c.2 hy) (valSub c.2 hi))

include H ho in
theorem commonLength {i j : M} (hi : E i o) (hj : E j o) : ∃ n, E n o ∧ E i n ∧ E j n := by
  have ord := omegaOrder E H o ho
  obtain ⟨a,ha,sa⟩ := ho.1.2 i hi
  obtain ⟨b,hb,sb⟩ := ho.1.2 j hj
  rcases (ord.2 i hi).2.2.2.1 j hj with h|h|h
  · exact ⟨a,ha,(sa i).mpr (.inr rfl),(sa j).mpr (.inl h)⟩
  · exact ⟨b,hb,(sb i).mpr (.inr h.symm),(sb j).mpr (.inr rfl)⟩
  exact ⟨b,hb,(sb i).mpr (.inl h),(sb j).mpr (.inr rfl)⟩

include Z ho mu d built in
theorem projection (hR : graphValue E V x R) :
    projects E o X k T x ↔ minimalProperty E o R := by
  obtain ⟨H,_⟩ := splitZ Z
  have ik : isInitial E k := (realInitial () (fun _ => k)).mp mu.1.1
  have hx := d.stream hR
  constructor
  · rintro ⟨_,z,hz,w⟩
    refine fitsWF H ik.1 (t := z) ⟨hz,?_⟩
    intro i j a b ij ia jb
    obtain ⟨n,hn,hi,hj⟩ := commonLength H ho ((hz.1.1.1 i).mpr ⟨a,ia⟩)
      ((hz.1.1.1 j).mpr ⟨b,jb⟩)
    obtain ⟨s,t,cs,ct,h⟩ := w n hn
    have ft := (nodeIff H d built hn (R := R) ⟨x,hR,cs⟩ ct.1).mp h
    exact ft.2 i j a b ij ((cutAgree hz.1 ct i hi a).mpr ia) ((cutAgree hz.1 ct j hj b).mpr jb)
  intro wf
  obtain ⟨z,hz⟩ := fitsExists H Z mu mu.2.1.1.1.1.1.2.1 (d.lin x R hR)
    (fun _ h => h) wf (omegaSmall Z ho mu).1
  refine ⟨hx,z,hz.1,fun n hn => ?_⟩
  have sub := (omegaOrder E H o ho).1 n hn
  obtain ⟨s,cs⟩ := cutExists H hx.1 sub
  obtain ⟨t,ct⟩ := cutExists H hz.1.1 sub
  exact ⟨s,t,cs,ct,(nodeIff H d built hn (R := R) ⟨x,hR,cs⟩ ct.1).mpr (hz.truncate ct)⟩


variable {μ : M} (rows : Rows E o X k U V μ)
/- Choose the measure-one sets simultaneously inside the model, then embed the full well-order into their common intersection. -/
include Z ho mu d rows built in
theorem commonWitness (hx : projects E o X k T x) : simultaneous E o k μ x := by
  obtain ⟨H,ac⟩ := splitZ Z
  obtain ⟨R,hR,_⟩ := d.vg.1.2 x ((d.full x).mpr hx.1)
  have wf := (projection Z ho mu d built hR).mp hx
  intro Y g h
  let p : Form (Option (Option (Fin 3))) :=
    mem v0 (u2 0) ⊓ exist (Core.eval (u3 1) v2 v0 ⊓ testF v2 (u3 2) v0 v1)
  have sp (n B) : instanceRel E p ![U,Y,R] n B ↔
      E B U ∧ ∃ A, graphValue E Y n A ∧ Test E n R A B := by
    simp [instanceRel,p,Option.elim]
  have tot (n) (hn : E n o) : ∃ B, instanceRel E p ![U,Y,R] n B := by
    obtain ⟨s,W,A,c,hw,ha,u⟩ := h n hn
    have w := ((rows.2 s W).mp hw).2 n R ⟨x,hR,c⟩
    obtain ⟨_,B,hb,q⟩ := (w A).mp u
    exact ⟨B,(sp n B).mpr ⟨hb,A,ha,q⟩⟩
  obtain ⟨C,hc,w⟩ := gather H ac mu (omegaSmall Z ho mu).2 p ![U,Y,R] tot
    (fun n _ B b => ((sp n B).mp b).1)
  obtain ⟨z,hz⟩ := fitsExists H Z mu hc (d.lin x R hR) (fun _ u => u) wf (omegaSmall Z ho mu).1
  refine ⟨z,(hz.mono (mu.2.1.1.1.1.1.1 C hc)).1,fun n hn => ?_⟩
  obtain ⟨B,hb,sub⟩ := w n hn
  obtain ⟨A,ha,q⟩ := ((sp n B).mp hb).2
  obtain ⟨t,ct⟩ := cutExists H hz.1.1 ((omegaOrder E H o ho).1 n hn)
  exact ⟨A,t,ha,ct,q t ((hz.truncate ct).mono sub)⟩

include Z ho mu d ne rows built in
theorem data : filterData E o X k T k μ := by
  obtain ⟨H,_⟩ := splitZ Z
  refine ⟨rows.1,fun n hn s hs W hw => ?_⟩
  obtain ⟨R,a⟩ := extendWord H ho d ne hn hs
  have w := ((rows.2 s W).mp hw).2 n R a
  have L : Linear E o R := a.elim fun x h => d.lin x R h.1
  obtain ⟨P,hP⟩ := streamDomain H n k
  refine ⟨⟨P,hP,ultra Z ho mu hn L w hP,complete Z mu w hP⟩,?_,?_⟩
  · obtain ⟨A,hA⟩ := separate H P (Fits E n R k) (fitsF (u1 0) (u1 1) (u1 2) v0)
      ![n,R,k] (by intro t; simp [Option.elim])
    refine ⟨A,?_,(w A).mpr ⟨fun t h => ((hA t).mp h).2.1,k,mu.2.1.1.1.1.1.2.1,
      fun t h => (hA t).mpr ⟨(hP t).mpr h.1,h⟩⟩⟩
    intro t
    rw [hA,hP]
    exact and_congr_right fun ht => (nodeIff H d built hn a ht.1).symm
  intro m hm r c W' hw'
  exact push Z ho mu hn hm L w (((rows.2 r W').mp hw').2 m R (a.shorter c))

theorem startingTree : Expected.startingTree.{u} := by
  intro M _ E Z o ho k hk X ne count D full F closed
  obtain ⟨H,_⟩ := splitZ Z
  obtain ⟨U,mu⟩ := HomogeneousTuples.obtainMeasure E Z k hk
  obtain ⟨e,he⟩ := InternalTrees.enumeration E Z o ho
  obtain ⟨G,V,a⟩ := InternalTrees.construction E Z o ho e he X D F closed
  have d : Frame E o X D V := by
    refine ⟨full,a.2.1,?_,a.2.2.2⟩
    intro x R hR
    have hx := (a.2.1.1.1 x).mpr ⟨R,hR⟩
    obtain ⟨S,hS,_⟩ := a.1.1.2 x hx
    obtain ⟨_,ir,tr,tot,_⟩ := (a.2.2.1 x hx S R hS hR).2.2.2.1
    exact ⟨ir,tr,tot⟩
  obtain ⟨T,b,treeT⟩ := makeTree H ho d k
  obtain ⟨μ,r⟩ := makeRows H ho d ne k U
  have ik : isInitial E k := (realInitial () (fun _ => k)).mp mu.1.1
  refine ⟨T,⟨μ,⟨Z,ho,ne,count,ik.1,treeT,mu.1⟩,data Z ho mu d ne b r,
    fun x => commonWitness Z ho mu d b r⟩,fun x hx => ?_⟩
  obtain ⟨S,hS,_⟩ := a.1.1.2 x hx
  obtain ⟨R,hR,_⟩ := a.2.1.1.2 x hx
  exact (projection Z ho mu d b hR).trans (a.2.2.1 x hx S R hS hR).2.2.2.2

end PC2D1.FND06.StartingTree
