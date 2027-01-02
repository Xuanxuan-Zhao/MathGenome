import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C05_02
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ParentFragment
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ChangeBase
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Recursion
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Mostowski
import Batteries.Tactic.OpenPrivate

open JointFoundations.FND02 JointFoundations.FND02.Core FirstOrder.Language
open JointFoundations.FND02.Core.Absolute JointFoundations.FND02.Core.ClassRec
open private minimalMember extMembers from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder
open private representOn from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_03
universe u
namespace PC2D1.FND06.ParentFragment
open InternalIteration ChangeBase.OrdCode
variable {V : Type u} [Nonempty V] {E : V → V → Prop} (Z : modelsZF E)

local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "v5" => some (some (some (some (some none))))

def orderFormula : Rel 0 :=
  Core.exist (Core.exist (Core.exist (Core.exist
    (Core.pair v3 v2 v5 ⊓ (Core.pair v1 v0 v4 ⊓ beforeF v3 v2 v1 v0)))))

theorem pairR' {α : Type} (x y z : α) (s : α → V) :
    @Formula.Realize L V (Core.interpret E) α (Core.pair x y z) s ↔
      kuratowski E (s x) (s y) (s z) := (graphFormulas E s x y z).1

theorem evalR' {α : Type} (x y z : α) (s : α → V) :
    @Formula.Realize L V (Core.interpret E) α (Core.eval x y z) s ↔
      graphValue E (s x) (s y) (s z) := (graphFormulas E s x y z).2.1

section
include Z
set_option maxHeartbeats 800000 in
theorem orderGraph (D : V) :
    ∃ R, ∀ i, E i D → ∀ j, E j D → ∀ x y a b,
      kuratowski E x y i → kuratowski E a b j →
      (graphValue E R i j ↔ PreExtender.PairBefore E x y a b) := by
  let _ := Core.interpret E
  obtain ⟨R,hR⟩ := representOn Z ⊤ orderFormula Fin.elim0 D
  refine ⟨R,fun i hi j hj x y a b k l => (hR i hi j hj).trans ?_⟩
  have h : instanceRel E orderFormula Fin.elim0 i j ↔
      ∃ x y a b, kuratowski E x y i ∧ kuratowski E a b j ∧ PreExtender.PairBefore E x y a b := by
    unfold instanceRel Core.satisfies orderFormula
    simp only [existClause,Formula.realize_inf,pairR',beforeF,maximumF,
      Formula.realize_sup,eqR,memR,Option.elim]
    rfl
  constructor
  · intro e
    obtain ⟨_,_,_,_,s,t,u⟩ := h.mp e.2
    obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique k s
    obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique l t
    exact u
  exact fun u => ⟨fun a => a,h.mpr ⟨x,y,a,b,k,l,u⟩⟩

theorem leastCode (A p : V) (ne : ∃ i, E i A ∧ ∃ z, graphValue E p i z) :
    ∃ i, E i A ∧ ∃ z, graphValue E p i z ∧
      ∀ j, E j A → ∀ w, graphValue E p j w → ¬ E w z := by
  obtain ⟨f,hf⟩ := (existsRestriction E Z p A).exists
  obtain ⟨b,hb⟩ := (existsRange E Z f).exists
  have val (z) : E z b ↔ ∃ i, E i A ∧ graphValue E p i z := by
    rw [hb]
    constructor
    · rintro ⟨i,t,ht,k⟩
      obtain ⟨hp,j,hj,y,l⟩ := (hf t).mp ht
      obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique k l
      exact ⟨i,hj,t,hp,k⟩
    rintro ⟨i,hi,t,ht,k⟩
    exact ⟨i,t,(hf t).mpr ⟨ht,i,hi,z,k⟩,k⟩
  obtain ⟨i,hi,z,g⟩ := ne
  obtain ⟨w,hw,m⟩ := minimalMember Z b ⟨z,(val z).mpr ⟨i,hi,g⟩⟩
  obtain ⟨j,hj,h⟩ := (val w).mp hw
  exact ⟨j,hj,w,h,fun l hl u hu => m u ((val u).mpr ⟨l,hl,hu⟩)⟩

theorem badSet (D p f : V) :
    ∃ A, ∀ i, E i A ↔ E i D ∧ ∃ z, graphValue E p i z ∧ ¬ graphValue E f i z := by
  let _ := Core.interpret E
  let q : Form (Option (Fin 2)) := Core.exist
    (Core.eval (some (some 0)) v1 v0 ⊓ (Core.eval (some (some 1)) v1 v0).not)
  obtain ⟨A,h⟩ := (exactSubset E Z q ![p,f] D).exists
  refine ⟨A,fun i => (h i).trans ?_⟩
  unfold JointFoundations.FND02.satisfies Core.satisfies q
  simp only [existClause,Formula.realize_inf,Formula.realize_not,evalR',Option.elim]
  rfl

variable {P : Set V} [Nonempty P] (tr : Down E P) (H : modelsZF (sub E P))
include tr H

/-- Descend an ambient enumeration of a parent relation onto an ordinal.
Only the relation, its field and their elements need to be in the parent. -/
theorem descend (D R : P) (p k : V) (ord : isOrdSet E k)
    (total : ∀ i : P, sub E P i D → ∃ z, graphValue E p i.val z)
    (uniq : ∀ i : P, sub E P i D → ∀ z w, graphValue E p i.val z →
      graphValue E p i.val w → z = w)
    (bound : ∀ i : P, sub E P i D → ∀ z, graphValue E p i.val z → E z k)
    (onto : ∀ z, E z k → ∃ i : P, sub E P i D ∧ graphValue E p i.val z)
    (rel : ∀ i j : P, sub E P i D → sub E P j D → ∀ z w,
      graphValue E p i.val z → graphValue E p j.val w →
      (graphValue (sub E P) R i j ↔ E z w)) :
    ∃ f : P, graphOn (sub E P) f D ∧ ∀ i : P, sub E P i D →
      ∀ z, graphValue E p i.val z → graphValue E f.val i.val z := by
  have wf : Core.Recursion.minimalProperty (sub E P) D R := by
    intro A inc ne
    obtain ⟨a,ha⟩ := ne
    obtain ⟨i,hi,z,hz,m⟩ := leastCode Z A.val p ⟨a.val,ha,total a (inc a ha)⟩
    let I : P := ⟨i,tr _ _ hi A.property⟩
    refine ⟨I,hi,fun j hj h => ?_⟩
    obtain ⟨w,hw⟩ := total j (inc j hj)
    exact m _ hj _ hw ((rel j I (inc j hj) (inc I hi) w z hw hz).mp h)
  obtain ⟨f,g,rank⟩ := Recursion.treeRank _ H D R wf
  refine ⟨f,g,?_⟩
  obtain ⟨A,hA⟩ := badSet Z D.val p f.val
  intro a ha b hb
  by_contra bad
  obtain ⟨i,hi,z,hz,m⟩ := leastCode Z A p
    ⟨a.val,(hA _).mpr ⟨ha,b,hb,bad⟩,b,hb⟩
  obtain ⟨idom,u,hu,fail⟩ := (hA i).mp hi
  let I : P := ⟨i,tr _ _ idom D.property⟩
  obtain rfl := uniq I idom z u hz hu
  have ih (j : P) (hj : sub E P j D) (w) (hw : graphValue E p j.val w)
      (lt : E w z) : graphValue E f.val j.val w := by
    by_contra no
    exact m _ ((hA _).mpr ⟨hj,w,hw,no⟩) w hw lt
  obtain ⟨y,hy⟩ := (g.1.2 I idom).exists
  have eqn := (rank I idom y hy).2.1
  have zo := ordMember ord (bound I idom _ hz)
  have e : y.val = z := by
    apply extMembers Z
    intro t
    constructor
    · intro ty
      let T : P := ⟨t,tr _ _ ty y.property⟩
      obtain ⟨j,hj,r,v,hv,l⟩ := (eqn T).mp ty
      obtain ⟨w,hw⟩ := total j hj
      have wz := (rel j I hj idom w z hw hz).mp r
      have vw := (((graphIff tr f D).mp g).1.2 j.val hj).unique
        ((valueIff tr _ _ _).mp hv) (ih j hj w hw wz)
      rw [← vw] at wz
      rcases l with l|l
      · exact zo.1 _ wz t l
      · exact (congrArg (fun q : P => E q.val z) l).mpr wz
    · intro tz
      obtain ⟨j,hj,hjv⟩ := onto t (ord.1 z (bound I idom _ hz) t tz)
      have ft := ih j hj t hjv tz
      let T : P := ⟨t,(valueMem tr (f := f) ft).2⟩
      exact (eqn T).mpr ⟨j,hj,(rel j I hj idom t z hjv hz).mpr tz,T,
        (valueIff tr f j T).mpr ft,.inr rfl⟩
  apply fail
  rw [← e]
  exact (valueIff tr f I y).mp hy

open PreExtender (Below)

theorem groundGraph {k : P} {p : V} (c : Coding E p k.val)
    (C : PreExtender.Coding (sub E P) k)
    (law : ∀ x y, Pair E p x.val.val y.val.val (C.pair x y).val.val) :
    C.coded := by
  obtain ⟨D,d⟩ := (existsProduct _ H k k).exists
  obtain ⟨R,r⟩ := orderGraph H D
  let K := Below (sub E P) k
  have split (i : P) (hi : sub E P i D) :
      ∃ x y : K, kuratowski (sub E P) x.val y.val i := by
    obtain ⟨x,hx,y,hy,l⟩ := (d i).mp hi
    exact ⟨⟨x,hx⟩,⟨y,hy⟩,l⟩
  have read (x y : K) (i : P) (l : kuratowski (sub E P) x.val y.val i) :
      graphValue E p i.val (C.pair x y).val.val := by
    obtain ⟨j,hj,g⟩ := law x y
    rw [(pairExists E Z _ _).unique (pairUp tr l) hj]
    exact g
  have unique (i : P) (hi : sub E P i D) (z w)
      (a : graphValue E p i.val z) (b : graphValue E p i.val w) : z = w := by
    obtain ⟨x,y,l⟩ := split i hi
    exact (c.2.1 _ _ x.property y.property).unique ⟨_,pairUp tr l,a⟩ ⟨_,pairUp tr l,b⟩
  have tot (i : P) (hi : sub E P i D) : ∃ z, graphValue E p i.val z := by
    obtain ⟨x,y,l⟩ := split i hi
    exact ⟨_,read x y i l⟩
  have bd (i : P) (hi : sub E P i D) (z) (a : graphValue E p i.val z) : E z k.val := by
    obtain ⟨x,y,l⟩ := split i hi
    rw [unique i hi _ _ a (read x y i l)]
    exact (C.pair x y).property
  have onto (z) (hz : E z k.val) : ∃ i : P, sub E P i D ∧ graphValue E p i.val z := by
    let t : K := ⟨⟨z,tr _ _ hz k.property⟩,hz⟩
    obtain ⟨x,y,e⟩ := C.onto t
    obtain ⟨i,l⟩ := (pairExists _ H x.val y.val).exists
    have g := read x y i l
    rw [e] at g
    exact ⟨i,(d i).mpr ⟨_,x.property,_,y.property,l⟩,g⟩
  have rel (i j : P) (hi : sub E P i D) (hj : sub E P j D) (z w)
      (a : graphValue E p i.val z) (b : graphValue E p j.val w) :
      graphValue (sub E P) R i j ↔ E z w := by
    obtain ⟨x,y,l⟩ := split i hi
    obtain ⟨s,t,m⟩ := split j hj
    rw [unique i hi _ _ a (read x y i l),unique j hj _ _ b (read s t j m)]
    exact (r i hi j hj _ _ _ _ l m).trans (C.order x y s t).symm
  obtain ⟨f,g,hf⟩ := descend Z tr H D R p k.val c.1 tot unique bd onto rel
  have code (x y : K) (i : P) (l : kuratowski (sub E P) x.val y.val i) :
      graphValue (sub E P) f i (C.pair x y).val :=
    (valueIff tr _ _ _).mpr
      (hf i ((d i).mpr ⟨_,x.property,_,y.property,l⟩) _ (read x y i l))
  refine ⟨f,fun i z => ⟨?_,?_⟩⟩
  · intro h
    have hi := (g.1.1 i).mpr ⟨z,h⟩
    obtain ⟨x,y,l⟩ := split i hi
    exact ⟨x,y,l,(g.1.2 i hi).unique (code x y i l) h⟩
  rintro ⟨x,y,l,rfl⟩
  exact code x y i l

end

open ExtenderTruth ExtenderTruth.Codes
variable {M Q : Type u} {B : PreExtender.Base M Q}

theorem decodeGround [Nonempty Q] (zf : modelsZF B.s) {f : Q}
    (hf : ∀ i z, graphValue B.s f i z ↔
      ∃ x y, kuratowski B.s x.val y.val i ∧ (B.ground.pair x y).val = z)
    (n : ℕ) (t : Fin (n+1) → B.K) (z : Fin (n+1) → Q) :
    decode B.s f n (ground (PreExtender.tuple B.small.pair n t)) z ↔ z = ground ∘ t := by
  have step (x y : B.K) (a b : Q) :
      Codes.join B.s f a b (ground (B.small.pair x y)) ↔ a = ground x ∧ b = ground y := by
    unfold ground
    rw [B.samePair]
    constructor
    · rintro ⟨i,l,h⟩
      obtain ⟨u,v,k,e⟩ := (hf _ _).mp h
      obtain ⟨rfl,rfl⟩ := B.ground.inj _ _ _ _ (Subtype.ext e)
      exact ChangeBase.pairUnique l k
    · rintro ⟨rfl,rfl⟩
      obtain ⟨i,k⟩ := (pairExists _ zf (B.identify x).val (B.identify y).val).exists
      exact ⟨i,k,(hf _ _).mpr ⟨_,_,k,rfl⟩⟩
  induction n with
  | zero =>
    rw [decode]
    exact ⟨fun e => funext fun i => Subsingleton.elim (0 : Fin 1) i ▸
      (show z 0 = ground (t 0) from e),fun e => congrFun e 0⟩
  | succ n ih =>
    rw [decode,PreExtender.tuple]
    simp only [step]
    constructor
    · rintro ⟨_,⟨rfl,l⟩,d⟩
      have eqn := (ih (fun i => t i.castSucc) (fun i => z i.castSucc)).mp d
      exact funext (Fin.lastCases l (fun i => congrFun eqn i))
    · rintro rfl
      exact ⟨_,⟨rfl,rfl⟩,(ih (fun i => t i.castSucc) _).mpr rfl⟩

theorem decodersOfGraph [Nonempty Q] (zf : modelsZF B.s) (code : B.ground.coded) :
    Decoders B := by
  classical
  obtain ⟨f,hf⟩ := code
  intro n
  obtain ⟨ι,fi,q,slot,hq⟩ := decD B.s f n (none : Option (Fin (n+1))) some
  let _ := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  let param (i : ι) := (slot i).elim (fun _ => B.cut) id
  let varmap (i : ι) : Option (Fin (n+1) ⊕ Fin (Fintype.card ι)) :=
    (slot i).elim (Option.map Sum.inl) (fun _ => some (.inr (e i)))
  refine ⟨_,Formula.relabel varmap q,param ∘ e.symm,fun t z => ?_⟩
  let _ := Core.interpret B.s
  let x := ground (PreExtender.tuple B.small.pair n t)
  refine Formula.realize_relabel.trans (Iff.trans ?_ (decodeGround (B := B) zf hf n t z))
  refine Iff.trans ?_ (hq (fun i => i.elim x z))
  apply iff_of_eq
  unfold JointFoundations.FND02.satisfies Core.satisfies
  congr 1
  funext i
  simp only [Function.comp_apply,varmap]
  cases h : slot i with
  | inl a => cases a <;> rfl
  | inr => simp [param,h]

theorem fullFragment [Nonempty Q] (h : SetTheory.models B.s Core.ZFC)
    (code : B.ground.coded) : Fragment B := by
  have zf : modelsZF B.s := fun σ hσ => h σ (.inr hσ)
  have ac := h Core.choiceAx (.inl rfl)
  apply fragmentOfInstances (decodersOfGraph zf code)
  · intro n q v a _
    refine ⟨collectionScheme B.s zf q v a,fun total => ?_⟩
    obtain ⟨f,g,w⟩ := Los.chooseGraph zf ac q v total
    refine ⟨f,g,fun i hi => ?_⟩
    obtain ⟨y,hy⟩ := (g.1.2 i hi).exists
    exact ⟨y,hy,w i hi y hy⟩
  · intro n q
    exact zf _ (.inl (.inr ⟨n,_,rfl⟩))

theorem fragment : Expected.fragment.{u} := by
  intro V _ E zv S P _ pm B p _ ps same ident pk _ small _ _
  letI : Nonempty P := ⟨B.cut⟩
  have Z : modelsZF E := fun σ h => zv σ (.inr h)
  have H : SetTheory.models (sub E P) Core.ZFC := fun σ h => pm.2.2 σ h
  have zf : modelsZF (sub E P) := fun σ h => H σ (.inr h)
  apply fullFragment (B := B) (by rw [ps]; exact H)
  have c : Coding E p.val B.cut.val := same.symm ▸ pk
  have law : ∀ x y, Pair E p.val x.val.val y.val.val (B.ground.pair x y).val.val := by
    intro x y
    obtain ⟨a,rfl⟩ := B.identify.surjective x
    obtain ⟨b,rfl⟩ := B.identify.surjective y
    rw [← B.samePair,ident,ident,ident]
    exact small a b
  suffices ∀ (r : P → P → Prop), r = sub E P →
      ∀ C : PreExtender.Coding r B.cut,
      (∀ x y, Pair E p.val x.val.val y.val.val (C.pair x y).val.val) → C.coded from
    this B.s ps B.ground law
  rintro _ rfl C h
  exact groundGraph Z pm.2.1 zf c C h

end PC2D1.FND06.ParentFragment
