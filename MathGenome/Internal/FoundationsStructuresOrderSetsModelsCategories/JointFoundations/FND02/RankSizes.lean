import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.RankSizes
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Inaccessible
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SmallUnions
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SuccessorCardinal
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core Core.OrdinalRec
open private extSet memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private buildInjection from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CardinalComparison
open private selfCard higher from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences

variable {M : Type w} [Nonempty M] {E : M → M → Prop} {α : Type}
variable {k a b p l o : M}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))

open private realGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private power from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realCard from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences

private def binarySpace (E : M → M → Prop) (b d s : M) :=
  ∀ g, E g s ↔ graphOn E g b ∧ ∀ i, E i b → ∃ y, E y d ∧ graphValue E g i y

private def bitF (e z u x i y : α) : Form α :=
  let h := exist (Core.mem v0 (some x) ⊓ Core.eval (some e) v0 (some i))
  (h ⊓ Core.eq y u) ⊔ (h.not ⊓ Core.eq y z)

private def bit (E : M → M → Prop) (e z u x i y : M) :=
  let h := ∃ t, E t x ∧ graphValue E e t i
  (h ∧ y = u) ∨ (¬ h ∧ y = z)

private theorem bitReal (e z u x i y : α) (v : α → M) :
    @Formula.Realize L M (interpret E) α (bitF e z u x i y) v ↔
    bit E (v e) (v z) (v u) (v x) (v i) (v y) := by
  let _ := interpret E
  simp only [bitF,bit,existClause,memReal,realEval,eqReal,Formula.realize_inf,
    Formula.realize_sup,Formula.realize_not,Option.elim]

private theorem encodeSubsets (H : modelsZF E) {d s z u : M}
    (hp : ∀ x, E x p ↔ setIncl E x a) (ab : injectsInto E a b)
    (hs : binarySpace E b d s) (hz : E z d) (hu : E u d) (ne : u ≠ z) :
    injectsInto E p s := by
  obtain ⟨e,he,into,inj⟩ := ab
  let R (x g : M) := graphOn E g b ∧
    ∀ i y, graphValue E g i y ↔ E i b ∧ bit E e z u x i y
  let F : Form (Option (Option (Fin 4))) :=
    Core.functionGraph v0 (↑₂ 0) ⊓ univ (univ ((Core.eval v2 v1 v0).iff
      (Core.mem v1 (↑₂ (↑₂ 0)) ⊓ bitF (↑₂ (↑₂ 1)) (↑₂ (↑₂ 2)) (↑₂ (↑₂ 3)) (↑₃ none) v1 v0)))
  refine (buildInjection H p s R F ![b,e,z,u] ?_ ?_ ?_ ?_).1
  · intro x g
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,F,Formula.realize_inf,realGraph,univClause,
      Formula.realize_iff,realEval,memReal,bitReal,Option.elim]
    rfl
  · intro x _
    let G : Form (Option (Option (Fin 4))) := bitF (↑₂ 0) (↑₂ 1) (↑₂ 2) (↑₂ 3) v1 v0
    have spec (i y) : instanceRel E G ![e,z,u,x] i y ↔ bit E e z u x i y :=
      bitReal _ _ _ _ _ _ _
    have fn (i) (_ : E i b) : ∃! y, instanceRel E G ![e,z,u,x] i y := by
      by_cases h : ∃ t, E t x ∧ graphValue E e t i
      · simp [spec,bit,h]
      · simp [spec,bit,h]
    have h := exactGraph E H G ![e,z,u,x] b fn
    simp only [spec] at h
    exact h
  · intro x g _ h
    refine (hs g).mpr ⟨h.1,fun i hi => ?_⟩
    obtain ⟨y,hy,_⟩ := h.1.1.2 i hi
    refine ⟨y,?_,hy⟩
    rcases ((h.2 i y).mp hy).2 with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact hu
    · exact hz
  · intro x y g hx hy rx ry
    have dec (w) (hw : E w p) (r : R w g) (t) :
        E t w ↔ ∃ i, graphValue E e t i ∧ graphValue E g i u := by
      constructor
      · intro ht
        obtain ⟨i,hi,_⟩ := he.1.2 t ((hp w).mp hw t ht)
        exact ⟨i,hi,(r.2 i u).mpr ⟨into t i hi,.inl ⟨⟨t,ht,hi⟩,rfl⟩⟩⟩
      · rintro ⟨i,hi,h⟩
        rcases ((r.2 i u).mp h).2 with ⟨⟨t',ht',h'⟩,_⟩|⟨_,bad⟩
        · exact inj t' t i h' hi ▸ ht'
        · exact (ne bad).elim
    exact extSet H fun t => (dec x hx rx t).trans (dec y hy ry t).symm


private theorem initReal (i : α) (v : α → M) :
    @Formula.Realize L M (interpret E) α (Core.initialOrdinal i) v ↔ isInitial E (v i) :=
  (sizeRealize E v i i).2.2.1

private def SmallSetAt (E : M → M → Prop) (k a : M) := ∃ l, isCardOf E a l ∧ E l k

private theorem byInj (H : modelsZF E) (ac : satisfies E choiceAx default)
    (ok : isOrdSet E k) (hb : E b k) (j : injectsInto E a b) : SmallSetAt E k a := by
  obtain ⟨m,⟨cm,_⟩,_⟩ := cardinalExists E H ac a
  refine ⟨m,cm,?_⟩
  rcases (ordinalComparison E H m b cm.1 (ordMember ok hb)).1 with h|h|h
  · exact ok.1 b hb m h
  · exact h.symm ▸ hb
  · exact (cm.2.2 b h (cantorBernstein E H a b j
      (injectionTrans H (inclusionInjection H (cm.1.1 b h)) (sizeInjections H cm.2.1).2))).elim

private theorem powerBound (H : modelsZF E) (ac : satisfies E choiceAx default)
    {v : α → M} {i : α} (h : satisfies E (Core.strongLimit i) v)
    (ha : SmallSetAt E (v i) a) (hp : ∀ x, E x p ↔ setIncl E x a) :
    SmallSetAt E (v i) p := by
  let _ := interpret E
  obtain ⟨m,cm,hm⟩ := ha
  simp only [Core.satisfies,Core.strongLimit,Core.ball,Core.bex,Core.twoPower,Core.numeral,
    Core.empty,Core.successor,Core.cardinalPow,Core.functionSet,Formula.realize_inf,
    Formula.realize_imp,Formula.realize_not,Formula.realize_sup,Formula.realize_iff,
    univClause,existClause,initReal,realCard,realGraph,realEval,memReal,eqReal,Option.elim] at h
  obtain ⟨l,hl,d,⟨u,⟨z,hz,hu⟩,hd⟩,_,s,hs,cs⟩ := h.2 m hm (cardInitial H cm)
  have zu := (hu z).mpr (.inr rfl)
  have uz : u ≠ z := fun e => hz z (e ▸ zu)
  have j := encodeSubsets H hp (sizeInjections H cm.2.1).1 (show binarySpace E m d s from hs)
    ((hd z).mpr (.inl zu)) ((hd u).mpr (.inr rfl)) uz
  exact byInj H ac h.1.1 hl (injectionTrans H j (sizeInjections H cs.2.1).1)

private theorem succReal (i j : α) (v : α → M) :
    @Formula.Realize L M (interpret E) α (Core.successorCardinal i j) v ↔
      isSuccessorCardinal E (v i) (v j) := (successorRealize E v i j).1

theorem strongToWeak : Specs.JointFoundations.FND02.strongToWeak_type.{w} := by
  intro M _ E H ac α v i h
  let _ := interpret E
  simp only [Core.satisfies,Core.stronglyInaccessible,Core.weaklyInaccessible,Core.ball,
    Formula.realize_inf,univClause,Formula.realize_imp,Formula.realize_not,memReal,
    succReal,Option.elim] at h ⊢
  refine ⟨h.1,?_⟩
  intro a ha succ
  obtain ⟨p,hp⟩ := power H a
  obtain ⟨l,cl,hl⟩ := powerBound H ac (v := v) (i := i) h.2
    ⟨a,selfCard H succ.1,ha⟩ (p := p) (a := a) hp
  exact (cantorPower E H a p hp).2.1 (injectionTrans H (sizeInjections H cl.2.1).1
    (((successorBounds E H a (v i) succ).2.2 l).mp hl).2)


open Core.ClassRec
variable {n : ℕ} {q : Rel n} {u : Fin n → M} {R : M → M → Prop}

private theorem unionLevels (H : modelsZF E) (hh : hierarchy E R (instanceRel E q u))
    (ha : isOrdSet E a) :
    ∃ f, graphOn E f a ∧ ∀ i B, graphValue E f i B ↔ E i a ∧ instanceRel E q u i B :=
  (exactGraph E H q u a (fun i hi => hh.2.2.1 i (ordMember ha hi))).exists

private theorem levelInduction (H : modelsZF E) (ok : isOrdSet E k)
    (hh : hierarchy E R (instanceRel E q u))
    (step : ∀ a A, E a k → instanceRel E q u a A →
      (∀ b B, E b a → instanceRel E q u b B → SmallSetAt E k B ∧ setIncl E b B) →
      SmallSetAt E k A ∧ setIncl E a A) :
    ∀ a A, E a k → instanceRel E q u a A → SmallSetAt E k A ∧ setIncl E a A := by
  obtain ⟨f,_,hf⟩ := unionLevels H hh ok
  let P (a : M) := ∀ A, graphValue E f a A → SmallSetAt E k A ∧ setIncl E a A
  let F : Form (Option (Fin 2)) :=
    univ ((Core.eval (↑₂ 0) v1 v0).imp
      ((exist (Core.cardinalOf v1 v0 ⊓ Core.mem v0 (↑₃ 1))) ⊓ Core.subset v1 v0))
  obtain ⟨d,hd⟩ := cut H k (fun a => ¬ P a) F.not ![f,k] (by
    intro x
    let _ := interpret E
    simp only [Core.satisfies,F,Formula.realize_not,univClause,Formula.realize_imp,
      realEval,Formula.realize_inf,existClause,realCard,memReal,Core.subset,Core.ball,Option.elim]
    rfl)
  intro a A ha hA
  by_contra bad
  have ad := (hd a).mpr ⟨ha,fun h => bad (h A ((hf a A).mpr ⟨ha,hA⟩))⟩
  obtain ⟨b,hb,minb⟩ := ok.2.1 d (fun t ht => ((hd t).mp ht).1) ⟨a,ad⟩
  obtain ⟨bk,no⟩ := (hd b).mp hb
  apply no
  intro B hB
  apply step b B bk ((hf b B).mp hB).2
  intro c C hc hC
  have ck := ok.1 b bk c hc
  by_contra fail
  exact minb c ((hd c).mpr ⟨ck,fun h => fail (h C ((hf c C).mpr ⟨ck,hC⟩))⟩) hc

private theorem levelContains (H : modelsZF E) (hh : hierarchy E R (instanceRel E q u))
    {A : M} (hA : instanceRel E q u a A)
    (ih : ∀ b B, E b a → instanceRel E q u b B → setIncl E b B) : setIncl E a A := by
  intro b hb
  have ob := ordMember (hh.2.1 a A hA) hb
  obtain ⟨B,hB,_⟩ := hh.2.2.1 b ob
  obtain ⟨r,hr,_⟩ := hh.1.1 b
  have rr := hh.1.2 b r hr
  have sub : setIncl E r b := by
    apply (rr.2.2.2 b ob).mpr
    exact fun x hx z hz => ((hh.2.2.2.1 b B hB).2.2.2.2.2 x z hz).mp (ih b B hb hB x hx)
  apply ((hh.2.2.2.1 a A hA).2.2.2.2.2 b r hr).mpr
  rcases (ordinalComparison E H r b rr.1 ob).2.2.2.1.mp sub with h|h
  · exact (hh.2.1 a A hA).1 b hb r h
  · exact h.symm ▸ hb

private theorem unionEq (H : modelsZF E) (hh : hierarchy E R (instanceRel E q u))
    {A f s : M} (hA : instanceRel E q u a A) (lim : limitAt E a)
    (hf : ∀ i B, graphValue E f i B ↔ E i a ∧ instanceRel E q u i B)
    (hs : ∀ x, E x s ↔ ∃ i B, graphValue E f i B ∧ E x B) : s = A := by
  apply extSet H
  intro x
  rw [hs,(hh.2.2.2.1 a A hA).2.2.2.1 lim]
  constructor
  · rintro ⟨i,B,h,hx⟩
    exact ⟨i,((hf i B).mp h).1,B,((hf i B).mp h).2,hx⟩
  · rintro ⟨i,hi,B,h,hx⟩
    exact ⟨i,B,(hf i B).mpr ⟨hi,h⟩,hx⟩


theorem rankSizes : Specs.JointFoundations.FND02.rankSizes_type.{w} := by
  intro M _ E H ac α v i h n q u R hh
  let _ := interpret E
  simp only [Core.satisfies,Core.stronglyInaccessible,Core.uncountableRegular,
    Formula.realize_inf] at h
  obtain ⟨inf,reg⟩ := (cofinalRealize E v i i).2.2.mp h.1.1
  obtain ⟨hk,o,ho,sub⟩ := (sizeRealize E v i i).2.2.2.mp inf
  have lim := infiniteInitialLimit E H (v i) o hk ho sub
  have levels : ∀ a A, E a (v i) → instanceRel E q u a A →
      SmallSetAt E (v i) A ∧ setIncl E a A := by
    apply levelInduction H hk.1 hh
    intro a A ha hA ih
    refine ⟨?_,levelContains H hh hA (fun b B hb hB => (ih b B hb hB).2)⟩
    have oa := ordMember hk.1 ha
    by_cases zero : Omega.voidSet E a
    · have empty := (hh.2.2.2.1 a A hA).2.1 zero
      exact byInj H ac hk.1 ha (inclusionInjection H fun x hx => (empty x hx).elim)
    by_cases succ : ∃ b, Omega.nextSet E b a
    · obtain ⟨b,hb⟩ := succ
      have ba := (hb b).mpr (.inr rfl)
      obtain ⟨B,hB,_⟩ := hh.2.2.1 b (ordMember oa ba)
      exact powerBound H ac (v := v) (i := i) h.2 (ih b B ba hB).1
        ((hh.2.2.2.1 b B hB).2.2.1 a A hA hb)
    obtain ⟨f,hf,vals⟩ := unionLevels H hh oa
    have sm := byInj H ac hk.1 ha (a := a) (inclusionInjection H fun _ ht => ht)
    obtain ⟨s,hs,small⟩ := (smallUnions E H ac (v i) o hk ho sub reg a f hf sm
      (fun b B hB => (ih b B ((vals b B).mp hB).1 ((vals b B).mp hB).2).1)).2
    exact unionEq H hh hA ⟨zero,succ⟩ vals hs ▸ small
  refine ⟨fun a A ha hA => (levels a A ha hA).1,?_⟩
  intro K hK
  constructor
  · intro x hx
    obtain ⟨a,ha,A,hA,hxA⟩ := ((hh.2.2.2.1 _ K hK).2.2.2.1 lim x).mp hx
    obtain ⟨m,cm,hm⟩ := (levels a A ha hA).1
    exact byInj H ac hk.1 hm (injectionTrans H
      (inclusionInjection H ((hh.2.2.2.1 a A hA).1 x hxA)) (sizeInjections H cm.2.1).1)
  · apply Arithmetic.squeezeCard H hk
    · obtain ⟨f,hf,vals⟩ := unionLevels H hh hk.1
      have pieces (b B) (hB : graphValue E f b B) : injectsInto E B (v i) := by
        obtain ⟨hb,h⟩ := (vals b B).mp hB
        obtain ⟨m,cm,hm⟩ := (levels b B hb h).1
        exact injectionTrans H (sizeInjections H cm.2.1).1 (inclusionInjection H (hk.1.1 m hm))
      obtain ⟨s,hs,inj⟩ := boundedUnion E H ac (v i) o hk ho sub (v i) f hf
        (inclusionInjection H fun _ ht => ht) pieces
      exact unionEq H hh hK lim vals hs ▸ inj
    · exact inclusionInjection H (levelContains H hh hK fun b B hb hB => (levels b B hb hB).2)

end JointFoundations.FND02

