import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C04_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.PrimeExtension
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.PowersetExtension
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_01
import Batteries.Tactic.OpenPrivate

universe w
open JointFoundations.FND02.Core
namespace JointFoundations.BooleanProof
open private satEx satAnd satMem satPair satExact binF satBin makeGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.C04_01
open private satOr satNot from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.Ultrafilter
open private satAllIn interSet unionWithin from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.PowersetExtension
open private relativeComplement closedOp from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.PrimeExtension
open private FND02.power FND02.extSet FND02.two FND02.unionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private FND02.PartialChoice.maximal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_01

variable {M : Type w} [Nonempty M] {E : M → M → Prop}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local prefix:max "up" => Option.some

private theorem primeOfExtension (H : modelsZF E) (ext : booleanFilterExtension E) :
    booleanPrimeIdealPrinciple E := by
  intro B z o m j n A ne
  obtain ⟨F,hF⟩ := FND02.two H o o
  have eqo (x) (h : E x F) : x = o := ((hF x).mp h).elim id id
  have ho := A.1.1.2.1
  have top := (hF o).mpr (.inl rfl)
  obtain ⟨_,_,op,_,bounds,anti,_⟩ := A.1.1
  have p : properBoolFilter E B z o m F := by
    refine ⟨⟨fun x hx => (eqo x hx).symm ▸ ho,top,?_,?_⟩,fun h => ne (eqo z h)⟩
    · intro x y hx hy le
      rw [eqo x hx] at le
      rw [anti y o hy ho (bounds y hy).2.2 le]
      exact top
    · intro x y t hx hy h
      rw [eqo x hx,eqo y hy] at h
      obtain ⟨_,r⟩ := binary H op ⟨o,ho⟩ ⟨o,ho⟩
      rw [((r t).mp h).trans ((r o).mp (bounds o ho).1).symm]
      exact top
  obtain ⟨U,hU,_⟩ := ext B z o m j n A F p
  obtain ⟨I,hI,_⟩ := (FND02.primeUltraComplements E H B z o m j n A).2 U hU
  exact ⟨I,hI⟩

private theorem satEvery {α : Type} (s : α → M) (p : FND02.Form (Option α)) :
    satisfies E (univ p) s ↔ ∀ x, satisfies E p (fun i => i.elim x s) := by
  let := interpret E
  simp only [satisfies,FND02.univClause]

private theorem extensionsSet (H : modelsZF E) (B z o m F : M) :
    ∃ P, ∀ G, E G P ↔ properBoolFilter E B z o m G ∧ boolSubset E F G := by
  obtain ⟨D,d⟩ := FND02.power H B
  obtain ⟨P,h⟩ := (FND02.exactSubset E H (n := 5)
    (mem (up 2) v0 ⊓
      (ball v0 (ball (up up 0) (binF (up up up 3) v1 v0 v1 ⊓ (mem v0 v2).not).not) ⊓
      (ball v0 (ball v1 (univ (binF (up up up up 3) v2 v1 v0 ⊓ (mem v0 v3).not).not)) ⊓
      ((mem (up 1) v0).not ⊓ ball (up 4) (mem v0 v1)))))
    ![B,z,o,m,F] D).exists
  refine ⟨P, fun G => ?_⟩
  rw [h,d]
  simp only [satAnd,satMem,satAllIn,satEvery,satNot,satBin,Option.elim,not_and,not_not,
    properBoolFilter,boolFilter,boolSubset,boolLE,and_assoc]
  constructor
  · rintro ⟨a,b,c,e,f,g⟩
    exact ⟨a,b,fun x y hx hy => c x hx y hy,fun x y t hx hy => e x hx y hy t,f,g⟩
  · rintro ⟨a,b,c,e,f,g⟩
    exact ⟨a,b,fun x hx y hy => c x y hx hy,fun x hx y hy t => e x y t hx hy,f,g⟩

private theorem choiceExtension (H : modelsZF E) (ac : satisfies E choiceAx default) :
    booleanFilterExtension E := by
  intro B z o m j n A F p
  have Z := (FND02.choiceEquivalences E H).2.2.mpr ac
  obtain ⟨P,h⟩ := extensionsSet H B z o m F
  have base := (h F).mpr ⟨p,fun _ a => a⟩
  suffices ∃ U, E U P ∧ ∀ G, E G P → setIncl E U G → U = G by
    obtain ⟨U,a,b⟩ := this
    obtain ⟨q,i⟩ := (h U).mp a
    exact ⟨U,⟨q,fun G r s => (b G ((h G).mpr ⟨r,fun x hx => s x (i x hx)⟩) s).symm⟩,i⟩
  apply FND02.PartialChoice.maximal H Z P ⟨F,base⟩
  intro C sub comp
  by_cases ne : ∃ G, E G C
  · obtain ⟨G,hG⟩ := ne
    obtain ⟨U,l⟩ := FND02.unionSet H C
    have inc (D) (a : E D C) : setIncl E D U := fun x hx => (l x).mpr ⟨D,a,hx⟩
    have good (D) (a : E D C) := ((h D).mp (sub D a)).1
    have i : boolSubset E F U := fun x hx => inc G hG x (((h G).mp (sub G hG)).2 x hx)
    refine ⟨U,(h U).mpr ⟨⟨⟨?_,i o p.1.2.1,?_,?_⟩,?_⟩,i⟩,inc⟩
    · intro x hx
      obtain ⟨D,a,b⟩ := (l x).mp hx
      exact (good D a).1.1 x b
    · intro x y hx hy le
      obtain ⟨D,a,b⟩ := (l x).mp hx
      exact inc D a y ((good D a).1.2.2.1 x y b hy le)
    · intro x y t hx hy v
      obtain ⟨D,a,b⟩ := (l x).mp hx
      obtain ⟨R,c,d⟩ := (l y).mp hy
      rcases comp D a R c with e | e
      · exact inc R c t ((good R c).1.2.2.2 x y t (e x b) d v)
      · exact inc D a t ((good D a).1.2.2.2 x y t b (e y d) v)
    · intro hz
      obtain ⟨D,a,b⟩ := (l z).mp hz
      exact (good D a).2 b
  · exact ⟨F,base,fun D a => (ne ⟨D,a⟩).elim⟩

private theorem binaryGraph (H : modelsZF E) (B : M) (R : M → M → M → Prop)
    (φ : FND02.Form (Option (Option (Fin 1))))
    (defin : ∀ p t, instanceRel E φ ![B] p t ↔ ∃ a b, kuratowski E a b p ∧ R a b t)
    (total : ∀ a b, E a B → E b B → ∃! t, R a b t)
    (closed : ∀ a b t, E a B → E b B → R a b t → E t B) :
    ∃ f, boolBinaryOp E B f ∧ ∀ a b t, E a B → E b B →
      (boolBinaryValue E f a b t ↔ R a b t) := by
  obtain ⟨D,d,_⟩ := FND02.existsProduct E H B B
  let S := fun p t => ∃ a b, kuratowski E a b p ∧ R a b t
  have spec (p a b t) (k : kuratowski E a b p) : S p t ↔ R a b t := by
    refine ⟨?_,fun h => ⟨a,b,k,h⟩⟩
    rintro ⟨x,y,l,h⟩
    obtain ⟨rfl,rfl⟩ := (FND02.pairEquality E H a b x y p p k l).mp rfl
    exact h
  have unique : ∀ p, E p D → ∃! t, S p t := by
    intro p hp
    obtain ⟨a,ha,b,hb,k⟩ := (d p).mp hp
    simp only [spec p a b _ k]
    exact total a b ha hb
  obtain ⟨f,g,h⟩ := makeGraph H φ ![B] D S defin unique
  refine ⟨f,⟨D,d,g,?_⟩,?_⟩
  · intro p t hp v
    obtain ⟨a,ha,b,hb,k⟩ := (d p).mp hp
    exact closed a b t ha hb ((spec p a b t k).mp ((h p t).mp v).2)
  · intro a b t ha hb
    constructor
    · rintro ⟨p,k,v⟩
      exact (spec p a b t k).mp ((h p t).mp v).2
    · intro r
      obtain ⟨p,k,_⟩ := FND02.pairExists E H a b
      exact ⟨p,k,(h p t).mpr ⟨(d p).mpr ⟨a,ha,b,hb,k⟩,a,b,k,r⟩⟩

private theorem exactUnique (H : modelsZF E) (P : M → Prop)
    (h : ∃ a, ∀ t, E t a ↔ P t) : ∃! a, ∀ t, E t a ↔ P t := by
  obtain ⟨a,h⟩ := h
  exact ⟨a,h,fun b k => FND02.extSet H fun t => (k t).trans (h t).symm⟩

variable {X B z m j n : M}
private theorem powerOps (H : modelsZF E) (d : ∀ a, E a B ↔ boolSubset E a X) :
    ∃ m j n, boolBinaryOp E B m ∧ boolBinaryOp E B j ∧ graphOn E n B ∧
    (∀ a b c, E a B → E b B →
      (boolBinaryValue E m a b c ↔ ∀ t, E t c ↔ E t a ∧ E t b)) ∧
    (∀ a b c, E a B → E b B →
      (boolBinaryValue E j a b c ↔ ∀ t, E t c ↔ E t a ∨ E t b)) ∧
    (∀ a c, graphValue E n a c ↔ E a B ∧ ∀ t, E t c ↔ E t X ∧ ¬ E t a) := by
  obtain ⟨m,hm,mi⟩ := binaryGraph H B (fun a b c => ∀ t, E t c ↔ E t a ∧ E t b)
    (exist (exist (pair v1 v0 v3 ⊓ exactSet (mem v0 v2 ⊓ mem v0 v1) v2)))
    (by intro p t; simp only [instanceRel,satEx,satAnd,satPair,satExact,satMem,Option.elim])
    (fun a b _ _ => exactUnique H _ (interSet H a b))
    (fun a _ c ha _ h => (d c).mpr fun t ht => (d a).mp ha t ((h t).mp ht).1)
  obtain ⟨j,hj,su⟩ := binaryGraph H B (fun a b c => ∀ t, E t c ↔ E t a ∨ E t b)
    (exist (exist (pair v1 v0 v3 ⊓ exactSet (mem v0 v2 ⊔ mem v0 v1) v2)))
    (by intro p t; simp only [instanceRel,satEx,satAnd,satPair,satExact,satOr,satMem,Option.elim])
    (by
      intro a b ha hb
      apply exactUnique H
      obtain ⟨c,h⟩ := unionWithin H X a b
      exact ⟨c,fun t => (h t).trans ⟨And.right,fun r =>
        ⟨r.elim ((d a).mp ha t) ((d b).mp hb t),r⟩⟩⟩)
    (fun a b c ha hb h => (d c).mpr fun t ht =>
      ((h t).mp ht).elim ((d a).mp ha t) ((d b).mp hb t))
  obtain ⟨n,hn,co⟩ := makeGraph H (k := 1)
    (exactSet (mem v0 (up up up 0) ⊓ (mem v0 v2).not) v0) ![X] B
    (fun a c => ∀ t, E t c ↔ E t X ∧ ¬ E t a)
    (by intro a c; simp only [instanceRel,satExact,satAnd,satMem,satNot,Option.elim]; rfl)
    (fun a _ => exactUnique H _ (relativeComplement H X a))
  exact ⟨m,j,n,hm,hj,hn,mi,su,co⟩

private theorem powerAlgebra (H : modelsZF E) (d : ∀ a, E a B ↔ boolSubset E a X)
    (empty : ∀ t, ¬ E t z) :
    ∃ m j n, isBooleanAlgebra E B z X m j n ∧
    (∀ a b, E a B → E b B → (boolLE E m a b ↔ boolSubset E a b)) ∧
    (∀ a b c, E a B → E b B →
      (boolBinaryValue E m a b c ↔ ∀ t, E t c ↔ E t a ∧ E t b)) := by
  obtain ⟨m,j,n,hm,hj,hn,mi,su,co⟩ := powerOps H d
  have hz := (d z).mpr fun t h => (empty t h).elim
  have hx := (d X).mpr fun _ h => h
  have le (a b) (ha : E a B) (hb : E b B) :
      boolLE E m a b ↔ boolSubset E a b :=
    (mi a b a ha hb).trans ⟨fun h t ht => ((h t).mp ht).2,
      fun h t => ⟨fun ht => ⟨ht,h t ht⟩,And.left⟩⟩
  refine ⟨m,j,n,⟨⟨⟨hz,hx,hm,hj,?_,?_,?_,?_,?_⟩,?_,?_⟩,hn,?_⟩,le,mi⟩
  · intro a ha
    exact ⟨(le a a ha ha).mpr fun _ h => h,(le z a hz ha).mpr fun t h => (empty t h).elim,
      (le a X ha hx).mpr ((d a).mp ha)⟩
  · intro a b ha hb h k
    exact FND02.extSet H fun t => ⟨(le a b ha hb).mp h t,(le b a hb ha).mp k t⟩
  · intro a b c ha hb hc h k
    exact (le a c ha hc).mpr fun t ht => (le b c hb hc).mp k t ((le a b ha hb).mp h t ht)
  · intro a b c ha hb v r hr
    rw [le r c hr (closedOp hm ha hb v),le r a hr ha,le r b hr hb]
    have e := (mi a b c ha hb).mp v
    exact ⟨fun h => ⟨fun t ht => ((e t).mp (h t ht)).1,fun t ht => ((e t).mp (h t ht)).2⟩,
      fun h t ht => (e t).mpr ⟨h.1 t ht,h.2 t ht⟩⟩
  · intro a b c ha hb v r hr
    rw [le c r (closedOp hj ha hb v) hr,le a r ha hr,le b r hb hr]
    have e := (su a b c ha hb).mp v
    exact ⟨fun h => ⟨fun t ht => h t ((e t).mpr (.inl ht)),fun t ht => h t ((e t).mpr (.inr ht))⟩,
      fun h t ht => ((e t).mp ht).elim (h.1 t) (h.2 t)⟩
  · intro a b c ha hb hc u v w r hu hv hw hr
    apply (su v w r (closedOp hm ha hb hv) (closedOp hm ha hc hw)).mpr
    intro t
    rw [(mi a u r ha (closedOp hj hb hc hu)).mp hr t,(su b c u hb hc).mp hu t,
      (mi a b v ha hb).mp hv t,(mi a c w ha hc).mp hw t,and_or_left]
  · intro a b c ha hb hc u v w r hu hv hw hr
    apply (mi v w r (closedOp hj ha hb hv) (closedOp hj ha hc hw)).mpr
    intro t
    rw [(su a u r ha (closedOp hm hb hc hu)).mp hr t,(mi b c u hb hc).mp hu t,
      (su a b v ha hb).mp hv t,(su a c w ha hc).mp hw t,or_and_left]
  · intro a b ha v
    have e := ((co a b).mp v).2
    have hb := (d b).mpr fun t ht => ((e t).mp ht).1
    refine ⟨hb,(mi a b z ha hb).mpr fun t => ?_,(su a b X ha hb).mpr fun t => ?_⟩
    · exact ⟨fun h => (empty t h).elim,fun h => (((e t).mp h.2).2 h.1).elim⟩
    · refine ⟨fun h => ?_,fun h => h.elim ((d a).mp ha t) ((d b).mp hb t)⟩
      exact or_iff_not_imp_left.mpr fun k => (e t).mpr ⟨h,k⟩

private theorem specializePower (H : modelsZF E) (ext : booleanFilterExtension E) :
    powerFilterExtension E := by
  intro X F p
  obtain ⟨B,d⟩ := FND02.power H X
  obtain ⟨z,hz⟩ := relativeComplement H X X
  have empty (t) (h : E t z) : False := ((hz t).mp h).2 ((hz t).mp h).1
  obtain ⟨m,j,n,A,le,mi⟩ := powerAlgebra (X := X) (B := B) H d empty
  have agree (G) : properPowerFilter E X G ↔ properBoolFilter E B z X m G := by
    constructor
    · intro h
      have sub : boolSubset E G B := fun a ha => (d a).mpr (h.1.1 a ha)
      refine ⟨⟨sub,h.1.2.1,?_,?_⟩,?_⟩
      · intro a b ha hb l
        exact h.1.2.2.1 a b ha ((d b).mp hb) ((le a b (sub a ha) hb).mp l)
      · intro a b c ha hb v
        obtain ⟨r,hr,k⟩ := h.1.2.2.2 a b ha hb
        have e := (mi a b c (sub a ha) (sub b hb)).mp v
        rw [show c = r from FND02.extSet H fun t => (e t).trans (k t).symm]
        exact hr
      · intro h0
        obtain ⟨t,ht⟩ := h.2 z h0
        exact empty t ht
    · intro h
      have sub := h.1.1
      refine ⟨⟨fun a ha => (d a).mp (sub a ha),h.1.2.1,?_,?_⟩,?_⟩
      · intro a b ha hb l
        exact h.1.2.2.1 a b ha ((d b).mpr hb) ((le a b (sub a ha) ((d b).mpr hb)).mpr l)
      · intro a b ha hb
        obtain ⟨c,k⟩ := interSet H a b
        exact ⟨c,h.1.2.2.2 a b c ha hb ((mi a b c (sub a ha) (sub b hb)).mpr k),k⟩
      · intro a ha
        by_contra miss
        have e : a = z := FND02.extSet H fun t =>
          ⟨fun ht => (miss ⟨t,ht⟩).elim,fun ht => (empty t ht).elim⟩
        exact h.2 (e ▸ ha)
  obtain ⟨U,q,i⟩ := ext B z X m j n A F ((agree F).mp p)
  exact ⟨U,⟨(agree U).mpr q.1,fun G r => q.2 G ((agree G).mp r)⟩,i⟩

theorem _root_.JointFoundations.FND02.booleanChoicePrinciples :
    Specs.JointFoundations.FND02.booleanChoicePrinciples_type.{w} := by
  intro M _ E H
  have b := FND02.bpiFilterExtension E H
  have p := FND02.powersetExtension E H
  have r := primeOfExtension H
  have s := specializePower H
  refine ⟨⟨b,r⟩,⟨s,p⟩,⟨fun h => r (p h),fun h => s (b h)⟩,?_⟩
  intro ac
  have e := choiceExtension H ac
  exact ⟨r e,e,s e⟩

end JointFoundations.BooleanProof
