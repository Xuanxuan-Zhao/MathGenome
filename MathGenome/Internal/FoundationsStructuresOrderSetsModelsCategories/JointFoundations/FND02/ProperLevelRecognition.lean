import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ProperLevelRecognition
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SmallNames
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02.ProperLevelRecognition
open Core Core.Names Core.Hereditary HProof SmallNamesProof
open private memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private closureIff from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TransitiveClosure

variable {A : Type w} [Nonempty A] {E : A → A → Prop} {θ o Y : A}
variable (D : Data E θ o) (Lh : ∀ x, E x Y ↔ HProof.good E θ x)
local notation "S" => Elem E Y
local notation "R" => inner E Y
include D Lh

lemma inclAbs (a b : S) : setIncl R a b ↔ setIncl E a.val b.val :=
  ⟨fun h x hx => h ⟨x,tr D Lh _ a.property _ hx⟩ hx,fun h x => h x.val⟩

lemma transAbs (a : S) : transSet R a ↔ transSet E a.val := by
  constructor
  · intro h x hx
    let t : S := ⟨x,tr D Lh _ a.property _ hx⟩
    exact (inclAbs D Lh t a).mp (h t hx)
  · exact fun h x hx => (inclAbs D Lh x a).mpr (h _ hx)

lemma subsetIn (a : S) {b : A} (i : setIncl E b a.val) : E b Y :=
  close D Lh (sub D i (sm D Lh a.property)) fun x h => tr D Lh _ a.property _ (i x h)

lemma ordAbs (a : S) : isOrdSet R a ↔ isOrdSet E a.val := by
  let lift (x) (hx : E x a.val) : S := ⟨x,tr D Lh _ a.property _ hx⟩
  constructor
  · rintro ⟨t,m,n,c,u⟩
    refine ⟨(transAbs D Lh a).mp t,?_,fun x hx => n (lift x hx) hx,?_,
      fun x hx y hy z hz => u (lift x hx) hx (lift y hy) hy (lift z hz) hz⟩
    · rintro b i ⟨x,hx⟩
      let B : S := ⟨b,subsetIn D Lh a i⟩
      obtain ⟨y,hy,g⟩ := m B ((inclAbs D Lh B a).mpr i) ⟨lift x (i _ hx),hx⟩
      exact ⟨y.val,hy,fun z hz => g (lift z (i _ hz)) hz⟩
    · exact fun x hx y hy => (c (lift x hx) hx (lift y hy) hy).imp_left (congrArg Subtype.val)
  · rintro ⟨t,m,n,c,u⟩
    refine ⟨(transAbs D Lh a).mpr t,?_,fun x hx => n _ hx,
      fun x hx y hy => (c x.val hx y.val hy).imp_left Subtype.ext,
      fun x hx y hy z hz => u _ hx _ hy _ hz⟩
    rintro b i ⟨x,hx⟩
    obtain ⟨y,hy,g⟩ := m b.val ((inclAbs D Lh b a).mp i) ⟨x.val,hx⟩
    exact ⟨⟨y,tr D Lh _ b.property _ hy⟩,hy,fun z hz => g z.val hz⟩

lemma sizeAbs (a b : S) : sameSize R a b ↔ sameSize E a.val b.val := by
  constructor
  · rintro ⟨f,h,r,i⟩
    have g := (seqAbs D Lh b a f).mp ⟨h,fun x y e => (r y).mpr ⟨x,e⟩⟩
    refine ⟨f.val,g.1,fun y => ⟨?_,?_⟩,?_⟩
    · intro hy
      let u : S := ⟨y,tr D Lh _ b.property _ hy⟩
      obtain ⟨x,hx⟩ := (r u).mp hy
      exact ⟨x.val,(valueIff D Lh f x u).mp hx⟩
    · rintro ⟨x,hx⟩
      exact g.2 x y hx
    · intro x y z hx hy
      let X : S := ⟨x,(values D Lh f.property hx).1⟩
      let Y' : S := ⟨y,(values D Lh f.property hy).1⟩
      let Z : S := ⟨z,(values D Lh f.property hx).2⟩
      exact congrArg Subtype.val (i X Y' Z ((valueIff D Lh f X Z).mpr hx)
        ((valueIff D Lh f Y' Z).mpr hy))
  · rintro ⟨f,h,r,i⟩
    have g : Omega.finiteSeq E b.val a.val f := ⟨h,fun x y e => (r y).mpr ⟨x,e⟩⟩
    let F : S := ⟨f,seqIn D Lh b.property a.property g⟩
    have v := (seqAbs D Lh b a F).mpr g
    refine ⟨F,v.1,fun y => ⟨?_,?_⟩,fun x y z hx hy => Subtype.ext
      (i _ _ _ ((valueIff D Lh F x z).mp hx) ((valueIff D Lh F y z).mp hy))⟩
    · intro hy
      obtain ⟨x,hx⟩ := (r y.val).mp hy
      let X : S := ⟨x,(values D Lh F.property hx).1⟩
      exact ⟨X,(valueIff D Lh F X y).mpr hx⟩
    · rintro ⟨x,hx⟩
      exact v.2 x y hx

lemma minimalAbs (a k : S) :
    (∀ t, R t k → ¬ sameSize R a t) ↔ (∀ t, E t k.val → ¬ sameSize E a.val t) := by
  constructor
  · intro h t ht
    let u : S := ⟨t,tr D Lh _ k.property _ ht⟩
    exact fun e => h u ht ((sizeAbs D Lh a u).mpr e)
  · exact fun h t ht e => h _ ht ((sizeAbs D Lh a t).mp e)

lemma cardAbs (a k : S) : isCardOf R a k ↔ isCardOf E a.val k.val :=
  and_congr (ordAbs D Lh k) (and_congr (sizeAbs D Lh a k) (minimalAbs D Lh a k))

lemma cofAbs (a b : S) : isCofinalIn R a b ↔ isCofinalIn E a.val b.val := by
  refine and_congr (ordAbs D Lh a) (and_congr (inclAbs D Lh b a) ?_)
  constructor
  · intro h x hx
    obtain ⟨y,hy,e⟩ := h ⟨x,tr D Lh _ a.property _ hx⟩ hx
    exact ⟨y.val,hy,e.imp_right (congrArg Subtype.val)⟩
  · intro h x hx
    obtain ⟨y,hy,e⟩ := h x.val hx
    exact ⟨⟨y,tr D Lh _ b.property _ hy⟩,hy,e.imp_right Subtype.ext⟩

lemma cofSizeAbs (a k : S) : hasCofinalSize R a k ↔ hasCofinalSize E a.val k.val := by
  constructor
  · rintro ⟨s,h,c⟩
    exact ⟨s.val,(cofAbs D Lh a s).mp h,(cardAbs D Lh s k).mp c⟩
  · rintro ⟨s,h,c⟩
    let u : S := ⟨s,subsetIn D Lh a h.2.1⟩
    exact ⟨u,(cofAbs D Lh a u).mpr h,(cardAbs D Lh u k).mpr c⟩

lemma cfAbs (a : S) : isCofinality R a a ↔ isCofinality E a.val a.val := by
  refine and_congr (cofSizeAbs D Lh a a) ?_
  constructor
  · intro h t ht
    let u : S := ⟨t,tr D Lh _ a.property _ ht⟩
    exact fun e => h u ht ((cofSizeAbs D Lh a u).mpr e)
  · exact fun h t ht e => h _ ht ((cofSizeAbs D Lh a t).mp e)

lemma indAbs (a : S) : Omega.inductiveSet R a ↔ Omega.inductiveSet E a.val := by
  constructor
  · rintro ⟨⟨z,hz,g⟩,h⟩
    refine ⟨⟨z.val,hz,fun x hx => g ⟨x,tr D Lh _ z.property _ hx⟩ hx⟩,?_⟩
    intro x hx
    let u : S := ⟨x,tr D Lh _ a.property _ hx⟩
    obtain ⟨y,hy,e⟩ := h u hx
    refine ⟨y.val,hy,fun t => ⟨fun ht => ?_,?_⟩⟩
    · exact ((e ⟨t,tr D Lh _ y.property _ ht⟩).mp ht).imp_right (congrArg Subtype.val)
    · rintro (ht|rfl)
      · exact (e ⟨t,tr D Lh _ u.property _ ht⟩).mpr (.inl ht)
      · exact (e u).mpr (.inr rfl)
  · rintro ⟨⟨z,hz,g⟩,h⟩
    refine ⟨⟨⟨z,tr D Lh _ a.property _ hz⟩,hz,fun x => g x.val⟩,?_⟩
    intro x hx
    obtain ⟨y,hy,e⟩ := h x.val hx
    exact ⟨⟨y,tr D Lh _ a.property _ hy⟩,hy,fun t =>
      (e t.val).trans (or_congr Iff.rfl Subtype.ext_iff.symm)⟩

lemma leastAbs (a : S) : Omega.leastInductive R a ↔ Omega.leastInductive E a.val := by
  refine and_congr (indAbs D Lh a) ?_
  constructor
  · intro h b hb
    let w : S := ⟨o,omegaIn D Lh⟩
    have i := (inclAbs D Lh a w).mp (h w ((indAbs D Lh w).mpr D.ho.1))
    exact fun x hx => D.ho.2 b hb x (i x hx)
  · exact fun h b hb => (inclAbs D Lh a b).mpr (h _ ((indAbs D Lh b).mp hb))

lemma regAbs [Nonempty S] (k : S) : Reg R k ↔ Reg E k.val := by
  have init : isInitial R k ↔ isInitial E k.val :=
    and_congr (ordAbs D Lh k) (minimalAbs D Lh k k)
  have simplify {B : Type w} [Nonempty B] (e : B → B → Prop) (a : B) :
      Reg e a ↔ isInitial e a ∧ isCofinality e a a ∧
        ∃ b, Omega.leastInductive e b ∧ e b a := by
    refine (regularReal (E := e) ![a] 0).trans ?_
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun ⟨i,c,b,w,t⟩ => ⟨⟨i,b,w,i.1.1 _ t⟩,c,b,w,t⟩⟩
  rw [simplify R k,simplify E k.val,init,cfAbs D Lh k]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨b,w,t⟩
    exact ⟨b.val,(leastAbs D Lh b).mp w,t⟩
  · rintro ⟨b,w,t⟩
    let u : S := ⟨b,tr D Lh _ k.property _ t⟩
    exact ⟨u,(leastAbs D Lh u).mpr w,t⟩

open private selfCard from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences

lemma below (k : S) {w : A} (d : Data E k.val w) : E k.val θ := by
  obtain ⟨l,c,h⟩ := sm D Lh k.property
  have i := inclusionInjection D.z (show setIncl E k.val k.val from fun _ e => e)
  rcases (cardinalComparison E D.z _ _ _ _ (selfCard D.z d.hk) c).1.mp i with e|e
  · exact D.hk.1.1 _ h _ e
  · exact e.symm ▸ h

lemma smallAbs (k b : S) : small R k b ↔ small E k.val b.val := by
  constructor
  · rintro ⟨i,c,h⟩
    exact ⟨i.val,(cardAbs D Lh b i).mp c,h⟩
  · rintro ⟨i,c,h⟩
    let u : S := ⟨i,tr D Lh _ k.property _ h⟩
    exact ⟨u,(cardAbs D Lh b u).mpr c,h⟩

lemma monoSmall (k : S) {w : A} (d : Data E k.val w) {b : A}
    (s : small E k.val b) : small E θ b := by
  obtain ⟨i,c,h⟩ := s
  exact ⟨i,c,D.hk.1.1 _ (below D Lh k d) _ h⟩

def cover {B : Type w} (e : B → B → Prop) (x k : B) :=
  ∃ b, transSet e b ∧ setIncl e x b ∧ small e k b

lemma coverAbs (k x : S) {w : A} (d : Data E k.val w) :
    cover R x k ↔ HProof.good E k.val x.val := by
  constructor
  · rintro ⟨b,t,i,s⟩
    exact covered d ((transAbs D Lh b).mp t) ((inclAbs D Lh x b).mp i)
      ((smallAbs D Lh k b).mp s)
  · rintro ⟨b,c,s⟩
    obtain ⟨t,i⟩ := ((closureIff _ _).mp c).1
    have h := (Lh b).mpr (covered D t (fun _ e => e) (monoSmall D Lh k d s))
    let u : S := ⟨b,h⟩
    exact ⟨u,(transAbs D Lh u).mpr t,(inclAbs D Lh x u).mpr i,(smallAbs D Lh k u).mpr s⟩

omit D Lh in
lemma levelIff {k H w : A} (d : Data E k w) :
    satisfies E (Core.hLevel 0 1) ![k,H] ↔ ∀ x, E x H ↔ HProof.good E k x := by
  obtain ⟨b,l⟩ := level d
  have e : satisfies E (Core.hLevel 0 1) ![k,H] ↔ H = b := levelReal d l ![k,H] 0 1 rfl
  rw [e]
  exact ⟨fun h => h.symm ▸ l,fun h => (extensionalitySemantics E).mp
    (d.z _ ((memZF _).mpr (.inl rfl))) H b fun x => (h x).trans (l x).symm⟩

lemma levelAbs (k H : S) {w : A} (d : Data E k.val w) :
    (∀ x : S, R x H ↔ cover R x k) ↔ satisfies E (Core.hLevel 0 1) ![k.val,H.val] := by
  rw [levelIff d]
  constructor
  · intro h x
    constructor
    · intro hx
      let u : S := ⟨x,tr D Lh _ H.property _ hx⟩
      exact (coverAbs D Lh k u d).mp ((h u).mp hx)
    · intro g
      obtain ⟨b,c,s⟩ := g
      let u : S := ⟨x,(Lh x).mpr ⟨b,c,monoSmall D Lh k d s⟩⟩
      exact (h u).mpr ((coverAbs D Lh k u d).mpr ⟨b,c,s⟩)
  · exact fun h x => (h x.val).trans (coverAbs D Lh k x d).symm

def coverF {α : Type} (x k : α) : Form α :=
  exist (ball none (inclF none (some none)) ⊓
    (inclF (some x) none ⊓ smF (some k) none))

omit D Lh in
lemma coverReal {α : Type} (x k : α) (v : α → A) :
    @Formula.Realize L A (interpret E) α (coverF x k) v ↔ cover E (v x) (v k) := by
  let _ := interpret E
  simp only [coverF,existClause,Formula.realize_inf,Core.ball,univClause,Formula.realize_imp,
    memReal,inclReal,smReal,Option.elim,cover,transSet]

def code : TupleForm 2 :=
  regAt 0 ⊓ univ ((mem none (some 1)).iff (coverF none (some 0)))

omit D Lh in
lemma codeReal (k H : A) : Core.truth E code ![k,H] ↔
    Reg E k ∧ ∀ x, E x H ↔ cover E x k := by
  let _ := interpret E
  simp only [Core.truth,code,Formula.realize_inf,regAtReal,univClause,Formula.realize_iff,
    memReal,coverReal,Option.elim]
  rfl

omit D Lh in
theorem levelCode : Specs.JointFoundations.FND02.ProperLevelRecognition.levelCode_type.{w} := by
  refine ⟨code,?_⟩
  intro M _ e z ac t y r h k H
  obtain ⟨w,d⟩ := dataOfReg z ac r
  have l := (levelIff d).mp h
  let _ : Nonempty (Elem e y) := ⟨k⟩
  refine ⟨(codeReal (E := inner e y) k H).trans ?_,?_⟩
  · rw [regAbs d l k]
    apply and_congr_right
    intro hk
    obtain ⟨u,g⟩ := dataOfReg z ac hk
    exact levelAbs d l k H g
  · intro hk hh x
    obtain ⟨u,g⟩ := dataOfReg z ac hk
    exact ((levelIff g).mp hh x.val).trans (realH g ![x.val,k.val] 0 1 rfl).symm

end JointFoundations.FND02.ProperLevelRecognition
