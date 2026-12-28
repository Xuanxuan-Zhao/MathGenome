import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.HierarchyAbsoluteness
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Hierarchy
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Metatheory
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02.Core.Absolute
open Omega Codes Codes.Grid Truth
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private indBy seqIff closeNext closeZero from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
variable {M : Type w} {E : M → M → Prop} {S : Set M}

theorem asMembership (A : L.Structure M) : ∃ R, A = interpret R := by
  refine ⟨fun x y => A.RelMap symbol ![x,y], ?_⟩
  apply Language.Structure.ext
  · funext n f
    exact nomatch f
  · funext n r t
    obtain ⟨rfl⟩ := r
    change A.RelMap symbol t = A.RelMap symbol ![t 0,t 1]
    congr 1
    funext i
    fin_cases i <;> rfl

/-- Compactness for one set-theoretic sentence. Every structure in the membership language is the interpretation of a binary relation. -/
theorem extract (p : L.Sentence)
    (h : ∀ {X : Type} [Nonempty X] (R : X → X → Prop), modelsZF R → satisfies R p default) :
    ∃ T : Finset L.Sentence, (T : L.Theory) ⊆ ZF ∧
      ∀ {X : Type w} [Nonempty X] (R : X → X → Prop), Models R T → satisfies R p default := by
  have valid : entails ZF p := by
    apply Theory.models_sentence_iff.mpr
    intro A
    have aux (X : Type) [Nonempty X] (B : L.Structure X) :
        letI := B
        X ⊨ ZF → X ⊨ p := by
      obtain ⟨R,rfl⟩ := asMembership B
      let := interpret R
      intro hz
      exact h R (hz.realize_of_mem)
    exact aux A inferInstance inferInstance
  obtain ⟨T,ht,hp⟩ := finite_consequence ZF p valid
  refine ⟨T,ht,?_⟩
  intro X _ R hr
  let := interpret R
  have : X ⊨ (T : L.Theory) := ⟨hr⟩
  exact entailsAt T p default hp

local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "u1" x:max => some (x)
local notation "u2" x:max => some (some (x))
variable {α : Type}

def seqForm (a n f : α) : Form α :=
  functionGraph f n ⊓ univ (univ ((eval (u2 f) v1 v0).imp (mem v0 (u2 a))))

def stockForm (a o : α) : Form α :=
  exist (exactSet (bex (u2 o) (seqForm (some (u2 a)) v0 v1)) v0) ⊓
  ball o (exist (exactSet (seqForm (some (u2 a)) v2 v0) v0) ⊓
    univ ((seqForm (u2 a) v1 v0).imp
      (ball (u2 a) (exist (appendForm v2 v3 v1 v0)))))

def basics : L.Sentence :=
  exist (omegaForm v0 ⊓ ball v0 (empty v0 ⊔ bex v1 (successor v0 v1)) ⊓
    univ (stockForm v0 v1))

def Stock (R : M → M → Prop) (a o : M) :=
  (∃ t, ∀ f, R f t ↔ ∃ n, R n o ∧ finiteSeq R a n f) ∧
  ∀ n, R n o → (∃ p, ∀ f, R f p ↔ finiteSeq R a n f) ∧
    ∀ f, finiteSeq R a n f → ∀ y, R y a → ∃ g, appended R f n y g

variable [Nonempty M]

theorem seqSpec (v : α → M) (a n f : α) :
    satisfies E (seqForm a n f) v ↔ finiteSeq E (v a) (v n) (v f) := by
  rw [seqForm,sat_inf]
  refine and_congr (graphFormulas E v f n a).2.2.1 ?_
  simp only [sat_all,sat_imp,sat_eval,memClause,Option.elim]

open private exactSpec from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Hierarchy

theorem stockSpec (v : α → M) (a o : α) :
    satisfies E (stockForm a o) v ↔ Stock E (v a) (v o) := by
  simp only [stockForm,sat_inf,sat_ex,exactSpec,sat_bex,seqSpec,ball,sat_all,sat_imp,
    memClause,appendForm,sat_iff,sat_or,sat_pair,Option.elim,Stock,appended]

theorem basicsSpec :
    satisfies E basics default ↔ ∃ o, (leastInductive E o ∧
      ∀ n, E n o → voidSet E n ∨ ∃ i, E i o ∧ nextSet E i n) ∧ ∀ a, Stock E a o := by
  simp only [basics,sat_ex,sat_inf,stockSpec,omegaForm,inductiveForm,ball,subset,
    sat_all,sat_imp,sat_or,sat_bex,sat_empty,Compiler.sat_succ,memClause,Option.elim,
    leastInductive,inductiveSet,incl]

theorem basicsZF (H : modelsZF E) : satisfies E basics default := by
  obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists E H
  refine basicsSpec.mpr ⟨o,⟨ho,fun n hn => ((omegaOrder E H o ho).2 n hn).2.2.1⟩,?_⟩
  intro a
  obtain ⟨t,h⟩ := finiteSequences E H o ho a
  refine ⟨t.exists,fun n hn => ⟨(h n hn).1.exists,?_⟩⟩
  intro f hf y hy
  obtain ⟨s,_,hs⟩ := ho.1.2 n hn
  obtain ⟨g,⟨hg,_⟩,_⟩ := (h n hn).2 f hf |>.2.2 y hy s hs
  exact ⟨g,hg⟩


section Transport
omit [Nonempty M]
variable (d : Down E S)
include d

theorem voidUp {z : S} (h : voidSet (sub E S) z) : voidSet E z.val :=
  fun x hx => h ⟨x,d x z.val hx z.property⟩ hx

theorem nextUp {i j : S} (h : nextSet (sub E S) i j) : nextSet E i.val j.val := by
  intro x
  constructor
  · intro hx
    exact ((h ⟨x,d _ _ hx j.property⟩).mp hx).imp id (congrArg Subtype.val)
  · rintro (hx|rfl)
    · exact (h ⟨x,d _ _ hx i.property⟩).mpr (.inl hx)
    · exact (h i).mpr (.inr rfl)

theorem twoUp {i j z : S} (h : twoSet (sub E S) i j z) : twoSet E i.val j.val z.val := by
  intro x
  constructor
  · intro hx
    exact ((h ⟨x,d _ _ hx z.property⟩).mp hx).imp (congrArg Subtype.val) (congrArg Subtype.val)
  · rintro (rfl|rfl)
    · exact (h i).mpr (.inl rfl)
    · exact (h j).mpr (.inr rfl)

theorem pairUp {i j z : S} (h : kuratowski (sub E S) i j z) : kuratowski E i.val j.val z.val := by
  obtain ⟨s,hs,p,hp,hz⟩ := h
  exact ⟨_,twoUp d hs,_,twoUp d hp,twoUp d hz⟩

theorem components {i j z : M} (hz : z ∈ S) (h : kuratowski E i j z) : i ∈ S ∧ j ∈ S := by
  obtain ⟨s,hs,p,hp,hz'⟩ := h
  have m := d p z ((hz' p).mpr (.inr rfl)) hz
  exact ⟨d _ _ ((hp i).mpr (.inl rfl)) m,d _ _ ((hp j).mpr (.inr rfl)) m⟩

theorem pairDown {i j z : S} (h : kuratowski E i.val j.val z.val) :
    kuratowski (sub E S) i j z := by
  have two {a b c : S} (t : twoSet E a.val b.val c.val) : twoSet (sub E S) a b c :=
    fun x => (t x.val).trans (or_congr Subtype.val_inj Subtype.val_inj)
  obtain ⟨s,hs,p,hp,hz⟩ := h
  exact ⟨⟨s,d _ _ ((hz s).mpr (.inl rfl)) z.property⟩,two hs,
    ⟨p,d _ _ ((hz p).mpr (.inr rfl)) z.property⟩,two hp,two hz⟩

theorem valueIff (f i y : S) : graphValue (sub E S) f i y ↔ graphValue E f.val i.val y.val := by
  constructor
  · rintro ⟨z,hz,k⟩
    exact ⟨_,hz,pairUp d k⟩
  · rintro ⟨z,hz,k⟩
    exact ⟨⟨z,d _ _ hz f.property⟩,hz,pairDown d k⟩

theorem valueMem {f : S} {i y : M} (h : graphValue E f.val i y) : i ∈ S ∧ y ∈ S := by
  obtain ⟨z,hz,k⟩ := h
  exact components d (d _ _ hz f.property) k

theorem graphIff (f n : S) : graphOn (sub E S) f n ↔ graphOn E f.val n.val := by
  constructor
  · rintro ⟨⟨a,b⟩,c⟩
    have tot (i : M) (hi : E i n.val) : ∃! y, graphValue E f.val i y := by
      let x : S := ⟨i,d _ _ hi n.property⟩
      obtain ⟨y,hy,u⟩ := b x hi
      refine ⟨_,(valueIff d f x y).mp hy,?_⟩
      intro t ht
      let w : S := ⟨t,(valueMem d (f := f) ht).2⟩
      exact congrArg Subtype.val (u w ((valueIff d f x w).mpr ht))
    refine ⟨⟨fun i => ⟨fun hi => (tot i hi).exists,?_⟩,tot⟩,?_⟩
    · rintro ⟨y,hy⟩
      obtain ⟨s,t⟩ := valueMem d (f := f) hy
      exact (a ⟨i,s⟩).mpr ⟨⟨y,t⟩,(valueIff d _ _ _).mpr hy⟩
    · intro z hz
      obtain ⟨i,hi,y,k⟩ := c ⟨z,d _ _ hz f.property⟩ hz
      exact ⟨i.val,hi,y.val,pairUp d k⟩
  · rintro ⟨⟨a,b⟩,c⟩
    have tot (x : S) (hx : sub E S x n) : ∃! y, graphValue (sub E S) f x y := by
      obtain ⟨y,hy,u⟩ := b x.val hx
      exact ⟨⟨y,(valueMem d (f := f) hy).2⟩,(valueIff d _ _ _).mpr hy,
        fun t ht => Subtype.ext (u t.val ((valueIff d _ _ _).mp ht))⟩
    refine ⟨⟨fun i => ⟨fun hi => (tot i hi).exists,?_⟩,tot⟩,?_⟩
    · rintro ⟨y,hy⟩
      exact (a i.val).mpr ⟨y.val,(valueIff d _ _ _).mp hy⟩
    · intro z hz
      obtain ⟨i,hi,y,k⟩ := c z.val hz
      obtain ⟨s,t⟩ := components d z.property k
      exact ⟨⟨i,s⟩,hi,⟨y,t⟩,pairDown d k⟩

theorem finiteIff (a n f : S) : finiteSeq (sub E S) a n f ↔ finiteSeq E a.val n.val f.val := by
  refine and_congr (graphIff d f n) ⟨?_,?_⟩
  · intro h i y hy
    obtain ⟨s,t⟩ := valueMem d (f := f) hy
    exact h ⟨i,s⟩ ⟨y,t⟩ ((valueIff d _ _ _).mpr hy)
  · exact fun h i y hy => h i.val y.val ((valueIff d _ _ _).mp hy)
end Transport

variable [Nonempty S]

omit [Nonempty S] in
theorem omegaUp (H : modelsZF E) (d : Down E S) {o : S}
    (ho : leastInductive (sub E S) o)
    (pred : ∀ n : S, sub E S n o → voidSet (sub E S) n ∨
      ∃ i, sub E S i o ∧ nextSet (sub E S) i n) : leastInductive E o.val := by
  obtain ⟨z,hz,ez⟩ := ho.1.1
  refine ⟨⟨⟨z.val,hz,voidUp d ez⟩,?_⟩,?_⟩
  · intro x hx
    obtain ⟨y,hy,k⟩ := ho.1.2 ⟨x,d _ _ hx o.property⟩ hx
    exact ⟨y.val,hy,nextUp d k⟩
  intro a ha x hx
  by_contra hn
  obtain ⟨b,hb,_⟩ := exactSubset E H (mem none (some 0)).not ![a] o.val
  have bad (t) : E t b ↔ E t o.val ∧ ¬ E t a := by
    rw [hb,FND02.satisfies,sat_not]
    rfl
  obtain ⟨t,ht,k⟩ := (foundationSemantics E).mp (H _ (by simp [memZF])) b
    ⟨x,(bad x).mpr ⟨hx,hn⟩⟩
  obtain ⟨ht',nt⟩ := (bad t).mp ht
  rcases pred ⟨t,d _ _ ht' o.property⟩ ht' with h|⟨i,hi,hs⟩
  · exact nt (closeZero H ha (voidUp d h))
  have s := nextUp d hs
  exact nt (closeNext H ha (by
    by_contra ni
    exact k i.val ((s i.val).mpr (.inr rfl)) ((bad i.val).mpr ⟨hi,ni⟩)) s)

theorem appendUp (H : modelsZF E) (d : Down E S)
    (pairing : satisfies (sub E S) pairingAx default)
    {f i y g : S} (h : appended (sub E S) f i y g) :
    appended E f.val i.val y.val g.val := by
  have two := (pairingSemantics (sub E S)).mp pairing
  obtain ⟨s,hs⟩ := two i i
  obtain ⟨p,hp⟩ := two i y
  obtain ⟨q,hq⟩ := two s p
  have l : kuratowski (sub E S) i y q := ⟨s,hs,p,hp,hq⟩
  intro z
  constructor
  · intro hz
    exact ((h ⟨z,d _ _ hz g.property⟩).mp hz).imp id (pairUp d)
  · rintro (hz|hz)
    · exact (h ⟨z,d _ _ hz f.property⟩).mpr (.inl hz)
    · rw [(pairEquality E H _ _ _ _ _ _ hz (pairUp d l)).mpr ⟨rfl,rfl⟩]
      exact (h q).mpr (.inr l)

theorem splitLast (H : modelsZF E) {o a i j f : M} (ho : leastInductive E o)
    (hi : E i o) (s : nextSet E i j) (hf : finiteSeq E a j f) :
    ∃ r y, finiteSeq E a i r ∧ E y a ∧ appended E r i y f := by
  have h := (finiteSequences E H o ho a).2 j (closeNext H ho.1 hi s)
  obtain ⟨r,⟨hr,hr'⟩,_⟩ := (h.2 f hf).2.1 i (fun t ht => (s t).mpr (.inl ht)) hi
  have ii := (s i).mpr (.inr rfl)
  obtain ⟨y,hy,u⟩ := hf.1.1.2 i ii
  refine ⟨r,y,hr',hf.2 i y hy,?_⟩
  intro z
  constructor
  · intro hz
    obtain ⟨x,hx,t,ht⟩ := hf.1.2 z hz
    rcases (s x).mp hx with hxi|rfl
    · exact .inl ((hr z).mpr ⟨hz,x,hxi,t,ht⟩)
    · exact .inr (u t ⟨z,hz,ht⟩ ▸ ht)
  · rintro (hz|hz)
    · exact ((hr z).mp hz).1
    · obtain ⟨w,hw,kw⟩ := hy
      rwa [(pairEquality E H _ _ _ _ _ _ hz kw).mpr ⟨rfl,rfl⟩]

/-- The induction predicate uses the inner set of all tuples as a parameter. It does not mention the potentially undefinable class S. -/
theorem allTuples (H : modelsZF E) (d : Down E S) (pairing : satisfies (sub E S) pairingAx default)
    {o a : S} (ho : leastInductive E o.val) (ha : Stock (sub E S) a o) :
    ∀ n, E n o.val → ∀ f, finiteSeq E a.val n f → f ∈ S := by
  obtain ⟨b,hb⟩ := ha.1
  let R (n : M) := ∀ f, finiteSeq E a.val n f → E f b.val
  let p : Form (Option (Fin 2)) :=
    univ ((seqForm (some (some 0)) v1 v0).imp (mem v0 (some (some 1))))
  have hp (n : M) : satisfies E p (fun i => i.elim n ![a.val,b.val]) ↔ R n := by
    simp only [p,sat_all,sat_imp,seqSpec,memClause,Option.elim]
    rfl
  suffices h : ∀ n, E n o.val → R n from fun n hn f hf => d _ _ (h n hn f hf) b.property
  apply indBy H ho R p _ hp
  · intro z hz f hf
    have eq : f = z := extSet H fun t => iff_of_false (fun ht => by
      obtain ⟨x,hx,_⟩ := hf.1.2 t ht
      exact hz x hx) (hz t)
    subst f
    let w : S := ⟨z,d _ _ (closeZero H ho.1 hz) o.property⟩
    exact (hb w).mpr ⟨w,closeZero H ho.1 hz,(finiteIff d a w w).mpr hf⟩
  · intro i j hi s ih f hf
    obtain ⟨r,y,hr,hy,hf'⟩ := splitLast H ho hi s hf
    let u : S := ⟨i,d _ _ hi o.property⟩
    let v : S := ⟨r,d _ _ (ih r hr) b.property⟩
    let t : S := ⟨y,d _ _ hy a.property⟩
    obtain ⟨g,hg⟩ := (ha.2 u hi).2 v ((finiteIff d a u v).mpr hr) t hy
    have ag := appendUp H d pairing hg
    have eq : f = g.val := extSet H fun z => (hf' z).trans (ag z).symm
    rw [eq] at hf ⊢
    have hj := closeNext H ho.1 hi s
    let w : S := ⟨j,d _ _ hj o.property⟩
    exact (hb g).mpr ⟨w,hj,(finiteIff d a w g).mpr hf⟩

theorem powerFragment :
    ∃ T : Finset L.Sentence, (T : L.Theory) ⊆ ZF ∧
      ∀ {X : Type w} [Nonempty X] (R : X → X → Prop), modelsZF R →
      ∀ (U : Set X) [Nonempty U], Down R U → Models (sub R U) T →
        ∃ o : U, leastInductive (sub R U) o ∧ leastInductive R o.val ∧ Powers R U o := by
  classical
  obtain ⟨T,ht,h⟩ := extract.{w} basics (fun _ H => basicsZF H)
  refine ⟨insert pairingAx T,?_,?_⟩
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl|k
    · simp [memZF]
    · exact ht k
  intro X _ R H U _ d hU
  have pairing := hU pairingAx (Finset.mem_insert_self _ _)
  obtain ⟨o,⟨ho,pred⟩,st⟩ := basicsSpec.mp (h (sub R U)
    (fun p hp => hU p (Finset.mem_insert_of_mem hp)))
  have ha := omegaUp H d ho pred
  refine ⟨o,ho,ha,?_⟩
  intro m n hn
  obtain ⟨p,hp⟩ := ((st m).2 n hn).1
  refine ⟨p,hp,fun q => ⟨?_,?_⟩⟩
  · intro hq
    let t : U := ⟨q,d _ _ hq p.property⟩
    exact (finiteIff d m n t).mp ((hp t).mp hq)
  · intro hq
    let t : U := ⟨q,allTuples H d pairing ha (st m) n.val hn q hq⟩
    exact (hp t).mpr ((finiteIff d m n t).mpr hq)

open private closureIff from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TransitiveClosure

def coverForm (o a b f : α) : Form α :=
  functionGraph f o ⊓
  univ ((empty v0).imp (eval (u1 f) v0 (u1 a))) ⊓
  ball o (univ (univ (univ
    ((successor v3 v2 ⊓ eval (u2 (u2 f)) v3 v1 ⊓ eval (u2 (u2 f)) v2 v0).imp
      (ball v0 (bex v2 (mem v1 v0))))))) ⊓
  ball b (bex (u1 o) (exist (eval (some (u2 f)) v1 v0 ⊓ mem v2 v0)))

def coverSentence : L.Sentence :=
  univ ((omegaForm v0).imp (univ (exist (TC v1 v0 ⊓ exist (coverForm v3 v2 v1 v0)))))

def Cover (R : M → M → Prop) (o a b f : M) :=
  ((graphOn R f o ∧ ∀ z, voidSet R z → graphValue R f z a) ∧
    ∀ n, R n o → ∀ s x y, (nextSet R n s ∧ graphValue R f n x) ∧ graphValue R f s y →
      ∀ t, R t y → ∃ u, R u x ∧ R t u) ∧
  ∀ t, R t b → ∃ n, R n o ∧ ∃ x, graphValue R f n x ∧ R t x

theorem coverSpec (v : α → M) (o a b f : α) :
    satisfies E (coverForm o a b f) v ↔ Cover E (v o) (v a) (v b) (v f) := by
  have g : satisfies E (functionGraph f o) v ↔ graphOn E (v f) (v o) :=
    (graphFormulas E v f o o).2.2.1
  simp only [coverForm,g,sat_inf,sat_all,sat_empty,sat_imp,sat_eval,ball,sat_bex,
    sat_ex,Compiler.sat_succ,memClause,Option.elim,Cover]

theorem omegaReal (v : α → M) (i : α) :
    satisfies E (omegaForm i) v ↔ leastInductive E (v i) := by
  simp only [omegaForm,inductiveForm,ball,subset,sat_all,sat_imp,sat_inf,
    sat_bex,sat_empty,Compiler.sat_succ,memClause,Option.elim,leastInductive,inductiveSet,incl]

theorem closureReal (v : α → M) (i j : α) :
    satisfies E (TC i j) v ↔ closureGraph E (v i) (v j) :=
  (TCClause E v i j).trans (closureIff _ _).symm

theorem coverSentenceSpec : satisfies E coverSentence default ↔
    ∀ o, leastInductive E o → ∀ a, ∃ b, closureGraph E a b ∧ ∃ f, Cover E o a b f := by
  simp only [coverSentence,sat_all,sat_imp,omegaReal,sat_ex,sat_inf,closureReal,coverSpec,Option.elim]

theorem coverZF (H : modelsZF E) : satisfies E coverSentence default := by
  apply coverSentenceSpec.mpr
  intro o ho a
  obtain ⟨f,b,g,z,s,r,_,_,_,h,_⟩ := unionIteration E H o ho a
  exact ⟨b,h,f,⟨⟨g,z⟩,fun n hn j x y k t => (s n j x y hn k.1.1 k.1.2 k.2 t).mp⟩,
    fun t => (r t).mp⟩

omit [Nonempty M] [Nonempty S] in
theorem inclIff (d : Down E S) (a b : S) :
    incl (sub E S) a b ↔ incl E a.val b.val :=
  ⟨fun h x hx => h ⟨x,d _ _ hx a.property⟩ hx,fun h x hx => h x.val hx⟩

omit [Nonempty M] [Nonempty S] in
theorem transIff (d : Down E S) (a : S) :
    Omega.transSet (sub E S) a ↔ Omega.transSet E a.val := by
  constructor
  · intro h x hx
    let t : S := ⟨x,d _ _ hx a.property⟩
    exact (inclIff d t a).mp (h t hx)
  · exact fun h x hx => (inclIff d x a).mpr (h x.val hx)

/-- To test minimality against an external transitive set, bound each entry of the internal union iteration by that set. -/
theorem closureUp (H : modelsZF E) (d : Down E S) {o a b f : S}
    (ho : leastInductive E o.val) (hb : closureGraph (sub E S) a b)
    (hf : Cover (sub E S) o a b f) : closureGraph E a.val b.val := by
  obtain ⟨⟨⟨g,z⟩,s⟩,r⟩ := hf
  have gb := (graphIff d f o).mp g
  obtain ⟨⟨tr,inc⟩,_⟩ := (closureIff a b).mp hb
  refine (closureIff a.val b.val).mpr ⟨⟨(transIff d b).mp tr,(inclIff d a b).mp inc⟩,?_⟩
  rintro c ⟨tc,ac⟩
  let R (n : M) := ∀ x, graphValue E f.val n x → incl E x c
  let p : Form (Option (Fin 2)) :=
    univ ((eval (some (some 0)) v1 v0).imp (subset v0 (some (some 1))))
  have hp (n : M) : satisfies E p (fun i => i.elim n ![f.val,c]) ↔ R n := by
    simp only [p,sat_all,sat_imp,sat_eval,subset,ball,memClause,Option.elim]
    rfl
  have h : ∀ n, E n o.val → R n := by
    apply indBy H ho R p _ hp
    · intro i hi x hx
      have io := closeZero H ho.1 hi
      let t : S := ⟨i,d _ _ io o.property⟩
      have ha := (valueIff d f t a).mp (z t (fun y => hi y.val))
      rwa [(gb.1.2 i io).unique hx ha]
    · intro n j hn hj ih y hy t ht
      obtain ⟨x,hx⟩ := (gb.1.1 n).mp hn
      obtain ⟨an,ax⟩ := valueMem d (f := f) hx
      obtain ⟨aj,ay⟩ := valueMem d (f := f) hy
      have next : nextSet (sub E S) ⟨n,an⟩ ⟨j,aj⟩ :=
        fun i => (hj i.val).trans (or_congr Iff.rfl ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩)
      obtain ⟨u,hu,tu⟩ := s ⟨n,an⟩ hn ⟨j,aj⟩ ⟨x,ax⟩ ⟨y,ay⟩
        ⟨⟨next,(valueIff d _ _ _).mpr hx⟩,(valueIff d _ _ _).mpr hy⟩ ⟨t,d _ _ ht ay⟩ ht
      exact tc u.val (ih x hx u.val hu) t tu
  intro t ht
  obtain ⟨n,hn,x,hx,tx⟩ := r ⟨t,d _ _ ht b.property⟩ ht
  exact h n.val hn x.val ((valueIff d _ _ _).mp hx) t tx

theorem ordIff (H : modelsZF E) (d : Down E S) (i : S) :
    isOrdSet (sub E S) i ↔ isOrdSet E i.val := by
  constructor
  · rintro ⟨ti,_,irr,cmp,tran⟩
    refine ⟨(transIff d i).mp ti,?_,?_,?_,?_⟩
    · intro b _ hb
      obtain ⟨x,hx,h⟩ := (foundationSemantics E).mp (H _ (by simp [memZF])) b hb
      exact ⟨x,hx,fun y hy yx => h y yx hy⟩
    · exact fun x hx => irr ⟨x,d _ _ hx i.property⟩ hx
    · intro x hx y hy
      exact (cmp ⟨x,d _ _ hx i.property⟩ hx ⟨y,d _ _ hy i.property⟩ hy).imp
        (congrArg Subtype.val) id
    · exact fun x hx y hy z hz => tran ⟨x,d _ _ hx i.property⟩ hx
        ⟨y,d _ _ hy i.property⟩ hy ⟨z,d _ _ hz i.property⟩ hz
  · rintro ⟨ti,w,irr,cmp,tran⟩
    refine ⟨(transIff d i).mpr ti,?_,fun x => irr x.val,?_,?_⟩
    · rintro b hb ⟨x,hx⟩
      obtain ⟨y,hy,h⟩ := w b.val ((inclIff d b i).mp hb) ⟨x.val,hx⟩
      exact ⟨⟨y,d _ _ hy b.property⟩,hy,fun z => h z.val⟩
    · exact fun x hx y hy => (cmp x.val hx y.val hy).imp Subtype.ext id
    · exact fun x hx y hy z => tran x.val hx y.val hy z.val


open Constructible OrdinalRec
open private Clause Start UnionBelow startSpec ordSpec supSpec limSpec graphSpec
    levelSpec segmentSpec nextOrd from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Hierarchy

def canonical : Programs := programs pairingForms (Compiler.transition pairingForms)

theorem canonicalWorks (H : modelsZF E) {o : M} (ho : leastInductive E o) :
    ∃ D : Machine E o, D.Laws ∧ D.represents canonical ∧ D.codeSets := by
  obtain ⟨B⟩ := baseExists H ho
  obtain ⟨U⟩ := enumerate B
  exact assemble H ho U.arithmetic pairingForms U.forms _ (Compiler.transition_spec H ho U.forms)

variable {P : Programs}
def opForm (P : Programs) (b : Bool) (a m y : α) :=
  Formula.relabel ![a,m,y] (step P (param b 0) 1 2)
def levForm (P : Programs) (u b : Bool) (a i y : α) :=
  Formula.relabel ![a,i,y] (stage P (param u 0) (param b 0) 1 2)

theorem triple (p : TupleForm 3) (v : α → M) (a m y : α) :
    satisfies E (Formula.relabel ![a,m,y] p) v ↔ satisfies E p ![v a,v m,v y] := by
  let _ := interpret E
  unfold satisfies
  rw [Formula.realize_relabel]
  have h : v ∘ ![a,m,y] = ![v a,v m,v y] := by funext j; fin_cases j <;> rfl
  rw [h]

theorem opReal (b : Bool) (v : α → M) (a m y : α) :
    satisfies E (opForm P b a m y) v ↔ Constructible.operation E P b (v a) (v m) (v y) :=
  triple _ v a m y

theorem levReal (u b : Bool) (v : α → M) (a i y : α) :
    satisfies E (levForm P u b a i y) v ↔ level E P u b (v a) (v i) (v y) :=
  triple _ v a i y

def lawForm (P : Programs) (u b : Bool) (a f i y : α) :=
  (empty i ⊓ initial (param u a) y) ⊔
  bex i (successor v0 (u1 i) ⊓ exist (eval (u2 f) v1 v0 ⊓
    opForm P b (u2 a) v0 (u2 y))) ⊔
  ((empty i).not ⊓ (bex i (successor v0 (u1 i))).not ⊓ ordinalSupBelow (graphRel f) i y)

theorem lawReal (u b : Bool) (v : α → M) (a f i y : α) :
    satisfies E (lawForm P u b a f i y) v ↔ Clause E P u b (v a) (graphValue E (v f)) (v i) (v y) := by
  simp only [lawForm,sat_or,sat_inf,sat_empty,startSpec,sat_bex,Compiler.sat_succ,sat_ex,
    sat_eval,opReal,sat_not,supSpec,Option.elim,Clause,limitAt]
  have h : (∃ j, E j (v i) ∧ nextSet E j (v i)) ↔ ∃ j, nextSet E j (v i) :=
    exists_congr fun j => ⟨And.right,fun s => ⟨(s j).mpr (.inr rfl),s⟩⟩
  simp only [h,and_assoc]

def segmentForm (P : Programs) (u b : Bool) (a i m : α) :=
  ordinal i ⊓ exist (successor (u1 i) v0 ⊓ exist (
    (functionGraph v0 v1 ⊓ ball v1 (exist (eval v2 v1 v0 ⊓
      lawForm P u b (u2 (u2 a)) v2 v1 v0))) ⊓ eval v0 (u2 i) (u2 m)))

def Segment (R : M → M → Prop) (P : Programs) (u b : Bool) (a i m : M) :=
  isOrdSet R i ∧ ∃ k, nextSet R i k ∧ ∃ f, (graphOn R f k ∧
    ∀ j, R j k → ∃ y, graphValue R f j y ∧ Clause R P u b a (graphValue R f) j y) ∧
    graphValue R f i m

theorem segmentReal (u b : Bool) (v : α → M) (a i m : α) :
    satisfies E (segmentForm P u b a i m) v ↔ Segment E P u b (v a) (v i) (v m) := by
  simp only [segmentForm,sat_inf,ordSpec,sat_ex,Compiler.sat_succ,graphSpec,ball,sat_all,
    sat_imp,memClause,sat_eval,lawReal,Option.elim,Segment]

theorem segmentLevel {o : M} {D : Machine E o} (C : Context D P) (u b : Bool) (a i m : M) :
    level E P u b a i m ↔ Segment E P u b a i m := by
  refine (levelSpec C ![a,i,m] u b 0 1 2).trans ?_
  refine and_congr_right fun hi => exists_congr fun k => and_congr_right fun hk =>
    exists_congr fun f => and_congr_left' ?_
  exact segmentSpec C u b a f k (nextOrd C.H hi hk)


def existence (P : Programs) (u b : Bool) : L.Sentence :=
  univ (univ (exist (opForm P b v2 v1 v0) ⊓
    ((ordinal v0).imp (exist (levForm P u b v2 v1 v0))) ⊓
    univ ((levForm P u b v2 v1 v0).imp (segmentForm P u b v2 v1 v0))))

def ExistLaws (R : M → M → Prop) (P : Programs) (u b : Bool) :=
  ∀ a i, ((∃ y, Constructible.operation R P b a i y) ∧
    (isOrdSet R i → ∃ y, level R P u b a i y)) ∧
    ∀ y, level R P u b a i y → Segment R P u b a i y

theorem existenceReal (u b : Bool) :
    satisfies E (existence P u b) default ↔ ExistLaws E P u b := by
  simp only [existence,sat_all,sat_ex,sat_inf,sat_imp,opReal,ordSpec,levReal,
    segmentReal,Option.elim,ExistLaws]

def supply : L.Sentence := coverSentence ⊓ existence canonical false false ⊓
    existence canonical true false ⊓ existence canonical false true ⊓ existence canonical true true

theorem supplyReal : satisfies E supply default ↔ satisfies E coverSentence default ∧
    ∀ u b, ExistLaws E canonical u b := by
  simp only [supply,sat_inf,existenceReal]
  constructor
  · rintro ⟨⟨⟨⟨h,hff⟩,htf⟩,hft⟩,htt⟩
    refine ⟨h,?_⟩
    rintro (_|_) (_|_)
    · exact hff
    · exact hft
    · exact htf
    · exact htt
  · exact fun ⟨h,e⟩ => ⟨⟨⟨⟨h,e _ _⟩,e _ _⟩,e _ _⟩,e _ _⟩

theorem supplyZF (H : modelsZF E) : satisfies E supply default := by
  obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists E H
  obtain ⟨D,Lw,R,_⟩ := canonicalWorks H ho
  have C : Context D canonical := ⟨H,ho,Lw,R⟩
  refine supplyReal.mpr ⟨coverZF H,?_⟩
  intro u b a i
  exact ⟨⟨(operationExists C b a i).exists,fun hi => ((hierarchyLaws C u b a).1 i hi).exists⟩,
    fun y => (segmentLevel C u b a i y).mp⟩

def TCUp (R : M → M → Prop) (U : Set M) [Nonempty U] :=
  ∀ a b : U, closureGraph (sub R U) a b → closureGraph R a.val b.val

def OpUp (R : M → M → Prop) (U : Set M) [Nonempty U] (P : Programs) :=
  ∀ b (a m y : U), Constructible.operation (sub R U) P b a m y →
    Constructible.operation R P b a.val m.val y.val

theorem tcTransfer (H : modelsZF E) (d : Down E S) {o : S}
    (hi : leastInductive (sub E S) o) (ho : leastInductive E o.val)
    (h : satisfies (sub E S) coverSentence default) :
    TCUp E S ∧ ∀ a : S, ∃ b, closureGraph (sub E S) a b ∧ closureGraph E a.val b.val := by
  have t (a : S) : ∃ b, closureGraph (sub E S) a b ∧ closureGraph E a.val b.val := by
    obtain ⟨b,hb,f,hf⟩ := coverSentenceSpec.mp h o hi a
    exact ⟨b,hb,closureUp H d ho hb hf⟩
  refine ⟨?_,t⟩
  intro a b hb
  obtain ⟨c,hc,k⟩ := t a
  have p := (closureIff a b).mp hb
  have q := (closureIff a c).mp hc
  have eq := extSet H (a := b.val) (b := c.val)
    fun x => ⟨(inclIff d b c).mp (p.2 c q.1) x,(inclIff d c b).mp (q.2 b p.1) x⟩
  rwa [eq]


theorem clauseUp (d : Down E S) (tc : TCUp E S) (op : OpUp E S P)
    {u b : Bool} {a f i y : S}
    (h : Clause (sub E S) P u b a (graphValue (sub E S) f) i y) :
    Clause E P u b a.val (graphValue E f.val) i.val y.val := by
  rcases h with ((⟨hi,hy⟩|⟨j,hj,s,m,hm,k⟩)|⟨⟨nz,ns⟩,un⟩)
  · refine .inl (.inl ⟨voidUp d hi,?_⟩)
    cases u
    · exact voidUp d (z := y) hy
    · obtain ⟨t,ht,k⟩ := hy
      refine ⟨t.val,?_,tc t y k⟩
      intro x
      constructor
      · intro hx
        exact congrArg Subtype.val ((ht ⟨x,d _ _ hx t.property⟩).mp hx)
      · rintro rfl
        exact (ht a).mpr rfl
  · exact .inl (.inr ⟨j.val,hj,nextUp d s,m.val,(valueIff d _ _ _).mp hm,op b a m y k⟩)
  · refine .inr ⟨⟨fun e => nz (fun t => e t.val),?_⟩,?_⟩
    · rintro ⟨t,ht⟩
      let j : S := ⟨t,d _ _ ((ht t).mpr (.inr rfl)) i.property⟩
      exact ns ⟨j,fun x => (ht x.val).trans
        (or_congr Iff.rfl ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩)⟩
    · intro t
      constructor
      · intro ht
        obtain ⟨j,hj,m,hm,tm⟩ := (un ⟨t,d _ _ ht y.property⟩).mp ht
        exact ⟨j.val,hj,m.val,(valueIff d _ _ _).mp hm,tm⟩
      · rintro ⟨j,hj,m,hm,tm⟩
        obtain ⟨sj,sm⟩ := valueMem d (f := f) hm
        exact (un ⟨t,d _ _ tm sm⟩).mpr ⟨⟨j,sj⟩,hj,⟨m,sm⟩,(valueIff d _ _ _).mpr hm,tm⟩

/-- Transfer the entire recursion witness. The ambient uniqueness theorem then compares the stages without induction on an external class. -/
theorem segmentUp (H : modelsZF E) (d : Down E S) (tc : TCUp E S) (op : OpUp E S P)
    {u b : Bool} {a i m : S} (h : Segment (sub E S) P u b a i m) :
    Segment E P u b a.val i.val m.val := by
  obtain ⟨hi,k,hk,f,⟨g,w⟩,v⟩ := h
  refine ⟨(ordIff H d i).mp hi,k.val,nextUp d hk,f.val,
    ⟨(graphIff d f k).mp g,?_⟩,(valueIff d f i m).mp v⟩
  intro j hj
  obtain ⟨y,hy,q⟩ := w ⟨j,d _ _ hj k.property⟩ hj
  exact ⟨y.val,(valueIff d _ _ _).mp hy,clauseUp d tc op q⟩

omit [Nonempty M] [Nonempty S] in
theorem transferUnique {A : S → Prop} {B : M → Prop}
    (ex : ∃ y, A y) (up : ∀ y, A y → B y.val) (uniq : ∃! x, B x) :
    (∃! y, A y) ∧ ∀ y, A y ↔ B y.val := by
  obtain ⟨y,hy⟩ := ex
  have eq (x : S) (hx : B x.val) : x = y := Subtype.ext (uniq.unique hx (up y hy))
  exact ⟨⟨y,hy,fun x hx => eq x (up x hx)⟩,fun x => ⟨up x,fun hx => (eq x hx).symm ▸ hy⟩⟩

theorem stagesOfOperation (H : modelsZF E) (d : Down E S)
    {o : S} (hi : leastInductive (sub E S) o) (ho : leastInductive E o.val)
    (h : satisfies (sub E S) supply default) (op : OpUp E S canonical) :
    Stages E S canonical := by
  obtain ⟨D,l,r,_⟩ := canonicalWorks H ho
  have C : Context D canonical := ⟨H,ho,l,r⟩
  obtain ⟨cov,ex⟩ := supplyReal.mp h
  obtain ⟨tc,t⟩ := tcTransfer H d hi ho cov
  have q (b : Bool) (a m : S) := transferUnique (ex false b a m).1.1
    (op b a m) (operationExists C b a.val m.val)
  refine ⟨t,fun b a m => (q b a m).1,fun b a m => (q b a m).2,?_⟩
  intro u b a i
  have laws := hierarchyLaws C u b a.val
  have up (y : S) (hy : level (sub E S) canonical u b a i y) :
      level E canonical u b a.val i.val y.val :=
    (segmentLevel C u b a.val i.val y.val).mpr
      (segmentUp H d tc op ((ex u b a i).2 y hy))
  have tr (k : isOrdSet E i.val) := transferUnique
    ((ex u b a i).1.2 ((ordIff H d i).mpr k)) up (laws.1 i.val k)
  exact ⟨ordIff H d i,fun k => (tr k).1,fun m =>
    ⟨up m,fun hm => ((tr ((laws.2.1 i.val m.val hm).1)).2 m).mpr hm⟩⟩


section Evaluation
open private voidEq nextEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
variable {o m e a r s h : S} {b : Bool} {I : Machine (sub E S) o} {D : Machine E o.val}
local notation "N" => Num E o.val
local notation "J" => Num (sub E S) o
local notation "↑ₙ" x:max => liftNum E S (x)

omit [Nonempty M] [Nonempty S] in
theorem numOnto (d : Down E S) (x : N) : ∃ y : J, ↑ₙ y = x :=
  ⟨⟨⟨x.val,d _ _ x.property o.property⟩,x.property⟩,rfl⟩

omit [Nonempty M] [Nonempty S] in
theorem numInj : Function.Injective (liftNum E S (o := o)) :=
  fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun x : N => x.val) h))

omit [Nonempty M] [Nonempty S] in
theorem holdsIff (d : Down E S) (r c s h : S) :
    Holds (sub E S) r c s h ↔ Holds E r.val c.val s.val h.val := by
  constructor
  · rintro ⟨k,hk,p,hp,l⟩
    exact ⟨k.val,hk,p.val,pairUp d hp,pairUp d l⟩
  · rintro ⟨k,hk,p,hp,l⟩
    have sk := d _ _ hk r.property
    have sp := (components d sk l).2
    exact ⟨⟨k,sk⟩,hk,⟨p,sp⟩,pairDown d hp,pairDown d l⟩

omit [Nonempty M] [Nonempty S] in
theorem heldMem (d : Down E S) {c t u : M} (l : Holds E r.val c t u) : u ∈ S := by
  obtain ⟨k,hk,p,hp,l⟩ := l
  exact (components d (components d (d _ _ hk r.property) l).2 hp).2

variable (d : Down E S) (C : Context D P) (A : Syntax E S P D I)

include C A d in
theorem zeroLift : ↑ₙ I.ops.zero = D.ops.zero := by
  apply Subtype.ext
  exact voidEq C.H (voidUp d A.1.empty) C.Lw.empty

include C A d in
theorem succLift (x : J) : ↑ₙ (I.ops.succ x) = D.ops.succ (↑ₙ x) :=
  Subtype.ext (nextEq C.H (nextUp d (A.1.next x)) (C.Lw.next (↑ₙ x)))

include A in
omit [Nonempty M] in
theorem pairLift (x y : J) : ↑ₙ (I.ops.pair x y) = D.ops.pair (↑ₙ x) (↑ₙ y) :=
  A.2.2.2.1 .pair x y x

include C A d in
theorem numeralLift (i : ℕ) : ↑ₙ (I.ops.num i) = D.ops.num i := by
  induction i with
  | zero => exact zeroLift d C A
  | succ i ih => exact (succLift d C A _).trans (congrArg D.ops.succ ih)

include C A d in
theorem widthLift (x : J) : ↑ₙ (width I x) = width D (↑ₙ x) := by
  have l := A.2.2.2.1 (.test .width) I.ops.zero I.ops.zero x
  simp only [Machine.exec,zeroLift d C A] at l
  exact l

include C A d in
theorem varIff (s h : S) (x : J) (v : M) :
    readVar D s.val h.val (↑ₙ x) v ↔ ∃ t : S, t.val = v ∧ readVar I s h x t := by
  have free (i : J) : I.ops.pair I.ops.zero i = x ↔ D.ops.pair D.ops.zero (↑ₙ i) = ↑ₙ x := by
    rw [← (numInj (E := E) (S := S) (o := o)).eq_iff,pairLift A,zeroLift d C A]
  have bound (i : J) : I.ops.pair (I.ops.succ i) I.ops.zero = x ↔
      D.ops.pair (D.ops.succ (↑ₙ i)) D.ops.zero = ↑ₙ x := by
    rw [← (numInj (E := E) (S := S) (o := o)).eq_iff,pairLift A,zeroLift d C A,succLift d C A]
  constructor
  · rintro ⟨j,k⟩
    obtain ⟨i,rfl⟩ := numOnto d j
    rcases k with ⟨l,g⟩|⟨l,g⟩
    · exact ⟨⟨v,(valueMem d (f := s) g).2⟩,rfl,i,.inl ⟨(free i).mpr l,(valueIff d _ _ _).mpr g⟩⟩
    · exact ⟨⟨v,(valueMem d (f := h) g).2⟩,rfl,i,.inr ⟨(bound i).mpr l,(valueIff d _ _ _).mpr g⟩⟩
  · rintro ⟨t,rfl,i,k⟩
    refine ⟨↑ₙ i,?_⟩
    exact k.imp (fun l => ⟨(free i).mp l.1,(valueIff d _ _ _).mp l.2⟩)
      (fun l => ⟨(bound i).mp l.1,(valueIff d _ _ _).mp l.2⟩)


variable (pairing : satisfies (sub E S) pairingAx default)

include d C A pairing in
theorem branchIff (m e a r s h : S) (n t x y : J) :
    Branch I m e a r n s h t x y ↔
    Branch D m.val e.val a.val r.val (↑ₙ n) s.val h.val (↑ₙ t) (↑ₙ x) (↑ₙ y) := by
  have tag (i : ℕ) : t = I.ops.num i ↔ ↑ₙ t = D.ops.num i := by
    rw [← numeralLift d C A i]
    exact (numInj (E := E) (S := S) (o := o)).eq_iff.symm
  have vr (z : J) (w : S) : readVar I s h z w →
      readVar D s.val h.val (↑ₙ z) w.val :=
    fun k => (varIff d C A s h z _).mpr ⟨w,rfl,k⟩
  unfold Branch
  refine or_congr ?_ (or_congr (and_congr (tag _) ?_)
    (or_congr (and_congr (tag _) ?_) (and_congr (tag _) ?_)))
  · constructor
    · rintro ⟨v,w,hv,hw,k⟩
      exact ⟨v.val,w.val,vr x v hv,vr y w hw,k.imp
        (fun l => ⟨(tag _).mp l.1,congrArg Subtype.val l.2⟩)
        (fun l => ⟨(tag _).mp l.1,(valueIff d _ _ _).mp l.2⟩)⟩
    · rintro ⟨v,w,hv,hw,k⟩
      obtain ⟨i,rfl,hi⟩ := (varIff d C A s h x v).mp hv
      obtain ⟨j,rfl,hj⟩ := (varIff d C A s h y w).mp hw
      exact ⟨i,j,hi,hj,k.imp (fun l => ⟨(tag _).mpr l.1,Subtype.ext l.2⟩)
        (fun l => ⟨(tag _).mpr l.1,(valueIff d _ _ _).mpr l.2⟩)⟩
  · constructor
    · rintro ⟨v,hv,k⟩
      exact ⟨v.val,hv,vr x v k⟩
    · rintro ⟨v,hv,k⟩
      obtain ⟨i,rfl,hi⟩ := (varIff d C A s h x v).mp k
      exact ⟨i,hv,hi⟩
  · exact imp_congr (holdsIff d _ _ _ _) (holdsIff d _ _ _ _)
  · constructor
    · intro k v hv
      obtain ⟨g,hg,l⟩ := k ⟨v,d _ _ hv m.property⟩ hv
      exact ⟨g.val,appendUp C.H d pairing hg,(holdsIff d _ _ _ _).mp l⟩
    · intro k v hv
      obtain ⟨g,hg,l⟩ := k v.val hv
      let w : S := ⟨g,heldMem d (r := r) l⟩
      refine ⟨w,?_,(holdsIff d _ _ _ _).mpr l⟩
      exact fun z => (hg z.val).trans (or_congr Iff.rfl ⟨pairDown d,pairUp d⟩)

include d C A pairing in
theorem stepIff (m e a r s h : S) (n c : J) :
    Step I m e a r n c s h ↔
      Step D m.val e.val a.val r.val (↑ₙ n) (↑ₙ c) s.val h.val := by
  have node (t x y : J) : I.ops.mkNode t x y = c ↔ D.ops.mkNode (↑ₙ t) (↑ₙ x) (↑ₙ y) = ↑ₙ c := by
    rw [← (numInj (E := E) (S := S) (o := o)).eq_iff,Ops.mkNode,succLift d C A,pairLift A,pairLift A]
    rfl
  constructor
  · rintro ⟨t,x,y,hc,k⟩
    exact ⟨_,_,_,(node t x y).mp hc,(branchIff d C A pairing _ _ _ _ _ _ _ _ _ _).mp k⟩
  · rintro ⟨t,x,y,hc,k⟩
    obtain ⟨i,rfl⟩ := numOnto d t
    obtain ⟨j,rfl⟩ := numOnto d x
    obtain ⟨l,rfl⟩ := numOnto d y
    exact ⟨i,j,l,(node i j l).mpr hc,(branchIff d C A pairing _ _ _ _ _ _ _ _ _ _).mpr k⟩


include d pairing in
omit [Nonempty M] in
theorem pairInside (x y : S) : ∃ p : S, kuratowski E x.val y.val p.val := by
  have two := (pairingSemantics (sub E S)).mp pairing
  obtain ⟨s,hs⟩ := two x x
  obtain ⟨p,hp⟩ := two x y
  obtain ⟨q,hq⟩ := two s p
  exact ⟨q,pairUp d (i := x) (j := y) (z := q) ⟨s,hs,p,hp,hq⟩⟩

include d C A pairing in
/-- Read a single fixed free assignment in the lifted truth table. Only the bound-variable sequence has to be recovered from finite powers. -/
theorem rowsUp (powers : Powers E S o) (hr : Graph I b m e a r)
    (hs : finiteSeq E m.val o.val s.val) (c : N) (v : M) :
    Holds E r.val c.val s.val v ↔ ∃ n : N, D.accepts b n c ∧ finiteSeq E m.val n.val v ∧
      Step D m.val e.val a.val r.val n c s.val v := by
  constructor
  · rintro ⟨k,hk,p,hp,kp⟩
    let l : S := ⟨k,d _ _ hk r.property⟩
    obtain ⟨n,i,hi,_,t,w,⟨q,hq,kq⟩,_,hw,st⟩ := (hr l).mp hk
    have eq : Key E c.val s.val v l.val := ⟨p,hp,kp⟩
    have eq' : Key E (↑ₙ i).val t.val w.val l.val := ⟨q.val,pairUp d hq,pairUp d kq⟩
    obtain ⟨ec,es,ev⟩ := keyInj C eq eq'
    have ec' : c = ↑ₙ i := Subtype.ext ec
    have es' : s = t := Subtype.ext es
    subst c t v
    exact ⟨↑ₙ n,(A.2.2.2.2.1 b n i).mp hi,(finiteIff d _ _ _).mp hw,
      (stepIff d C A pairing _ _ _ _ _ _ _ _).mp st⟩
  · rintro ⟨n,hn,hv,st⟩
    obtain ⟨i,rfl⟩ := numOnto d c
    obtain ⟨j,rfl⟩ := numOnto d n
    obtain ⟨p,_,hp⟩ := powers m j.val j.property
    let w : S := ⟨v,d _ _ ((hp v).mpr hv) p.property⟩
    obtain ⟨q,hq⟩ := pairInside d pairing s w
    obtain ⟨l,hl⟩ := pairInside d pairing i.val q
    refine ⟨l.val,(hr l).mpr ?_,q.val,hq,hl⟩
    exact ⟨j,i,(A.2.2.2.2.1 b j i).mpr hn,trivial,s,w,⟨q,pairDown d hq,pairDown d hl⟩,
      (finiteIff d _ _ _).mpr hs,(finiteIff d _ _ _).mpr hv,
      (stepIff d C A pairing _ _ _ _ _ _ _ _).mpr st⟩

include d C A pairing in
/-- Internal induction on depth, with the two truth tables and a common assignment as set parameters. -/
theorem compareGraph (powers : Powers E S o) (hr : Graph I b m e a r)
    {u : M} (hu : Graph D b m.val e.val a.val u) (hs : finiteSeq E m.val o.val s.val)
    (c : N) (v : M) : Holds E r.val c.val s.val v ↔ Holds E u c.val s.val v := by
  have h (j : N) : SameBelow D j r.val u s.val s.val := by
    refine indN (base C) (fun i => SameBelow D i r.val u s.val s.val)
      (sameForm P (some 0) (some 1) (some 2) (some 3) (some 4) (some 5) v0)
      ![o.val,D.ops.zero.val,r.val,u,s.val,s.val] ?_ ?_ ?_ j
    · exact fun i => sameSpec C _ _ _ _ _ _ _ _ i rfl rfl rfl
    · exact fun _ hx => (C.Lw.empty _ hx).elim
    · intro i ih x hx g w
      rw [rowsUp d C A pairing powers hr hs,readRows C (F := fun _ => True) hu,
        and_iff_right trivial,and_iff_right hs]
      refine exists_congr fun n => and_congr_right' (and_congr_right' (stepCongr C g ?_))
      intro y hy
      rcases ((base C).ltS _ _).mp hx with l|l
      · exact ih y (transLT C hy l)
      · rw [show depth D x = i from l] at hy
        exact ih y hy
  exact h (D.ops.succ (depth D c)) c ((base C).self _) (reflAgree D c s.val) v


include d in
omit [Nonempty M] [Nonempty S] in
theorem restrictionUp {i q : S} (h : isRestriction (sub E S) s i q) :
    isRestriction E s.val i.val q.val := by
  intro z
  constructor
  · intro hz
    obtain ⟨k,x,hx,y,l⟩ := (h ⟨z,d _ _ hz q.property⟩).mp hz
    exact ⟨k,x.val,hx,y.val,pairUp d l⟩
  · rintro ⟨hz,x,hx,y,l⟩
    have sz := d _ _ hz s.property
    obtain ⟨sx,sy⟩ := components d sz l
    exact (h ⟨z,sz⟩).mpr ⟨hz,⟨x,sx⟩,hx,⟨y,sy⟩,pairDown d l⟩

include d in
omit [Nonempty M] [Nonempty S] in
theorem structureDown (h : StructureOK E b m.val e.val a.val) :
    StructureOK (sub E S) b m e a := by
  refine ⟨fun k => h.1 (voidUp d k),?_,fun k => (inclIff d a m).mpr (h.2.2 k)⟩
  intro z hz
  obtain ⟨x,hx,y,hy,l⟩ := h.2.1 z.val hz
  exact ⟨⟨x,d _ _ hx m.property⟩,hx,⟨y,d _ _ hy m.property⟩,hy,pairDown d l⟩

def Tables {o : M} (D : Machine E o) (P : Programs) :=
  ∀ b m e a, StructureOK E b m e a →
    (∃! r, Graph D b m e a r) ∧
    (∀ r, Graph D b m e a r → ∀ c s,
      TrueAt E P b m e a c s ↔ Holds E r c s D.ops.zero.val) ∧
    ∀ c, D.accepts b D.ops.zero c → ∀ q, finiteSeq E m (width D c).val q →
      ∃ s, finiteSeq E m o s ∧ isRestriction E s (width D c).val q

include d C A pairing in
theorem truthUp (powers : Powers E S o) (tables : Tables I P)
    (hm : StructureOK E b m.val e.val a.val) (c : J) (hs : finiteSeq E m.val o.val s.val) :
    TrueAt (sub E S) P b m e a c.val s ↔ TrueAt E P b m.val e.val a.val (↑ₙ c).val s.val := by
  have t := tables b m e a (structureDown d hm)
  obtain ⟨r,hr⟩ := t.1.exists
  obtain ⟨u,hu,_⟩ := graphExists C b m.val e.val a.val
  rw [t.2.1 r hr,holdsIff d, trueSpec C hm hu]
  have z : I.ops.zero.val.val = D.ops.zero.val :=
    congrArg (fun x : N => x.val) (zeroLift d C A)
  rw [z]
  exact compareGraph d C A pairing powers hr hu hs (↑ₙ c) D.ops.zero.val

include d C A pairing in
theorem evaluationOfTables (powers : Powers E S o) (tables : Tables I P) :
    Evaluation E S P D I := by
  intro b m e a hm
  have t := tables b m e a (structureDown d hm)
  refine ⟨t.1,t.2.1,?_⟩
  intro c hc q hq
  have eq : (width I c).val.val = (width D (↑ₙ c)).val :=
    congrArg (fun x : N => x.val) (widthLift d C A c)
  have l := t.2.2 c hc q ((finiteIff d _ _ _).mpr (by rwa [eq]))
  have aux (s : S) (hs : finiteSeq (sub E S) m o s) (hr : isRestriction (sub E S) s (width I c).val q) :
      OnTuple D P b m.val e.val a.val (↑ₙ c) q.val ↔ TrueAt (sub E S) P b m e a c.val s := by
    have k := restrictionUp d hr
    rw [eq] at k
    have fs := (finiteIff d _ _ _).mp hs
    exact (tupleSpec C hm _ fs k).trans (truthUp d C A pairing powers tables hm c fs).symm
  refine ⟨l,?_,?_⟩
  · rintro ⟨s,hs,hr,h⟩
    exact (aux s hs hr).mpr h
  · obtain ⟨s,hs,hr⟩ := l
    exact fun k => ⟨s,hs,hr,(aux s hs hr).mp k⟩

end Evaluation


section Weak
variable {o : M} {D : Machine E o}
local notation "N" => Num E o
local notation "Z" => D.ops.zero
local notation "u3" x:max => some (some (some (x)))
local notation "u4" x:max => some (some (some (some (x))))
local notation "u5" x:max => some (some (some (some (some (x)))))
local notation "u6" x:max => some (some (some (some (some (some (x))))))

structure Weak (D : Machine E o) (P : Programs) : Prop where
  ext : ∀ a b, (∀ x, E x a ↔ E x b) → a = b
  law : D.Laws
  rep : D.represents P

variable (W : Weak D P)
include W

theorem nextWeak (i j : N) : nextSet E i.val j.val ↔ j = D.ops.succ i :=
  ⟨fun h => Subtype.ext (W.ext _ _ fun t => (h t).trans (W.law.next i t).symm),
    by rintro rfl; exact W.law.next i⟩

theorem numWeak (v : α → M) (n : ℕ) (x : α) :
    satisfies E (numeral n x) v ↔ v x = (D.ops.num n).val := by
  induction n generalizing α with
  | zero =>
    rw [numeral,sat_empty]
    exact ⟨fun h => W.ext _ _ (fun t => iff_of_false (h t) (W.law.empty t)),
      fun h => h.symm ▸ W.law.empty⟩
  | succ n ih =>
    simp only [numeral,sat_ex,sat_inf,ih,Compiler.sat_succ,Option.elim,exists_eq_left]
    exact ⟨fun h => W.ext _ _ (fun t => (h t).trans (W.law.next (D.ops.num n) t).symm),
      fun h => h.symm ▸ W.law.next _⟩

theorem lookupWeak (v : α → M) (w z s h x a : α) (i : N)
    (hw : v w = o) (hz : v z = D.ops.zero.val) (hx : v x = i.val) :
    satisfies E (lookupVar P w z s h x a) v ↔ readVar D (v s) (v h) i (v a) := by
  have R := W.rep
  unfold Machine.represents at R
  simp only [lookupVar,sat_bex,sat_or,sat_inf,paired,show @Truth.operation = @call from rfl,
    call_clause,sat_eval,Compiler.sat_succ,Option.elim,hw,hz,hx,subEx (E := E) (o := o),R,
    Machine.exec,nextWeak W,Subtype.val_inj,and_assoc,exists_eq_left,readVar]
  simp only [eq_comm]

theorem branchWeak (v : α → M) (w z m e a r n s h t x y : α) (j k i l : N)
    (hw : v w = o) (hz : v z = D.ops.zero.val) (hn : v n = j.val)
    (ht : v t = k.val) (hx : v x = i.val) (hy : v y = l.val) :
    satisfies E (branchForm P w z m e a r n s h t x y) v ↔
    Branch D (v m) (v e) (v a) (v r) j (v s) (v h) k i l := by
  have lu {β : Type} (u : β → M) (d z' s' h' x' a' : β)
      (hd : u d = o) (hz' : u z' = D.ops.zero.val) (hx' : u x' = i.val) :=
    lookupWeak W u d z' s' h' x' a' i hd hz' hx'
  have lv {β : Type} (u : β → M) (d z' s' h' x' a' : β)
      (hd : u d = o) (hz' : u z' = D.ops.zero.val) (hx' : u x' = l.val) :=
    lookupWeak W u d z' s' h' x' a' l hd hz' hx'
  simp (disch := simp only [Option.elim,hw,hz,hx,hy]) only [branchForm,binaryAtom,
    universalRow,appendForm,ball,sat_all,sat_iff,sat_ex,sat_or,sat_inf,sat_imp,sat_bex,
    sat_eq,sat_pair,sat_eval,satHolds,memClause,numWeak W,lu,lv,Option.elim,hn,ht,hx,hy,
    Subtype.val_inj,and_assoc,or_assoc,Branch,appended]

omit W in
def nodeForm (P : Programs) (w t x y c : α) :=
  bex w (paired P (u1 w) (u1 x) (u1 y) v0 ⊓
    bex (u1 w) (paired P (u2 w) (u2 t) v1 v0 ⊓ successor v0 (u2 c)))

theorem nodeReal (v : α → M) (w t x y c : α) (k i l j : N)
    (hw : v w = o) (ht : v t = k.val) (hx : v x = i.val) (hy : v y = l.val) (hc : v c = j.val) :
    satisfies E (nodeForm P w t x y c) v ↔ D.ops.mkNode k i l = j := by
  have R := W.rep
  unfold Machine.represents at R
  simp only [nodeForm,sat_bex,sat_inf,paired,show @Truth.operation = @call from rfl,
    call_clause,Compiler.sat_succ,Option.elim,hw,ht,hx,hy,hc,subEx (E := E) (o := o),
    R,Machine.exec,Subtype.val_inj,nextWeak W,exists_eq_left]
  exact eq_comm

omit W in
def truthStep (P : Programs) (w z m e a r n c s h : α) :=
  bex w (bex (u1 w) (bex (u2 w) (nodeForm P (u3 w) v2 v1 v0 (u3 c) ⊓
    branchForm P (u3 w) (u3 z) (u3 m) (u3 e) (u3 a) (u3 r) (u3 n) (u3 s) (u3 h) v2 v1 v0)))

theorem truthStepReal (v : α → M) (w z m e a r n c s h : α) (i j : N)
    (hw : v w = o) (hz : v z = D.ops.zero.val) (hn : v n = i.val) (hc : v c = j.val) :
    satisfies E (truthStep P w z m e a r n c s h) v ↔
      Step D (v m) (v e) (v a) (v r) i j (v s) (v h) := by
  simp only [truthStep,sat_bex,Option.elim,hw,subEx (E := E) (o := o),sat_inf,Truth.Step]
  refine exists_congr fun t => exists_congr fun x => exists_congr fun y => and_congr ?_ ?_
  · exact nodeReal W _ _ _ _ _ _ t x y j hw rfl rfl rfl hc
  · exact branchWeak W _ _ _ _ _ _ _ _ _ _ _ _ _ i t x y hw hz hn rfl rfl rfl


def fullForm (P : Programs) (b : Bool) (w z m e a r : α) :=
  exactSet (bex (u1 w) (bex (u2 w) (acceptForm P b (u3 w) (u3 z) v1 v0 ⊓
    exist (exist (key v2 v1 v0 v4 ⊓ seqForm (u5 m) (u5 w) v1 ⊓ seqForm (u5 m) v3 v0 ⊓
      truthStep P (u5 w) (u5 z) (u5 m) (u5 e) (u5 a) (u5 r) v3 v2 v1 v0))))) r

theorem fullReal (b : Bool) (v : α → M) (w z m e a r : α)
    (hw : v w = o) (hz : v z = D.ops.zero.val) :
    satisfies E (fullForm P b w z m e a r) v ↔ Graph D b (v m) (v e) (v a) (v r) := by
  simp only [fullForm,exactSpec,sat_bex,Option.elim,hw,subEx (E := E) (o := o),sat_inf,
    sat_ex,satKey,seqSpec,Graph,Rows,and_assoc,true_and]
  refine forall_congr' fun k => iff_congr Iff.rfl (exists_congr fun n =>
    exists_congr fun c => and_congr (accepts_clause W.rep b _ _ _ _ _ n c hw hz rfl rfl)
      (exists_congr fun s => exists_congr fun h => and_congr_right'
        (and_congr_right' (and_congr_right' ?_))))
  exact truthStepReal W _ _ _ _ _ _ _ _ _ _ _ n c hw hz rfl rfl

def satForm (P : Programs) (b : Bool) (m e a c s : α) :=
  Formula.relabel ![m,e,a,c,s] (satisfaction P b 0 1 2 3 4)

omit W in
theorem satReal (b : Bool) (v : α → M) (m e a c s : α) :
    satisfies E (satForm P b m e a c s) v ↔ TrueAt E P b (v m) (v e) (v a) (v c) (v s) := by
  let _ := interpret E
  unfold satForm TrueAt satisfies
  rw [Formula.realize_relabel]
  have h : v ∘ ![m,e,a,c,s] = ![v m,v e,v a,v c,v s] := by funext j; fin_cases j <;> rfl
  rw [h]

def tableLaws (P : Programs) (b : Bool) (w z m e a : α) :=
  exist (fullForm P b (u1 w) (u1 z) (u1 m) (u1 e) (u1 a) v0 ⊓
    univ ((fullForm P b (u2 w) (u2 z) (u2 m) (u2 e) (u2 a) v0).imp (eq v0 v1))) ⊓
  univ ((fullForm P b (u1 w) (u1 z) (u1 m) (u1 e) (u1 a) v0).imp
    (univ (univ ((satForm P b (u3 m) (u3 e) (u3 a) v1 v0).iff (holds v2 v1 v0 (u3 z)))))) ⊓
  ball w (univ ((seqForm (u2 m) v1 v0).imp
    (exist (seqForm (u3 m) (u3 w) v0 ⊓ restriction v0 v2 v1))))

def tableProperty (D : Machine E o) (P : Programs) (b : Bool) (m e a : M) :=
  ((∃! r, Graph D b m e a r) ∧
    ∀ r, Graph D b m e a r → ∀ c s, TrueAt E P b m e a c s ↔ Holds E r c s D.ops.zero.val) ∧
  ∀ n, E n o → ∀ q, finiteSeq E m n q → ∃ s, finiteSeq E m o s ∧ isRestriction E s n q

open private realRestr from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
omit W in
theorem restrReal (v : α → M) (s n q : α) :
    satisfies E (restriction s n q) v ↔ isRestriction E (v s) (v n) (v q) := realRestr s n q v

theorem tableLawsReal (b : Bool) (v : α → M) (w z m e a : α)
    (hw : v w = o) (hz : v z = D.ops.zero.val) :
    satisfies E (tableLaws P b w z m e a) v ↔ tableProperty D P b (v m) (v e) (v a) := by
  simp (disch := simp only [Option.elim,hw,hz]) only [tableLaws,sat_inf,sat_ex,sat_all,
    sat_imp,sat_eq,fullReal W,sat_iff,satReal,satHolds,ball,memClause,seqSpec,restrReal,
    Option.elim,hw,hz,tableProperty,ExistsUnique]

def tableSupply (P : Programs) (b : Bool) : L.Sentence :=
  univ ((omegaForm v0).imp (bex v0 (empty v0 ⊓ univ (univ (univ
    ((structureForm b v2 v1 v0).imp (tableLaws P b v4 v3 v2 v1 v0)))))))

theorem tableSupplyReal (ho : leastInductive E o) (b : Bool) :
    satisfies E (tableSupply P b) default ↔
      ∀ m e a, StructureOK E b m e a → tableProperty D P b m e a := by
  have eqo (w : M) : leastInductive E w ↔ w = o :=
    ⟨fun h => W.ext _ _ fun x => ⟨h.2 _ ho.1 x,ho.2 _ h.1 x⟩,by rintro rfl; exact ho⟩
  have eqz (z : M) : voidSet E z ↔ z = D.ops.zero.val :=
    ⟨fun h => W.ext _ _ fun x => iff_of_false (h x) (W.law.empty x),by rintro rfl; exact W.law.empty⟩
  have ez (Q : M → Prop) : (∃ z, E z o ∧ z = D.ops.zero.val ∧ Q z) ↔ Q D.ops.zero.val :=
    ⟨by rintro ⟨z,_,rfl,k⟩; exact k,fun h => ⟨_,D.ops.zero.property,rfl,h⟩⟩
  simp only [tableSupply,sat_all,sat_imp,omegaReal,sat_bex,sat_inf,sat_empty,Option.elim,
    eqo,eqz,forall_eq,ez,structSpec]
  refine forall_congr' fun m => forall_congr' fun e => forall_congr' fun a => imp_congr_right fun _ => ?_
  exact tableLawsReal W b _ _ _ _ _ _ rfl rfl


theorem tablesOfSupply (ho : leastInductive E o)
    (h : ∀ b, satisfies E (tableSupply P b) default) : Tables D P := by
  intro b m e a k
  have q := (tableSupplyReal W ho b).mp (h b) m e a k
  exact ⟨q.1.1,q.1.2,fun c _ => q.2 _ (width D c).property⟩

omit W in
theorem weakZF (C : Context D P) : Weak D P :=
  ⟨fun _ _ => extSet C.H,C.Lw,C.R⟩

omit W in
theorem tablesZF (H : modelsZF E) (b : Bool) :
    satisfies E (tableSupply canonical b) default := by
  obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists E H
  obtain ⟨D,l,r,_⟩ := canonicalWorks H ho
  have C : Context D canonical := ⟨H,ho,l,r⟩
  apply (tableSupplyReal (weakZF C) ho b).mpr
  intro m e a k
  exact ⟨⟨graphExists C b m e a,fun _ hr => trueSpec C k hr⟩,
    fun n hn q hq => padTuple C k.1 ⟨n,hn⟩ q hq⟩
end Weak

theorem weakInside (H : modelsZF E) (d : Down E S) {o : S}
    {I : Machine (sub E S) o} {D : Machine E o.val} (A : Syntax E S P D I) :
    Weak I P := by
  refine ⟨?_,A.1,A.2.1⟩
  intro a b k
  exact Subtype.ext (extSet H fun x =>
    ⟨fun hx => (k ⟨x,d _ _ hx a.property⟩).mp hx,fun hx => (k ⟨x,d _ _ hx b.property⟩).mpr hx⟩)

def resources : L.Sentence :=
  ((pairingAx ⊓ supply) ⊓ tableSupply canonical false) ⊓ tableSupply canonical true

theorem resourcesZF (H : modelsZF E) : satisfies E resources default := by
  simp only [resources,sat_inf]
  exact ⟨⟨⟨H _ (by simp [memZF]),supplyZF H⟩,tablesZF H false⟩,tablesZF H true⟩

section Sections
open private Pad SyntaxOK Section Collected Edges SliceFor stepClause edgesSpec singleSpec
  from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Hierarchy
variable {o : M} {D : Machine E o} {m t x : M}
local notation "N" => Num E o
local notation "u3" x:max => some (some (some (x)))
local notation "u4" x:max => some (some (some (some (x))))
local notation "u5" x:max => some (some (some (some (some (x)))))
local notation "u6" x:max => some (some (some (some (some (some (x))))))
local notation "v5" => some (some (some (some (some none))))

def feed (E : M → M → Prop) (k t x i y : M) :=
  (E i k ∧ graphValue E t i y) ∨ (¬ E i k ∧ y = x)

theorem padExists (C : Context D P) (k : N) (ht : finiteSeq E m k.val t) (hx : E x m) :
    ∃ s, Pad E o D.ops.zero.val m k.val t x s := by
  let p : Form (Option (Option (Fin 5))) :=
    (eq v1 (u2 0) ⊓ eq v0 (u2 1)) ⊔
      bex (u2 2) (successor v0 v2 ⊓
        ((mem v0 (u3 3) ⊓ eval (u3 4) v0 v1) ⊔ ((mem v0 (u3 3)).not ⊓ eq v1 (u3 1))))
  let v := ![D.ops.zero.val,x,o,k.val,t]
  have spec (i : N) (y : M) : instanceRel E p v i.val y ↔
      (i = D.ops.zero ∧ y = x) ∨ ∃ j : N, i = D.ops.succ j ∧ feed E k.val t x j.val y := by
    simp only [instanceRel,p,sat_or,sat_inf,sat_eq,sat_bex,sat_not,sat_eval,memClause,
      Compiler.sat_succ,Option.elim,show v 0 = D.ops.zero.val from rfl,show v 1 = x from rfl,
      show v 2 = o from rfl,show v 3 = k.val from rfl,show v 4 = t from rfl,
      subEx (E := E) (o := o),nextSpec C,Subtype.val_inj,feed]
  have first (y : M) : instanceRel E p v D.ops.zero.val y ↔ y = x := by
    rw [spec D.ops.zero]
    exact ⟨fun h => (h.resolve_right (fun ⟨j,l,_⟩ => (base C).nz j l.symm)).2,fun h => .inl ⟨rfl,h⟩⟩
  have next (i : N) (y : M) : instanceRel E p v (D.ops.succ i).val y ↔ feed E k.val t x i.val y := by
    rw [spec (D.ops.succ i)]
    constructor
    · intro h
      obtain ⟨j,l,g⟩ := h.resolve_left (fun h => (base C).nz i h.1)
      exact (base C).inj l ▸ g
    · exact fun h => .inr ⟨i,rfl,h⟩
  have total (i : M) (hi : E i o) : ∃! y, instanceRel E p v i y := by
    change ∃! y, instanceRel E p v (⟨i,hi⟩ : N).val y
    generalize (⟨i,hi⟩ : N) = n
    rcases (base C).casesN n with h|⟨j,h⟩
    · rw [show n = D.ops.zero from h]
      simp [first]
    · rw [show n = D.ops.succ j from h]
      by_cases hj : E j.val k.val
      · simpa only [next,feed,hj,true_and,not_true_eq_false,false_and,or_false] using ht.1.1.2 _ hj
      · simp [next,feed,hj]
  obtain ⟨s,⟨g,hs⟩,_⟩ := exactGraph E C.H p v o total
  refine ⟨s,⟨⟨g,?_⟩,(hs _ _).mpr ⟨D.ops.zero.property,(first x).mpr rfl⟩⟩,?_⟩
  · intro i y h
    obtain ⟨hi,q⟩ := (hs i y).mp h
    rcases (spec ⟨i,hi⟩ y).mp q with ⟨_,rfl⟩|⟨j,_,⟨_,l⟩|⟨_,rfl⟩⟩
    · exact hx
    · exact ht.2 _ _ l
    · exact hx
  · intro i hi
    let j : N := ⟨i,hi⟩
    have get (y) (l : feed E k.val t x i y) :=
      (hs _ y).mpr ⟨(D.ops.succ j).property,(next j y).mpr l⟩
    refine ⟨_,(D.ops.succ j).property,C.Lw.next j,?_⟩
    by_cases l : E i k.val
    · obtain ⟨y,hy,_⟩ := ht.1.1.2 _ l
      exact .inl ⟨l,y,ht.2 _ _ hy,hy,get y (.inl ⟨l,hy⟩)⟩
    · exact .inr ⟨l,get x (.inr ⟨l,rfl⟩)⟩


def padForm (o z m k t x s : α) :=
  seqForm m o s ⊓ eval s z x ⊓
  ball o (bex (u1 o) (successor v1 v0 ⊓
    ((mem v1 (u2 k) ⊓ bex (u2 m) (eval (u3 t) v2 v0 ⊓ eval (u3 s) v1 v0)) ⊔
     ((mem v1 (u2 k)).not ⊓ eval (u2 s) v0 (u2 x)))))

theorem padReal (v : α → M) (w z l k t x s : α) :
    satisfies E (padForm w z l k t x s) v ↔ Pad E (v w) (v z) (v l) (v k) (v t) (v x) (v s) := by
  simp only [padForm,sat_inf,seqSpec,sat_eval,ball,sat_all,sat_imp,sat_bex,
    Compiler.sat_succ,sat_or,sat_not,memClause,Option.elim,Pad]

def padSupply : L.Sentence :=
  univ ((omegaForm v0).imp (univ ((empty v0).imp
    (univ (ball v2 (univ ((seqForm v2 v1 v0).imp
      (ball v2 (exist (padForm (u6 none) v5 v4 v3 v2 v1 v0))))))))))

def Padding (R : M → M → Prop) (o z : M) :=
  ∀ m k, R k o → ∀ t, finiteSeq R m k t → ∀ x, R x m → ∃ s, Pad R o z m k t x s

theorem padSupplyReal : satisfies E padSupply default ↔
    ∀ o, leastInductive E o → ∀ z, voidSet E z → Padding E o z := by
  simp only [padSupply,sat_all,sat_imp,omegaReal,sat_empty,ball,memClause,seqSpec,
    sat_ex,padReal,Option.elim,Padding]

theorem padZF (H : modelsZF E) : satisfies E padSupply default := by
  apply padSupplyReal.mpr
  intro o ho z hz m k hk t ht x hx
  obtain ⟨D,l,r,_⟩ := canonicalWorks H ho
  rw [show z = D.ops.zero.val from extSet H fun i => iff_of_false (hz i) (l.empty i)]
  exact padExists (D := D) (P := canonical) ⟨H,ho,l,r⟩ ⟨k,hk⟩ ht hx

def picked (P : Programs) (b : Bool) (w z m e r k c t x : α) :=
  exist (padForm (u1 w) (u1 z) (u1 m) (u1 k) (u1 t) (u1 x) v0 ⊓
    satForm P b (u1 m) (u1 e) (u1 r) (u1 c) v0)

def Pick (R : M → M → Prop) (P : Programs) (b : Bool) (o z m e r k c t x : M) :=
  ∃ s, Pad R o z m k t x s ∧ TrueAt R P b m e r c s

theorem pickedReal (b : Bool) (v : α → M) (w z m e r k c t x : α) :
    satisfies E (picked P b w z m e r k c t x) v ↔
      Pick E P b (v w) (v z) (v m) (v e) (v r) (v k) (v c) (v t) (v x) := by
  simp only [picked,sat_ex,sat_inf,padReal,satReal,Option.elim,Pick]

def pickPred (P : Programs) (b : Bool) : Form (Option (Fin 8)) :=
  picked P b (some 0) (some 1) (some 2) (some 3) (some 4) (some 5) (some 6) (some 7) none

theorem pickSep (b : Bool) (h : satisfies E (separation (pickPred P b)) default)
    (o z m e r k c t : M) :
    ∃ y, ∀ x, E x y ↔ E x m ∧ Pick E P b o z m e r k c t x := by
  obtain ⟨y,hy⟩ := (separationSemantics E (pickPred P b)).mp h m ![o,z,m,e,r,k,c,t]
  exact ⟨y,fun x => (hy x).trans (and_congr_right'
    (pickedReal b (fun i : Option (Fin 8) => i.elim x ![o,z,m,e,r,k,c,t])
      (some 0) (some 1) (some 2) (some 3) (some 4) (some 5) (some 6) (some 7) none))⟩


def normalSection (P : Programs) (b : Bool) (w z m e r y : α) :=
  bex w (bex (u1 w) (sectionSyntax P b (u2 w) (u2 z) v1 v0 ⊓
    exist (seqForm (u3 m) v2 v0 ⊓ exactSet (mem v0 (u4 m) ⊓
      picked P b (u4 w) (u4 z) (u4 m) (u4 e) (u4 r) v3 v2 v1 v0) (u3 y))))

theorem syntaxWeak (W : Weak D P) (b : Bool) (v : α → M) (w z i j : α) (k c : N)
    (hw : v w = o) (hz : v z = D.ops.zero.val) (hi : v i = k.val) (hj : v j = c.val) :
    satisfies E (sectionSyntax P b w z i j) v ↔ SyntaxOK D b k c := by
  have hv : satisfies E (validAt P b w z z j) v ↔ D.accepts b D.ops.zero c :=
    accepts_clause W.rep b v w z z j D.ops.zero c hw hz hz hj
  have R := W.rep (.test .width) D.ops.zero D.ops.zero c
  simp only [sectionSyntax,sat_inf,memClause,hv,sat_bex,Compiler.sat_succ,sat_not,
    test,show @Truth.operation = @call from rfl,call_clause,Option.elim,hw,hz,hi,hj,
    k.property,c.property,true_and,subEx (E := E) (o := o),nextWeak W,R,Machine.exec,
    Subtype.val_inj,exists_eq_left,SyntaxOK,Truth.width]

theorem normalSectionReal (W : Weak D P) (b : Bool) (v : α → M) (w z m e r y : α)
    (hw : v w = o) (hz : v z = D.ops.zero.val) :
    satisfies E (normalSection P b w z m e r y) v ↔ Section D P b (v m) (v e) (v r) (v y) := by
  simp only [normalSection,sat_bex,Option.elim,hw,subEx (E := E) (o := o),sat_inf,
    sat_ex,seqSpec,exactSpec,memClause,pickedReal,hz,Section,Pick]
  refine exists_congr fun k => exists_congr fun c => and_congr_left' ?_
  exact syntaxWeak W b _ _ _ _ _ k c hw hz rfl rfl

def normalOp (P : Programs) (b : Bool) (w z a m y : α) :=
  (empty m ⊓ unordered m m y) ⊔
    ((empty m).not ⊓ exist ((if b then slice (u1 a) (u1 m) v0 else eq v0 (u1 m)) ⊓
      exist (membershipEdges (u2 m) v0 ⊓
        exactSet (normalSection P b (u3 w) (u3 z) (u3 m) v1 v2 v0) (u2 y))))

def Normal (D : Machine E o) (P : Programs) (b : Bool) (a m y : M) :=
  (voidSet E m ∧ ∀ t, E t y ↔ t = m) ∨
  (¬ voidSet E m ∧ ∃ r, SliceFor E b a m r ∧ Collected D P b m r y)

theorem normalReal (W : Weak D P) (b : Bool) (v : α → M) (w z a m y : α)
    (hw : v w = o) (hz : v z = D.ops.zero.val) :
    satisfies E (normalOp P b w z a m y) v ↔ Normal D P b (v a) (v m) (v y) := by
  cases b <;> simp (disch := simp only [Option.elim,hw,hz]) only [normalOp,sat_or,sat_inf,
    sat_empty,singleSpec,sat_not,sat_ex,slice,exactSpec,memClause,sat_eq,edgesSpec,Option.elim,
    normalSectionReal W,Normal,SliceFor,Collected,Bool.false_eq_true,ite_false,ite_true]

def normalSupply (P : Programs) (b : Bool) : L.Sentence :=
  univ ((omegaForm v0).imp (univ ((empty v0).imp (univ (univ (univ
    ((opForm P b v2 v1 v0).imp (normalOp P b v4 v3 v2 v1 v0))))))))
structure Sent (E : M → M → Prop) (p : L.Sentence) : Prop where
  holds : satisfies E p default

theorem sentIff (p : L.Sentence) : Sent E p ↔ satisfies E p default := ⟨Sent.holds, fun h => ⟨h⟩⟩

theorem normalSupplyReal (W : Weak D P) (ho : leastInductive E o) (b : Bool) :
    Sent E (normalSupply P b) ↔
    ∀ a m y, Constructible.operation E P b a m y → Normal D P b a m y := by
  have eqo (w : M) : leastInductive E w ↔ w = o :=
    ⟨fun h => W.ext _ _ fun x => ⟨h.2 _ ho.1 x,ho.2 _ h.1 x⟩,by rintro rfl; exact ho⟩
  have eqz (z : M) : voidSet E z ↔ z = D.ops.zero.val :=
    ⟨fun h => W.ext _ _ fun x => iff_of_false (h x) (W.law.empty x),by rintro rfl; exact W.law.empty⟩
  simp only [sentIff,normalSupply,sat_all,sat_imp,omegaReal,sat_empty,eqo,eqz,Option.elim,forall_eq,opReal]
  refine forall_congr' fun a => forall_congr' fun m => forall_congr' fun y =>
    imp_congr_right fun _ => ?_
  exact normalReal W b _ _ _ _ _ _ rfl rfl

theorem opNormal (C : Context D P) (b : Bool) (a m y : M) :
    Constructible.operation E P b a m y ↔ Normal D P b a m y :=
  stepClause C b ![a,m,y] 0 1 2

theorem normalContext (C : Context D P) (b : Bool) : Sent E (normalSupply P b) :=
  (normalSupplyReal (weakZF C) C.ho b).mpr fun a m y => (opNormal C b a m y).mp

theorem normalZF (H : modelsZF E) (b : Bool) : Sent E (normalSupply canonical b) := by
  obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists E H
  obtain ⟨D,l,r,_⟩ := canonicalWorks H ho
  have C : Context D canonical := ⟨H,ho,l,r⟩
  exact normalContext C b
end Sections


section Operations
open private nextEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private Pad SyntaxOK Section Collected Edges SliceFor stepClause edgesSpec singleSpec from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Hierarchy
variable {o m e r a y k c t x s : S} {b : Bool} {I : Machine (sub E S) o} {D : Machine E o.val}
local notation "N" => Num E o.val
local notation "J" => Num (sub E S) o
local notation "↑ₙ" x:max => liftNum E S (x)
variable (d : Down E S) (C : Context D P) (A : Syntax E S P D I)

include d C A in
theorem padUp (h : Pad (sub E S) o I.ops.zero.val m k t x s) :
    Pad E o.val D.ops.zero.val m.val k.val t.val x.val s.val := by
  have z : I.ops.zero.val.val = D.ops.zero.val :=
    congrArg (fun i : N => i.val) (zeroLift d C A)
  rw [← z]
  refine ⟨⟨(finiteIff d _ _ _).mp h.1.1,(valueIff d _ _ _).mp h.1.2⟩,?_⟩
  intro i hi
  obtain ⟨j,hj,l,g⟩ := h.2 ⟨i,d _ _ hi o.property⟩ hi
  refine ⟨j.val,hj,nextUp d l,?_⟩
  rcases g with ⟨u,w,hw,tw,sw⟩|⟨u,v⟩
  · exact .inl ⟨u,w.val,hw,(valueIff d _ _ _).mp tw,(valueIff d _ _ _).mp sw⟩
  · exact .inr ⟨u,(valueIff d _ _ _).mp v⟩

include C in
omit [Nonempty S] in
theorem padAgree {m k t x s u : M} (ht : finiteSeq E m k t)
    (hs : Pad E o.val D.ops.zero.val m k t x s) (hu : Pad E o.val D.ops.zero.val m k t x u)
    (c : N) : Agree D c s u := by
  intro i _ _ v
  have common : ∃ w, graphValue E s i.val w ∧ graphValue E u i.val w := by
    rcases (base C).casesN i with l|⟨j,l⟩
    · rw [show i = D.ops.zero from l]
      exact ⟨x,hs.1.2,hu.1.2⟩
    rw [show i = D.ops.succ j from l]
    obtain ⟨p,_,hp,sp⟩ := hs.2 _ j.property
    obtain ⟨q,_,hq,uq⟩ := hu.2 _ j.property
    rw [nextEq C.H hp (C.Lw.next j)] at sp
    rw [nextEq C.H hq (C.Lw.next j)] at uq
    rcases sp with ⟨a,w,_,tw,sw⟩|⟨a,sx⟩
    · obtain ⟨_,z,_,tz,uz⟩ := uq.resolve_right (fun h => h.1 a)
      exact ⟨w,sw,(ht.1.1.2 _ a).unique tz tw ▸ uz⟩
    · exact ⟨x,sx,(uq.resolve_left (fun h => a h.1)).2⟩
  obtain ⟨w,sw,uw⟩ := common
  exact ⟨fun h => ((hs.1.1.1.1.2 _ i.property).unique sw h) ▸ uw,
    fun h => ((hu.1.1.1.1.2 _ i.property).unique uw h) ▸ sw⟩

variable (pairing : satisfies (sub E S) pairingAx default) (powers : Powers E S o)
  (tables : Tables I P) (pads : Padding (sub E S) o I.ops.zero.val)

include d C A pairing powers tables pads in
theorem pickIff (ok : StructureOK E b m.val e.val r.val) (i j : J)
    (ht : finiteSeq (sub E S) m i.val t) (hx : sub E S x m) :
    Pick (sub E S) P b o I.ops.zero.val m e r i.val j.val t x ↔
      Pick E P b o.val D.ops.zero.val m.val e.val r.val i.val.val j.val.val t.val x.val := by
  have tr (s : S) (hs : Pad (sub E S) o I.ops.zero.val m i.val t x s) :=
    truthUp d C A pairing powers tables ok j (padUp d C A hs).1.1
  constructor
  · rintro ⟨s,hs,g⟩
    exact ⟨s.val,padUp d C A hs,(tr s hs).mp g⟩
  · rintro ⟨u,hu,g⟩
    obtain ⟨s,hs⟩ := pads m i.val i.property t ht x hx
    have l := padUp d C A hs
    exact ⟨s,hs,(tr s hs).mpr ((truthCongr C ok hu.1.1 l.1.1
      (padAgree C ((finiteIff d _ _ _).mp ht) hu l (↑ₙ j))).mp g)⟩

include d C A in
theorem sectionSyntaxIff (b : Bool) (i j : J) :
    SyntaxOK I b i j ↔ SyntaxOK D b (↑ₙ i) (↑ₙ j) := by
  have acc := A.2.2.2.2.1 b I.ops.zero j
  rw [zeroLift d C A] at acc
  unfold SyntaxOK
  rw [acc,← succLift d C A,← widthLift d C A]


include d C A pairing powers tables pads in
theorem sectionExact (ok : StructureOK E b m.val e.val r.val) (i j : J)
    (ht : finiteSeq (sub E S) m i.val t)
    (hy : ∀ x, sub E S x y ↔ sub E S x m ∧ Pick (sub E S) P b o I.ops.zero.val m e r i.val j.val t x) :
    ∀ x, E x y.val ↔ E x m.val ∧
      Pick E P b o.val D.ops.zero.val m.val e.val r.val i.val.val j.val.val t.val x := by
  intro x
  constructor
  · intro h
    let u : S := ⟨x,d _ _ h y.property⟩
    obtain ⟨hm,g⟩ := (hy u).mp h
    exact ⟨hm,(pickIff d C A pairing powers tables pads ok i j ht hm).mp g⟩
  · rintro ⟨hm,g⟩
    let u : S := ⟨x,d _ _ hm m.property⟩
    exact (hy u).mpr ⟨hm,(pickIff d C A pairing powers tables pads ok i j ht
      (x := u) hm).mpr g⟩

include d C A pairing powers tables pads in
/-- To recover an ambient section, bring its parameter tuple into the model and separate the section there. -/
theorem collectionUp (ok : StructureOK E b m.val e.val r.val)
    (sep : satisfies (sub E S) (separation (pickPred P b)) default)
    (h : ∀ z, sub E S z y ↔ Section I P b m e r z) :
    ∀ z, E z y.val ↔ Section D P b m.val e.val r.val z := by
  intro z
  constructor
  · intro hz
    let w : S := ⟨z,d _ _ hz y.property⟩
    obtain ⟨i,j,hij,t,ht,g⟩ := (h w).mp hz
    exact ⟨↑ₙ i,↑ₙ j,(sectionSyntaxIff d C A _ _ _).mp hij,t.val,(finiteIff d _ _ _).mp ht,
      sectionExact d C A pairing powers tables pads ok i j ht (y := w) g⟩
  · rintro ⟨i,j,hij,t,ht,g⟩
    obtain ⟨k,rfl⟩ := numOnto d i
    obtain ⟨l,rfl⟩ := numOnto d j
    obtain ⟨p,_,hp⟩ := powers m k.val k.property
    let u : S := ⟨t,d _ _ ((hp t).mpr ht) p.property⟩
    have hu := (finiteIff d m k.val u).mpr ht
    obtain ⟨w,hw⟩ := pickSep b sep o I.ops.zero.val m e r k.val l.val u
    have hw' := sectionExact d C A pairing powers tables pads ok k l hu (y := w) hw
    have eq : z = w.val := extSet C.H fun x => (g x).trans (hw' x).symm
    rw [eq]
    exact (h w).mpr ⟨k,l,(sectionSyntaxIff d C A _ _ _).mpr hij,u,hu,hw⟩

include d C pairing in
theorem edgesUp (he : Edges (sub E S) m e) : Edges E m.val e.val := by
  intro p
  constructor
  · intro hp
    obtain ⟨x,hx,y,hy,h,k⟩ := (he ⟨p,d _ _ hp e.property⟩).mp hp
    exact ⟨x.val,hx,y.val,hy,h,pairUp d k⟩
  · rintro ⟨x,hx,y,hy,h,k⟩
    let i : S := ⟨x,d _ _ hx m.property⟩
    let j : S := ⟨y,d _ _ hy m.property⟩
    obtain ⟨q,hq⟩ := pairInside d pairing i j
    rw [(pairEquality E C.H _ _ _ _ _ _ k hq).mpr ⟨rfl,rfl⟩]
    exact (he q).mpr ⟨i,hx,j,hy,h,pairDown d hq⟩

include d in
omit [Nonempty M] [Nonempty S] in
theorem sliceUp (hr : SliceFor (sub E S) b a m r) : SliceFor E b a.val m.val r.val := by
  cases b
  · exact congrArg Subtype.val (show r = m from hr)
  · intro x
    constructor
    · intro hx
      exact (hr ⟨x,d _ _ hx r.property⟩).mp hx
    · rintro ⟨hx,ha⟩
      exact (hr ⟨x,d _ _ hx m.property⟩).mpr ⟨hx,ha⟩

include d C A pairing powers tables pads in
theorem operationUp (hi : leastInductive (sub E S) o)
    (normal : ∀ b, Sent (sub E S) (normalSupply P b))
    (sep : ∀ b, satisfies (sub E S) (separation (pickPred P b)) default) :
    OpUp E S P := by
  intro b a m y h
  apply (opNormal C b _ _ _).mpr
  rcases (normalSupplyReal (weakInside C.H d A) hi b).mp (normal b) a m y h with
    ⟨hm,hy⟩|⟨hm,r,hr,e,he,k⟩
  · refine .inl ⟨voidUp d hm,?_⟩
    intro t
    constructor
    · exact fun ht => congrArg Subtype.val ((hy ⟨t,d _ _ ht y.property⟩).mp ht)
    · rintro rfl
      exact (hy m).mpr rfl
  · have ne : ¬ voidSet E m.val := fun l => hm (fun x => l x.val)
    have sl := sliceUp d hr
    have ed := edgesUp d C pairing he
    refine .inr ⟨ne,r.val,sl,e.val,ed,collectionUp d C A pairing powers tables pads ?_ (sep b) k⟩
    refine ⟨ne,?_,?_⟩
    · intro p hp
      obtain ⟨x,hx,z,hz,_,q⟩ := (ed p).mp hp
      exact ⟨x,hx,z,hz,q⟩
    · rintro rfl x hx
      exact ((sl x).mp hx).1
end Operations


/-- The remaining finite-fragment claim needed by reduceToSyntax. -/
def syntaxFragment : Prop :=
  ∃ T : Finset L.Sentence, (T : L.Theory) ⊆ ZF ∧
    ∀ {X : Type w} [Nonempty X] (R : X → X → Prop), modelsZF R →
    ∀ (U : Set X) [Nonempty U], Down R U → Models (sub R U) T →
    ∀ o : U, leastInductive (sub R U) o → leastInductive R o.val →
      ∃ D : Machine R o.val, D.Laws ∧ D.represents canonical ∧ D.codeSets ∧
      ∃ I : Machine (sub R U) o, Syntax R U canonical D I

def sectionResources : L.Sentence :=
  ((resources ⊓ padSupply) ⊓
    (normalSupply canonical false ⊓ normalSupply canonical true)) ⊓
    (separation (pickPred canonical false) ⊓ separation (pickPred canonical true))

theorem sectionResourcesReal : satisfies E sectionResources default ↔
    ((satisfies E resources default ∧ satisfies E padSupply default) ∧
      (∀ b, Sent E (normalSupply canonical b))) ∧
      ∀ b, satisfies E (separation (pickPred canonical b)) default := by
  simp only [sectionResources,sat_inf,sentIff,Bool.forall_bool]

theorem sectionResourcesZF (H : modelsZF E) : satisfies E sectionResources default := by
  apply sectionResourcesReal.mpr
  exact ⟨⟨⟨resourcesZF H,padZF H⟩,normalZF H⟩,fun b => H _ (by
    exact Or.inl (Or.inr ⟨_,pickPred canonical b,rfl⟩))⟩

theorem reduceToSyntax (h : syntaxFragment.{w}) :
    Specs.JointFoundations.FND02.hierarchyAbsoluteness_type.{w} := by
  classical
  obtain ⟨T,hT,t⟩ := powerFragment.{w}
  obtain ⟨V,hV,v⟩ := extract.{w} sectionResources (fun _ H => sectionResourcesZF H)
  obtain ⟨L,hL,l⟩ := h
  refine ⟨canonical,T ∪ V ∪ L,?_,?_⟩
  · rw [Finset.coe_union,Finset.coe_union]
    exact Set.union_subset (Set.union_subset hT hV) hL
  intro X _ R H
  refine ⟨fun _ ho => canonicalWorks H ho,?_⟩
  intro U _ d hU
  obtain ⟨o,hi,ho,p⟩ := t R H U d (fun σ h => hU σ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
  have k := v (sub R U) (fun σ h => hU σ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
  obtain ⟨D,lw,rep,cs,I,A⟩ := l R H U d (fun σ h => hU σ (Finset.mem_union_right _ h)) o hi ho
  obtain ⟨⟨⟨res,pad⟩,norm⟩,sep⟩ := sectionResourcesReal.mp k
  simp only [resources,sat_inf] at res
  obtain ⟨⟨⟨pairing,sup⟩,f⟩,g⟩ := res
  have C : Context D canonical := ⟨H,ho,lw,rep⟩
  have tb := tablesOfSupply (weakInside H d A) hi (by rintro (_|_); exact f; exact g)
  have pa := padSupplyReal.mp pad o hi _ A.1.empty
  exact ⟨o,hi,ho,p,⟨D,lw,rep,cs,I,A,evaluationOfTables d C A pairing p tb⟩,
    stagesOfOperation H d hi ho sup (operationUp d C A pairing p tb pa hi norm sep)⟩


section GridTransfer
local notation "v5" => some (some (some (some (some none))))
local notation "v6" => some (some (some (some (some (some none)))))
local notation "u3" x:max => some (some (some (x)))
local notation "u4" x:max => some (some (some (some (x))))
local notation "u5" x:max => some (some (some (some (some (x)))))

def Coords (E : M → M → Prop) (f i x y : M) :=
  ∃ p, graphValue E f i p ∧ kuratowski E x y p

def Move (E : M → M → Prop) (z x y p : M) :=
  ∃ a, nextSet E x a ∧ ∃ b, nextSet E y b ∧
    ((((x = y ∧ kuratowski E z b p) ∨ (a = y ∧ kuratowski E y z p)) ∨
      (E a y ∧ kuratowski E a y p)) ∨ (E y x ∧ kuratowski E x b p))

theorem moveReal (v : α → M) (z x y p : α) :
    satisfies E (moveForm z x y p) v ↔ Move E (v z) (v x) (v y) (v p) := by
  simp only [moveForm,sat_ex,sat_inf,sat_or,sat_eq,sat_pair,memClause,Compiler.sat_succ,
    Option.elim,Move]

def gridRec (w z f : α) :=
  functionGraph f w ⊓ coords f z z z ⊓
  ball w (bex (u1 w) (successor v1 v0 ⊓
    bex (u2 w) (bex (u3 w) (coords (u4 f) v3 v1 v0 ⊓
      exist (eval (u5 f) v3 v0 ⊓ moveForm (u5 z) v2 v1 v0)))))

def GridRec (E : M → M → Prop) (o z f : M) :=
  (graphOn E f o ∧ Coords E f z z z) ∧
  ∀ n, E n o → ∃ j, E j o ∧ nextSet E n j ∧ ∃ x, E x o ∧ ∃ y, E y o ∧
    Coords E f n x y ∧ ∃ p, graphValue E f j p ∧ Move E z x y p

theorem gridRecReal (v : α → M) (w z f : α) :
    satisfies E (gridRec w z f) v ↔ GridRec E (v w) (v z) (v f) := by
  simp only [gridRec,sat_inf,graphSpec,coords_spec,ball,sat_all,sat_imp,memClause,
    sat_bex,sat_ex,Compiler.sat_succ,sat_eval,moveReal,Option.elim,GridRec,Coords]

def gridLinks (w f : α) :=
  univ (univ (univ (univ (
    (call pairingForms .pair (u4 w) v3 v2 v1 v0).iff (coords (u4 f) v0 v3 v2) ⊓
    ((call pairingForms .left (u4 w) v3 v2 v1 v0).iff (exist (coords (u5 f) v2 v1 v0))) ⊓
    ((call pairingForms .right (u4 w) v3 v2 v1 v0).iff (exist (coords (u5 f) v2 v0 v1)))))))

def GridLinks (E : M → M → Prop) (o f : M) :=
  ∀ x y c p,
    ((satisfies E (pairingForms .pair) ![o,x,y,c,p] ↔ Coords E f p x y) ∧
     (satisfies E (pairingForms .left) ![o,x,y,c,p] ↔ ∃ t, Coords E f c p t)) ∧
     (satisfies E (pairingForms .right) ![o,x,y,c,p] ↔ ∃ t, Coords E f c t p)

theorem gridLinksReal (v : α → M) (w f : α) :
    satisfies E (gridLinks w f) v ↔ GridLinks E (v w) (v f) := by
  simp only [gridLinks,sat_all,sat_inf,sat_iff,call_clause,sat_ex,coords_spec,Option.elim,
    GridLinks,Coords]

def gridSupply : L.Sentence :=
  univ ((omegaForm v0).imp (exist (empty v0 ⊓ exist (gridRec v2 v1 v0 ⊓ gridLinks v2 v0))))

theorem gridSupplyReal : satisfies E gridSupply default ↔
    ∀ o, leastInductive E o → ∃ z, voidSet E z ∧ ∃ f, GridRec E o z f ∧ GridLinks E o f := by
  simp only [gridSupply,sat_all,sat_imp,omegaReal,sat_ex,sat_inf,sat_empty,gridRecReal,
    gridLinksReal,Option.elim]

variable {w : M} {B : Base E w}
theorem links (U : Enumeration B) : GridLinks E w U.f := by
  intro x y c p
  let v := ![w,x,y,c,p]
  let s (t : M) (k : Option (Fin 5)) := k.elim t v
  refine ⟨⟨U.grid_spec v 0 4 1 2 rfl,?_⟩,?_⟩
  · exact (sat_ex v _).trans (exists_congr fun t => U.grid_spec (s t) (some 0) (some 3) (some 4) none rfl)
  · exact (sat_ex v _).trans (exists_congr fun t => U.grid_spec (s t) (some 0) (some 3) none (some 4) rfl)

theorem gridZF (H : modelsZF E) : satisfies E gridSupply default := by
  apply gridSupplyReal.mpr
  intro o ho
  obtain ⟨B⟩ := baseExists H ho
  obtain ⟨U⟩ := enumerate B
  refine ⟨_,B.hz,U.f,⟨⟨U.hist.1,_,hist_zero B U.hist,B.kp_spec _ _⟩,?_⟩,links U⟩
  intro n hn
  let i : Num E o := ⟨n,hn⟩
  let a := (U.atN i).1
  let b := (U.atN i).2
  let p := B.kp (B.move a b).1 (B.move a b).2
  refine ⟨_,(B.s i).property,B.hs i,_,a.property,_,b.property,⟨_,U.val i,B.kp_spec _ _⟩,
    p,hist_next B U.hist i a b (U.val i),?_⟩
  let v := ![B.z.val,a.val,b.val,p]
  exact (moveReal v 0 1 2 3).mp ((move_spec B v 0 1 2 3 a b rfl rfl rfl).mpr (B.kp_spec _ _))


open private nextEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
variable (d : Down E S)
include d

omit [Nonempty M] [Nonempty S] in
theorem coordsIff (f i x y : S) :
    Coords (sub E S) f i x y ↔ Coords E f.val i.val x.val y.val := by
  constructor
  · rintro ⟨p,g,h⟩
    exact ⟨p.val,(valueIff d _ _ _).mp g,pairUp d h⟩
  · rintro ⟨p,g,h⟩
    exact ⟨⟨p,(valueMem d (f := f) g).2⟩,(valueIff d _ _ _).mpr g,pairDown d h⟩

omit [Nonempty M] [Nonempty S] in
theorem moveUp {z x y p : S} (h : Move (sub E S) z x y p) : Move E z.val x.val y.val p.val := by
  obtain ⟨a,ha,b,hb,l⟩ := h
  refine ⟨a.val,nextUp d ha,b.val,nextUp d hb,?_⟩
  exact l.imp (fun k => k.imp (fun j => j.imp
    (fun i => ⟨congrArg Subtype.val i.1,pairUp d i.2⟩)
    (fun i => ⟨congrArg Subtype.val i.1,pairUp d i.2⟩))
    (fun i => ⟨i.1,pairUp d i.2⟩)) (fun i => ⟨i.1,pairUp d i.2⟩)

theorem gridUp {o z f : S} (h : GridRec (sub E S) o z f) :
    GridRec E o.val z.val f.val := by
  refine ⟨⟨(graphIff d _ _).mp h.1.1,(coordsIff d _ _ _ _).mp h.1.2⟩,?_⟩
  intro n hn
  obtain ⟨j,hj,k,x,hx,y,hy,l,p,g,q⟩ := h.2 ⟨n,d _ _ hn o.property⟩ hn
  exact ⟨j.val,hj,nextUp d k,x.val,hx,y.val,hy,(coordsIff d _ _ _ _).mp l,
    p.val,(valueIff d _ _ _).mp g,moveUp d q⟩

omit d in
/-- Compare the two enumerations by internal induction on their common index set. -/
theorem gridSame (U : Enumeration B) {f : M} (hf : GridRec E w B.z.val f) (i t : M) :
    graphValue E f i t ↔ graphValue E U.f i t := by
  have g := hf.1.1
  have common (n : Num E w) : ∃ p, graphValue E f n.val p ∧ graphValue E U.f n.val p := by
    refine indN B (fun n => ∃ p, graphValue E f n.val p ∧ graphValue E U.f n.val p)
      (exist (eval (u2 0) v1 v0 ⊓ eval (u2 1) v1 v0)) ![f,U.f] ?_ ?_ ?_ n
    · intro j
      simp only [sat_ex,sat_inf,sat_eval,Option.elim]
      rfl
    · obtain ⟨p,hp,k⟩ := hf.1.2
      rw [(pairExists E B.Z _ _).unique k (B.kp_spec _ _)] at hp
      exact ⟨_,hp,hist_zero B U.hist⟩
    · rintro j ⟨p,hp,vp⟩
      obtain ⟨s,_,hs,x,hx,y,hy,⟨q,hq,kq⟩,r,hr,mr⟩ := hf.2 _ j.property
      let a : Num E w := ⟨x,hx⟩
      let b : Num E w := ⟨y,hy⟩
      rw [(g.1.2 _ j.property).unique hp hq,(pairExists E B.Z _ _).unique kq (B.kp_spec a b)] at vp
      let v := ![B.z.val,x,y,r]
      have kr := (move_spec B v 0 1 2 3 a b rfl rfl rfl).mp ((moveReal v 0 1 2 3).mpr mr)
      have er : r = B.kp (B.move a b).1 (B.move a b).2 :=
        (pairExists E B.Z _ _).unique kr (B.kp_spec _ _)
      rw [er,nextEq B.Z hs (B.hs j)] at hr
      exact ⟨_,hr,hist_next B U.hist j a b vp⟩
  constructor
  · intro h
    have hi := (g.1.1 i).mpr ⟨_,h⟩
    obtain ⟨p,l,r⟩ := common ⟨i,hi⟩
    rwa [← (g.1.2 i hi).unique l h]
  · intro h
    have hi := (U.hist.1.1.1 i).mpr ⟨_,h⟩
    obtain ⟨p,l,r⟩ := common ⟨i,hi⟩
    rwa [← (U.hist.1.1.2 i hi).unique r h]

def PairTransfer (E : M → M → Prop) (S : Set M) [Nonempty S] (o : S) :=
  ∀ i j c y : S, ∀ s : Instr, (s = .pair ∨ s = .left ∨ s = .right) →
    (satisfies (sub E S) (pairingForms s) ![o,i,j,c,y] ↔
      satisfies E (pairingForms s) ![o.val,i.val,j.val,c.val,y.val])

theorem transferPair {o : S} (B : Base E o.val) (hi : leastInductive (sub E S) o)
    (h : satisfies (sub E S) gridSupply default) : PairTransfer E S o := by
  obtain ⟨z,hz,f,hf,l⟩ := gridSupplyReal.mp h o hi
  obtain ⟨U⟩ := enumerate B
  have k := gridUp d hf
  rw [show z.val = B.z.val from extSet B.Z fun t => iff_of_false (voidUp d hz t) (B.hz t)] at k
  have eq (i x y : S) : Coords (sub E S) f i x y ↔ Coords E U.f i.val x.val y.val := by
    rw [coordsIff d]
    exact exists_congr fun p => and_congr_left' (gridSame U k i.val p)
  have inside {i : S} {x y : M} (h : Coords E U.f i.val x y) : x ∈ S ∧ y ∈ S := by
    obtain ⟨p,hp,hxy⟩ := h
    exact components d (valueMem d (f := f) ((gridSame U k _ _).mpr hp)).2 hxy
  intro i j c y s hs
  have u := links U i.val j.val c.val y.val
  have v := l i j c y
  rcases hs with rfl|rfl|rfl
  · exact v.1.1.trans ((eq _ _ _).trans u.1.1.symm)
  · rw [v.1.2,u.1.2]
    exact ⟨fun ⟨a,p⟩ => ⟨a.val,(eq _ _ _).mp p⟩,fun ⟨a,p⟩ =>
      ⟨⟨a,(inside (i := c) p).2⟩,(eq _ _ _).mpr p⟩⟩
  · rw [v.2,u.2]
    exact ⟨fun ⟨a,p⟩ => ⟨a.val,(eq _ _ _).mp p⟩,fun ⟨a,p⟩ =>
      ⟨⟨a,(inside (i := c) p).1⟩,(eq _ _ _).mpr p⟩⟩
end GridTransfer


section CompilerTransfer
open Compiler
local notation "Q" => pairingForms


/-- Upward preservation for compiler expressions at the shared omega. Slot zero carries omega. -/
def Up (E : M → M → Prop) (S : Set M) [Nonempty S] (o : S) (p : Expr) :=
  ∀ ⦃α : Type⦄ (v : α → S) (u : Fin 5 → α), v (u 0) = o → ∀ y,
    satisfies (sub E S) (p u y) v → satisfies E (p u y) (Subtype.val ∘ v)

variable {o : S} {p q a b : Expr} (d : Down E S) (G : PairTransfer E S o)

theorem argUp (i : Fin 5) : Up E S o (arg i) := by
  intro α v u h y k
  exact congrArg Subtype.val (show v y = v (u i) from k)

theorem letUp {f : ∀ {α : Type}, (Fin 5 → α) → α → α → Form α}
    (hp : Up E S o p)
    (hf : ∀ {α : Type} (v : α → S) (u : Fin 5 → α), v (u 0) = o → ∀ x y,
      satisfies (sub E S) (f u x y) v → satisfies E (f u x y) (Subtype.val ∘ v)) :
    Up E S o (letE p f) := by
  intro α v u h y k
  unfold letE at k ⊢
  rw [sat_ex] at k ⊢
  obtain ⟨x,hx⟩ := k
  rw [sat_inf] at hx
  let s (i : Option α) := i.elim x v
  have vv : (fun i : Option α => i.elim x.val (Subtype.val ∘ v)) = Subtype.val ∘ s := by
    funext i; cases i <;> rfl
  refine ⟨x.val,?_⟩
  rw [vv]
  exact (sat_inf ..).mpr ⟨hp s (some ∘ u) h _ hx.1,hf s (some ∘ u) h _ _ hx.2⟩

theorem binaryUp {f : ∀ {α : Type}, (Fin 5 → α) → α → α → α → Form α}
    (hp : Up E S o p) (hq : Up E S o q)
    (hf : ∀ {α : Type} (v : α → S) (u : Fin 5 → α), v (u 0) = o → ∀ x z y,
      satisfies (sub E S) (f u x z y) v → satisfies E (f u x z y) (Subtype.val ∘ v)) :
    Up E S o (op₂ p q f) := by
  apply letUp hp
  intro α v u h x y k
  rw [sat_ex] at k ⊢
  obtain ⟨z,hz⟩ := k
  rw [sat_inf] at hz
  let s (i : Option α) := i.elim z v
  have vv : (fun i : Option α => i.elim z.val (Subtype.val ∘ v)) = Subtype.val ∘ s := by
    funext i; cases i <;> rfl
  refine ⟨z.val,?_⟩
  rw [vv]
  exact (sat_inf ..).mpr ⟨hq s (some ∘ u) h _ hz.1,hf s (some ∘ u) h _ _ _ hz.2⟩

theorem selUp (hp : Up E S o p) (hq : Up E S o q) (ha : Up E S o a) (hb : Up E S o b) :
    Up E S o ((ops Q).sel p q a b) := by
  apply binaryUp (f := fun v x z y => (eq x z ⊓ a v y) ⊔ ((eq x z).not ⊓ b v y)) hp hq
  intro α v u h x z y
  simp only [sat_or,sat_inf,sat_eq,sat_not,Function.comp_apply,Subtype.val_inj]
  exact Or.imp (And.imp id (ha v u h y)) (And.imp id (hb v u h y))

theorem maxUp (hp : Up E S o p) (hq : Up E S o q) : Up E S o ((ops Q).max p q) := by
  apply binaryUp (f := fun _ x z y => (mem x z ⊓ eq y z) ⊔ ((mem x z).not ⊓ eq y x)) hp hq
  intro α v u h x z y
  simp only [sat_or,sat_inf,sat_eq,sat_not,memClause,Function.comp_apply,Subtype.val_inj,sub,imp_self]

include d in
theorem succUp (hp : Up E S o p) : Up E S o ((ops Q).succ p) := by
  apply letUp (f := fun _ x y => successor x y) hp
  intro α v u h x y
  rw [sat_succ,sat_succ]
  exact nextUp d

include d in
theorem predUp (hp : Up E S o p) : Up E S o ((ops Q).pred p) := by
  apply letUp (f := fun v x y => (eq x (v 1) ⊓ eq y (v 1)) ⊔ (mem y (v 0) ⊓ successor y x)) hp
  intro α v u h x y
  simp only [sat_or,sat_inf,sat_eq,sat_succ,memClause,Function.comp_apply,Subtype.val_inj]
  exact Or.imp id (And.imp id (nextUp d))

include G in
theorem leftUp (hp : Up E S o p) : Up E S o ((ops Q).left p) := by
  apply letUp (f := fun v x y => call Q .left (v 0) (v 1) (v 1) x y) hp
  intro α v u h x y
  rw [call_clause,call_clause,Function.comp_apply,h]
  exact (G _ _ _ _ _ (.inr (.inl rfl))).mp

include G in
theorem rightUp (hp : Up E S o p) : Up E S o ((ops Q).right p) := by
  apply letUp (f := fun v x y => call Q .right (v 0) (v 1) (v 1) x y) hp
  intro α v u h x y
  rw [call_clause,call_clause,Function.comp_apply,h]
  exact (G _ _ _ _ _ (.inr (.inr rfl))).mp

include G in
theorem pairExprUp (hp : Up E S o p) (hq : Up E S o q) : Up E S o ((ops Q).pair p q) := by
  apply binaryUp (f := fun v x z y => call Q .pair (v 0) x z (v 1) y) hp hq
  intro α v u h x z y
  rw [call_clause,call_clause,Function.comp_apply,h]
  exact (G _ _ _ _ _ (.inl rfl)).mp

include d in
theorem readUp (hp : Up E S o p) : Up E S o (readAt p) := by
  apply letUp hp
  intro α v u h x y
  rw [sat_eval,sat_eval]
  exact (valueIff d _ _ _).mp

include d in
theorem indexUp : Up E S o index := by
  intro α v u h y
  simp only [index,domain,sat_all,sat_iff,memClause,sat_ex,sat_eval,Option.elim,Function.comp_apply]
  intro k t
  constructor
  · intro ht
    obtain ⟨z,hz⟩ := (k ⟨t,d _ _ ht (v y).property⟩).mp ht
    exact ⟨z.val,(valueIff d _ _ _).mp hz⟩
  · rintro ⟨z,hz⟩
    obtain ⟨st,sz⟩ := valueMem d (f := v (u 4)) hz
    exact (k ⟨t,st⟩).mpr ⟨⟨z,sz⟩,(valueIff d _ _ _).mpr hz⟩


theorem zeroUp : Up E S o (ops Q).zero := argUp 1

include d in
theorem numUp (i : ℕ) : Up E S o ((ops Q).num i) := by
  induction i with
  | zero => exact zeroUp
  | succ i ih => exact succUp d ih

include d G
theorem variableUp (m : Test) (hp : Up E S o p) (hq : Up E S o q) (ha : Up E S o a) :
    Up E S o ((ops Q).variableStep m p q a) := by
  have x := leftUp G ha
  have y := rightUp G ha
  cases m <;> simp only [Ops.variableStep]
  all_goals with_reducible repeat' first | assumption | exact zeroUp | apply selUp | apply succUp d | apply pairExprUp G

theorem nodeUp (hp : Up E S o p) (hq : Up E S o q) (ha : Up E S o a) :
    Up E S o ((ops Q).mkNode p q a) :=
  succUp d (pairExprUp G hp (pairExprUp G hq ha))

theorem compilerBranchUp (m : Test) {r u v : Expr}
    (hp : Up E S o p) (hq : Up E S o q) (hr : Up E S o r) (ha : Up E S o a)
    (hb : Up E S o b) (hu : Up E S o u) (hv : Up E S o v) :
    Up E S o ((ops Q).branch m p q r a b u v) := by
  have x := variableUp d G m hp hq ha
  have y := variableUp d G m hp hq hb
  cases m <;> simp only [Ops.branch]
  all_goals with_reducible repeat' first | assumption | exact zeroUp | apply numUp d | apply selUp | apply nodeUp d G | apply maxUp | apply succUp d | apply predUp d

theorem updateUp (m : Test) : Up E S o (update Q m) := by
  have i : Up E S o index := indexUp d
  have k := predUp d i
  have r := rightUp G k
  exact selUp i zeroUp zeroUp (compilerBranchUp d G m (argUp 2) (argUp 3)
    (leftUp G k) (leftUp G r) (rightUp G r) (readUp d (leftUp G r)) (readUp d (rightUp G r)))

theorem transitionUp (m : Test) (z i j r y : S)
    (k : instanceRel (sub E S) (transition Q m) ![o,z,i,j] r y) :
    instanceRel E (transition Q m) ![o.val,z.val,i.val,j.val] r.val y.val := by
  let s (t : Option (Option (Fin 4))) := t.elim y (fun l => l.elim r ![o,z,i,j])
  let v : Fin 5 → Option (Option (Fin 4)) :=
    ![some (some 0),some (some 1),some (some 2),some (some 3),some none]
  have vv : (fun t : Option (Option (Fin 4)) =>
      t.elim y.val (fun l => l.elim r.val ![o.val,z.val,i.val,j.val])) = Subtype.val ∘ s := by
    funext t
    rcases t with _|(_|x)
    · rfl
    · rfl
    · fin_cases x <;> rfl
  unfold instanceRel transition at k ⊢
  rw [sat_inf] at k
  rw [vv,sat_inf]
  exact ⟨k.1,updateUp d G m s v rfl none k.2⟩
end CompilerTransfer


section Tests
open private restrOn from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
local notation "u3" x:max => some (some (some (x)))
local notation "u4" x:max => some (some (some (some (x))))
local notation "v5" => some (some (some (some (some none))))
local notation "T" => Compiler.transition pairingForms

def transCall (m : Test) (o z i j r y : α) :=
  applyReplacement (T m) r y ![o,z,i,j]

theorem transReal (m : Test) (v : α → M) (w z i j r y : α) :
    satisfies E (transCall m w z i j r y) v ↔
      instanceRel E (T m) ![v w,v z,v i,v j] (v r) (v y) := by
  unfold transCall
  rw [sat_apply]
  have h : v ∘ ![w,z,i,j] = ![v w,v z,v i,v j] := by funext k; fin_cases k <;> rfl
  rw [h]

def traceForm (m : Test) (w z i j f : α) :=
  ((functionGraph f w ⊓ eval f z z) ⊓
    ball w (univ ((eval (u2 f) v1 v0).iff
      (call canonical (.test m) (u2 w) (u2 i) (u2 j) v1 v0)))) ⊓
    ball w ((empty v0).not.imp
      (exist (functionGraph v0 v1 ⊓ subset v0 (u2 f) ⊓
        exist (eval (u3 f) v2 v0 ⊓ transCall m (u3 w) (u3 z) (u3 i) (u3 j) v1 v0))))

def Trace (E : M → M → Prop) (m : Test) (o z i j f : M) :=
  ((graphOn E f o ∧ graphValue E f z z) ∧
    ∀ c, E c o → ∀ y, graphValue E f c y ↔ satisfies E (canonical (.test m)) ![o,i,j,c,y]) ∧
  ∀ c, E c o → ¬ voidSet E c → ∃ r, (graphOn E r c ∧ incl E r f) ∧
    ∃ y, graphValue E f c y ∧ instanceRel E (T m) ![o,z,i,j] r y

theorem traceReal (m : Test) (v : α → M) (w z i j f : α) :
    satisfies E (traceForm m w z i j f) v ↔ Trace E m (v w) (v z) (v i) (v j) (v f) := by
  simp only [traceForm,sat_inf,graphSpec,sat_eval,ball,sat_all,sat_imp,memClause,sat_iff,
    call_clause,sat_not,sat_empty,sat_ex,subset,transReal,Option.elim,Trace,incl]

def testSupply (m : Test) : L.Sentence :=
  univ ((omegaForm v0).imp (univ ((empty v0).imp
    (ball v1 (ball v2 (exist (traceForm m v4 v3 v2 v1 v0)))))))

theorem testReal (m : Test) : Sent E (testSupply m) ↔
    ∀ o, leastInductive E o → ∀ z, voidSet E z → ∀ i, E i o → ∀ j, E j o →
      ∃ f, Trace E m o z i j f := by
  simp only [sentIff,testSupply,sat_all,sat_imp,omegaReal,sat_empty,ball,memClause,sat_ex,traceReal,Option.elim]

variable {o : M} {D : Machine E o}
local notation "N" => Num E o

def arith (l : D.Laws) : Arithmetic E o :=
  ⟨D.ops,l.empty,l.next,l.predZero,l.predSucc,l.maximum,l.select,l.fst,l.snd,l.rebuild,
    l.bounds,l.standardPair⟩

theorem updateReal (C : Context D canonical) (m : Test) (i j : N) :
    LocalStep E o D.ops m i j (T m) ![o,D.ops.zero.val,i.val,j.val] := by
  have q : PairForms (arith C.Lw) pairingForms := fun i j c y =>
    ⟨C.R .pair i j c y,C.R .left i j c y,C.R .right i j c y⟩
  exact Compiler.transition_spec C.H C.ho q m i j

theorem traceExists (C : Context D canonical) (m : Test) (i j : N) :
    ∃ f, Trace E m o D.ops.zero.val i.val j.val f := by
  let p : Codes.Step 3 := call canonical (.test m) (u2 0) (u2 1) (u2 2) v1 v0
  let v := ![o,i.val,j.val]
  have spec (c : N) (y : M) : instanceRel E p v c.val y ↔ y = (D.compute m i j c).val :=
    (call_clause (P := canonical) (fun l : Option (Option (Fin 3)) => l.elim y (fun k => k.elim c.val v))
      (.test m) (u2 0) (u2 1) (u2 2) v1 v0).trans (C.R _ i j c y)
  have total (x : M) (hx : E x o) : ∃! y, instanceRel E p v x y :=
    ⟨_,(spec ⟨x,hx⟩ _).mpr rfl,fun y => (spec ⟨x,hx⟩ y).mp⟩
  obtain ⟨f,⟨g,hf⟩,_⟩ := exactGraph E C.H p v o total
  have val (c : N) : graphValue E f c.val (D.compute m i j c).val :=
    (hf _ _).mpr ⟨c.property,(spec c _).mpr rfl⟩
  have z : D.compute m i j D.ops.zero = D.ops.zero := by
    rw [C.Lw.recursion,Ops.step,(C.Lw.select _ _ _ _).1 rfl]
  refine ⟨f,⟨⟨g,by have l := val D.ops.zero; rw [z] at l; exact l⟩,?_⟩,?_⟩
  · intro c hc y
    exact (hf _ _).trans ((and_iff_right hc).trans ((spec ⟨c,hc⟩ y).trans
      (C.R (.test m) i j ⟨c,hc⟩ y).symm))
  intro c hc nz
  let n : N := ⟨c,hc⟩
  obtain ⟨r,hr,_⟩ := existsRestriction E C.H f c
  have gr := restrOn C.H g ((omegaOrder E C.H o C.ho).1 c hc) hr
  have read (x : N) (hx : E x.val c) : graphValue E r x.val (D.compute m i j x).val := by
    obtain ⟨p,hp,k⟩ := val x
    exact ⟨p,(hr p).mpr ⟨hp,x.val,hx,_,k⟩,k⟩
  obtain ⟨hx,hy⟩ := (arith C.Lw).smaller C.H C.ho n nz
  refine ⟨r,⟨gr,fun t h => ((hr t).mp h).1⟩,_,val n,?_⟩
  apply ((updateReal C m i j).2 n nz r gr _ _ (read _ hx) (read _ hy) _).mpr
  exact congrArg Subtype.val (C.Lw.recursion m i j n)

theorem testZF (H : modelsZF E) (m : Test) : Sent E (testSupply m) := by
  refine (testReal m).mpr ?_
  intro o ho z hz i hi j hj
  obtain ⟨D,l,r,_⟩ := canonicalWorks H ho
  rw [show z = D.ops.zero.val from extSet H fun i => iff_of_false (hz i) (l.empty i)]
  exact traceExists (D := D) ⟨H,ho,l,r⟩ m ⟨i,hi⟩ ⟨j,hj⟩
end Tests


section CompareTests
variable {o : S} {D : Machine E o.val} (d : Down E S) (C : Context D canonical)
  (G : PairTransfer E S o)
local notation "N" => Num E o.val
local notation "J" => Num (sub E S) o
local notation "↑ₙ" x:max => liftNum E S (x)
local notation "T" => Compiler.transition pairingForms


include C in
omit [Nonempty S] in
theorem strongNum (p : Form (Option (Fin 4))) (v : Fin 4 → M) (R : N → Prop)
    (spec : ∀ n : N, satisfies E p (fun i => i.elim n.val v) ↔ R n)
    (step : ∀ n : N, (∀ i : N, E i.val n.val → R i) → R n) :
    ∀ n, R n := by
  obtain ⟨b,hb,_⟩ := exactSubset E C.H p.not v o.val
  have bad (n : N) : E n.val b ↔ ¬ R n :=
    (hb _).trans ((and_iff_right n.property).trans (not_congr (spec n)))
  intro n
  by_contra h
  obtain ⟨x,hx,k⟩ := (foundationSemantics E).mp (C.H _ (by simp [memZF])) b
    ⟨_,(bad n).mpr h⟩
  let j : N := ⟨x,((hb x).mp hx).1⟩
  exact (bad j).mp hx (step j fun i hi => Classical.byContradiction fun u =>
    k i.val hi ((bad i).mpr u))

include d C G in
/-- Use the inner computation graph as a parameter of an ambient induction. At a nonzero input the update reads two strictly smaller inputs. -/
theorem traceCorrect {z f : S} (hz : z.val = D.ops.zero.val)
    (m : Test) (i j : J) (tr : Trace (sub E S) m o z i.val j.val f) (n : N) :
    graphValue E f.val n.val (D.compute m (↑ₙ i) (↑ₙ j) n).val := by
  let R (n : N) := graphValue E f.val n.val (D.compute m (↑ₙ i) (↑ₙ j) n).val
  let p : Form (Option (Fin 4)) := exist (eval (u2 0) v1 v0 ⊓
    call canonical (.test m) (u2 1) (u2 2) (u2 3) v1 v0)
  let v := ![f.val,o.val,i.val.val,j.val.val]
  have spec (x : N) : satisfies E p (fun u => u.elim x.val v) ↔ R x := by
    simp only [p,sat_ex,sat_inf,sat_eval,call_clause,Option.elim]
    change (∃ y, graphValue E f.val x.val y ∧
      satisfies E (canonical (.test m)) ![o.val,(↑ₙ i).val,(↑ₙ j).val,x.val,y]) ↔ _
    have r (y : M) : satisfies E (canonical (.test m)) ![o.val,i.val.val,j.val.val,x.val,y] ↔
        y = (D.compute m (↑ₙ i) (↑ₙ j) x).val := C.R (.test m) (↑ₙ i) (↑ₙ j) x y
    simp only [r,exists_eq_right,R]
  refine strongNum C p v R spec ?_ n
  intro x ih
  by_cases h : voidSet E x.val
  · have eq : x = D.ops.zero := Subtype.ext (extSet C.H fun t =>
      iff_of_false (h t) (C.Lw.empty t))
    have k := (valueIff d _ _ _).mp tr.1.1.2
    rw [hz] at k
    unfold R
    rw [eq,C.Lw.recursion,Ops.step,(C.Lw.select _ _ _ _).1 rfl]
    exact k
  obtain ⟨u,rfl⟩ := numOnto d x
  obtain ⟨r,⟨gr,rf⟩,y,hy,k⟩ := tr.2 u.val u.property (fun l => h (voidUp d l))
  have gr' := (graphIff d _ _).mp gr
  have gf := (graphIff d _ _).mp tr.1.1.1
  have l := transitionUp d G m z i.val j.val r y k
  rw [hz] at l
  have read (a : N) (ha : E a.val u.val.val) :
      graphValue E r.val a.val (D.compute m (↑ₙ i) (↑ₙ j) a).val := by
    obtain ⟨w,hw,_⟩ := gr'.1.2 a.val ha
    have fw : graphValue E f.val a.val w := by
      obtain ⟨q,hq,kq⟩ := hw
      exact ⟨q,(inclIff d _ _).mp rf q hq,kq⟩
    have eq := (gf.1.2 a.val a.property).unique fw (ih a ha)
    rwa [← eq]
  obtain ⟨hx,hy'⟩ := (arith C.Lw).smaller C.H C.ho (↑ₙ u) h
  have eq := ((updateReal C m (↑ₙ i) (↑ₙ j)).2 (↑ₙ u) h r.val gr' _ _
    (read _ hx) (read _ hy') y.val).mp l
  unfold R
  rw [C.Lw.recursion,← eq]
  exact (valueIff d _ _ _).mp hy

include d C G in
theorem testTransfer (hi : leastInductive (sub E S) o) (m : Test)
    (h : Sent (sub E S) (testSupply m)) (i j c : J) (y : S) :
    satisfies (sub E S) (canonical (.test m)) ![o,i.val,j.val,c.val,y] ↔
      y.val = (D.compute m (↑ₙ i) (↑ₙ j) (↑ₙ c)).val := by
  obtain ⟨z,_,hz⟩ := hi.1.1
  obtain ⟨f,hf⟩ := (testReal m).mp h o hi z hz _ i.property _ j.property
  have ez : z.val = D.ops.zero.val :=
    extSet C.H fun t => iff_of_false (voidUp d hz t) (C.Lw.empty t)
  have k := traceCorrect d C G ez m i j hf (↑ₙ c)
  have g := (graphIff d _ _).mp hf.1.1.1
  exact (hf.1.2 c.val c.property y).symm.trans ((valueIff d _ _ _).trans
    ⟨fun u => (g.1.2 _ c.property).unique u k,fun l => l.symm ▸ k⟩)
end CompareTests


section Pullback
variable {o : S} (d : Down E S) (D : Machine E o.val)
local notation "N" => Num E o.val
local notation "J" => Num (sub E S) o
local notation "↑ₙ" x:max => liftNum E S (x)

def lower (o : S) (d : Down E S) (n : Num E o.val) : Num (sub E S) o :=
  ⟨⟨n.val,d _ _ n.property o.property⟩,n.property⟩

/-- Transport the ambient machine along the identification of the natural numbers. Its program representation is proved separately. -/
def pull (d : Down E S) (D : Machine E o.val) : Machine (sub E S) o where
  ops := {
    zero := lower o d D.ops.zero
    succ := fun x => lower o d (D.ops.succ (↑ₙ x))
    pred := fun x => lower o d (D.ops.pred (↑ₙ x))
    pair := fun x y => lower o d (D.ops.pair (↑ₙ x) (↑ₙ y))
    left := fun x => lower o d (D.ops.left (↑ₙ x))
    right := fun x => lower o d (D.ops.right (↑ₙ x))
    max := fun x y => lower o d (D.ops.max (↑ₙ x) (↑ₙ y))
    sel := fun x y a b => lower o d (D.ops.sel (↑ₙ x) (↑ₙ y) (↑ₙ a) (↑ₙ b)) }
  compute := fun m i j c => lower o d (D.compute m (↑ₙ i) (↑ₙ j) (↑ₙ c))

local notation "I" => pull (o := o) d D
omit [Nonempty M] [Nonempty S]
theorem pullNum (i : ℕ) : ↑ₙ ((I).ops.num i) = D.ops.num i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg D.ops.succ ih

theorem pullStep (m : Test) (i j c u v : J) :
    ↑ₙ ((I).ops.step m i j c u v) = D.ops.step m (↑ₙ i) (↑ₙ j) (↑ₙ c) (↑ₙ u) (↑ₙ v) := by
  cases m <;> rfl

theorem pullLaws (l : D.Laws) : (I).Laws := by
  have inj := numInj (E := E) (S := S) (o := o)
  constructor
  · exact fun x => l.empty x.val
  · exact fun x y => (l.next (↑ₙ x) y.val).trans (or_congr Iff.rfl Subtype.val_inj)
  · exact inj l.predZero
  · exact fun x => inj (l.predSucc (↑ₙ x))
  · intro x y
    exact ⟨fun h => inj ((l.maximum (↑ₙ x) (↑ₙ y)).1 h),
      fun h => inj ((l.maximum (↑ₙ x) (↑ₙ y)).2 h)⟩
  · intro x y a b
    have k := l.select (↑ₙ x) (↑ₙ y) (↑ₙ a) (↑ₙ b)
    exact ⟨fun h => inj (k.1 (inj.eq_iff.mpr h)),fun h => inj (k.2 (mt inj.eq_iff.mp h))⟩
  · exact fun x y => inj (l.fst (↑ₙ x) (↑ₙ y))
  · exact fun x y => inj (l.snd (↑ₙ x) (↑ₙ y))
  · exact fun c => inj (l.rebuild (↑ₙ c))
  · exact fun x y => l.bounds (↑ₙ x) (↑ₙ y)
  · intro i j
    apply inj
    change D.ops.pair (↑ₙ ((I).ops.num i)) (↑ₙ ((I).ops.num j)) = _
    rw [pullNum,pullNum,pullNum,l.standardPair]
  · intro m i j c
    apply inj
    rw [pullStep]
    exact l.recursion m (↑ₙ i) (↑ₙ j) (↑ₙ c)

theorem pullExec (s : Instr) (i j c : J) :
    ↑ₙ ((I).exec s i j c) = D.exec s (↑ₙ i) (↑ₙ j) (↑ₙ c) := by cases s <;> rfl

theorem pullAccept (b : Bool) (n c : J) :
    (I).accepts b n c ↔ D.accepts b (↑ₙ n) (↑ₙ c) := by
  have k (x y : J) := (numInj (E := E) (S := S) (o := o)).eq_iff (a := x) (b := y)
  exact and_congr (k _ _).symm (and_congr Iff.rfl (or_congr Iff.rfl (k _ _).symm))

theorem pullSection (b : Bool) (c : J) :
    (I).sectionOK b c ↔ D.sectionOK b (↑ₙ c) :=
  and_congr (pullAccept d D b (I).ops.zero ((I).ops.right c)) Iff.rfl
end Pullback


section CodeSets
local notation "u3" x:max => some (some (some (x)))

def sectionPred (P : Programs) (b : Bool) : Form (Option (Fin 2)) :=
  exist (call P .left (u2 0) (u2 1) (u2 1) v1 v0 ⊓
    exist (call P .right (u3 0) (u3 1) (u3 1) v2 v0 ⊓
      sectionSyntax P b (u3 0) (u3 1) v1 v0))

def acceptsPred (P : Programs) (b : Bool) : Form (Option (Fin 3)) :=
  acceptForm P b (some 0) (some 1) (some 2) none

def hasCuts (E : M → M → Prop) (P : Programs) :=
  ∀ b, satisfies E (separation (acceptsPred P b)) default ∧
    satisfies E (separation (sectionPred P b)) default

variable {o : M} {D : Machine E o}

theorem sectionPredReal (W : Weak D P) (b : Bool) (x : Num E o) :
    satisfies E (sectionPred P b) (fun i => i.elim x.val ![o,D.ops.zero.val]) ↔
      D.sectionOK b x := by
  have l := W.rep .left D.ops.zero D.ops.zero x
  have r := W.rep .right D.ops.zero D.ops.zero x
  simp only [sectionPred,sat_ex,sat_inf,call_clause,Option.elim,Matrix.cons_val_zero,
    Matrix.cons_val_one,l,r,Machine.exec,exists_eq_left]
  exact syntaxWeak W b _ _ _ _ _ (D.ops.left x) (D.ops.right x) rfl rfl rfl rfl

theorem codeCut {n : ℕ} (p : Form (Option (Fin n))) (v : Fin n → M)
    (A : Num E o → Prop) (h : satisfies E (separation p) default)
    (k : ∀ x : Num E o, satisfies E p (fun i => i.elim x.val v) ↔ A x) :
    ∃ s, ∀ t, E t s ↔ ∃ ht : E t o, A ⟨t,ht⟩ := by
  obtain ⟨s,hs⟩ := (separationSemantics E p).mp h o v
  exact ⟨s,fun t => (hs t).trans ⟨fun ⟨ht,l⟩ => ⟨ht,(k ⟨t,ht⟩).mp l⟩,
    fun ⟨ht,l⟩ => ⟨ht,(k ⟨t,ht⟩).mpr l⟩⟩⟩

theorem codesWeak (W : Weak D P) (h : hasCuts E P) : D.codeSets := by
  intro b
  refine ⟨fun n => codeCut _ ![o,D.ops.zero.val,n.val] (D.accepts b n) (h b).1 ?_,
    codeCut _ ![o,D.ops.zero.val] (D.sectionOK b) (h b).2 (sectionPredReal W b)⟩
  intro x
  exact accepts_clause W.rep b (fun i : Option (Fin 3) => i.elim x.val ![o,D.ops.zero.val,n.val])
    (some 0) (some 1) (some 2) none n x rfl rfl rfl rfl
end CodeSets

theorem pullRep {o : S} {D : Machine E o.val} (d : Down E S) (C : Context D canonical)
    (hi : leastInductive (sub E S) o) (G : PairTransfer E S o)
    (tests : ∀ m, Sent (sub E S) (testSupply m)) :
    (pull (o := o) d D).represents canonical := by
  intro s i j c y
  have val : y = ((pull (o := o) d D).exec s i j c).val ↔
      y.val = (D.exec s (liftNum E S i) (liftNum E S j) (liftNum E S c)).val := by
    rw [← pullExec d D]
    exact Subtype.val_inj.symm
  refine Iff.trans ?_ val.symm
  have l := C.R s (liftNum E S i) (liftNum E S j) (liftNum E S c) y.val
  cases s with
  | test m => exact testTransfer d C G hi m (tests m) i j c y
  | pair => exact (G _ _ _ _ .pair (.inl rfl)).trans l
  | left => exact (G _ _ _ _ .left (.inr (.inl rfl))).trans l
  | right => exact (G _ _ _ _ .right (.inr (.inr rfl))).trans l

theorem pullSyntax {o : S} {D : Machine E o.val} (d : Down E S) (C : Context D canonical)
    (hi : leastInductive (sub E S) o) (G : PairTransfer E S o)
    (tests : ∀ m, Sent (sub E S) (testSupply m)) (cuts : hasCuts (sub E S) canonical) :
    Syntax E S canonical D (pull (o := o) d D) := by
  have w : Weak (pull (o := o) d D) canonical := by
    refine ⟨?_,pullLaws d D C.Lw,pullRep d C hi G tests⟩
    intro a b k
    exact Subtype.ext (extSet C.H fun x =>
      ⟨fun hx => (k ⟨x,d _ _ hx a.property⟩).mp hx,fun hx => (k ⟨x,d _ _ hx b.property⟩).mpr hx⟩)
  exact ⟨w.law,w.rep,codesWeak w cuts,pullExec d D,pullAccept d D,pullSection d D⟩


theorem extractList (ps : List L.Sentence)
    (h : ∀ {X : Type} [Nonempty X] (R : X → X → Prop), modelsZF R → ∀ p ∈ ps, Sent R p) :
    ∃ T : Finset L.Sentence, (T : L.Theory) ⊆ ZF ∧
      ∀ {X : Type w} [Nonempty X] (R : X → X → Prop), Models R T → ∀ p ∈ ps, Sent R p := by
  classical
  induction ps with
  | nil => exact ⟨∅,by simp,by simp⟩
  | cons p ps ih =>
    obtain ⟨T,ht,t⟩ := extract.{w} p (fun R H => (h R H p List.mem_cons_self).holds)
    obtain ⟨V,hv,v⟩ := ih (fun R H q hq => h R H q (List.mem_cons_of_mem _ hq))
    refine ⟨T ∪ V,?_,?_⟩
    · rw [Finset.coe_union]
      exact Set.union_subset ht hv
    intro X _ R H q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · exact ⟨t R (fun σ k => H σ (Finset.mem_union_left _ k))⟩
    · exact v R (fun σ k => H σ (Finset.mem_union_right _ k)) q hq

def allTests : List Test := [.malformed,.usesUnary,.levels,.width,.depth,.occurs,.subst,.bind]
theorem testMem (m : Test) : m ∈ allTests := by cases m <;> decide

def cuts (b : Bool) : L.Sentence :=
  separation (acceptsPred canonical b) ⊓ separation (sectionPred canonical b)

def syntaxList : List L.Sentence :=
  gridSupply :: cuts false :: cuts true :: allTests.map testSupply

theorem syntaxListZF (H : modelsZF E) : ∀ p ∈ syntaxList, Sent E p := by
  have l (b : Bool) : Sent E (cuts b) :=
    ⟨(sat_inf ..).mpr ⟨H _ (Or.inl (Or.inr ⟨_,acceptsPred canonical b,rfl⟩)),
      H _ (Or.inl (Or.inr ⟨_,sectionPred canonical b,rfl⟩))⟩⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl|hp
  · exact ⟨gridZF H⟩
  rcases List.mem_cons.mp hp with rfl|hp
  · exact l false
  rcases List.mem_cons.mp hp with rfl|hp
  · exact l true
  obtain ⟨m,_,rfl⟩ := List.mem_map.mp hp
  exact testZF H m

theorem syntaxFinite : syntaxFragment.{w} := by
  obtain ⟨T,ht,t⟩ := extractList.{w} syntaxList (fun _ h => syntaxListZF h)
  refine ⟨T,ht,?_⟩
  intro X _ R H U _ d hU o hi ho
  have k := t (sub R U) hU
  have tests (m : Test) : Sent (sub R U) (testSupply m) :=
    k _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨m,testMem m,rfl⟩))))
  have cut (b : Bool) : Sent (sub R U) (cuts b) := by
    cases b
    · exact k _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact k _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hc : hasCuts (sub R U) canonical := fun b => (sat_inf ..).mp (cut b).holds
  obtain ⟨B⟩ := baseExists H ho
  have G := transferPair d B hi (k _ List.mem_cons_self).holds
  obtain ⟨D,l,r,cs⟩ := canonicalWorks H ho
  have C : Context D canonical := ⟨H,ho,l,r⟩
  exact ⟨D,l,r,cs,_,pullSyntax d C hi G tests hc⟩

end JointFoundations.FND02.Core.Absolute

namespace JointFoundations.FND02
open Core.Absolute

theorem hierarchyAbsoluteness : Specs.JointFoundations.FND02.hierarchyAbsoluteness_type.{w} :=
  reduceToSyntax syntaxFinite

end JointFoundations.FND02

