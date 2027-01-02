import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InnerDC
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Hereditary
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_02
import Batteries.Tactic.OpenPrivate

open JointFoundations.FND02
open JointFoundations.FND02.Core Core.Omega Core.Truth Core.ClassRec Codes Codes.Grid
open Core.OD
open private extSet graphExt power from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private dcReal SerialOn Path graphOf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_02
open private voidEq nextEq indBy from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private RealSubstitution.slice RealSubstitution.sliceSpec from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.RealSubstitution
universe u
namespace PC2D1.FND06.InnerDC
open Definability
variable {M : Type u} [Nonempty M] {E : M → M → Prop} {o : M}
  {D : Machine E o} {P : Programs} {V : Rel 0} {T : M → M → Prop}
  (C : Context D P) (G : hierarchy E T (rel E V)) {α : Type}
set_option maxHeartbeats 1200000

local notation "u2" x:max => (some (some x))
local notation "u3" x:max => (some (some (some x)))
local notation "u4" x:max => (some (some (some (some x))))
local notation "u5" x:max => (some (some (some (some (some x)))))

def prior (a c n f b d k g : α) : Form α :=
  Core.mem a b ⊔ (Core.eq a b ⊓ (Core.mem n k ⊔ (Core.eq n k ⊓
    (lexF n f g ⊔ (Core.eq f g ⊓ Core.mem c d)))))

def eligibleF (P : Programs) (V : Rel 0) (R x a c n f : α) : Form α :=
  Core.exist (Core.eval (some R) (some x) none ⊓ Core.exist
    (recordForm P V (u2 a) (u2 c) (u2 n) (u2 f) none (some none)))

def stepF (P : Programs) (V : Rel 0) (R x y r : α) : Form α :=
  Core.eval R x y ⊓ Core.exist (Core.exist (Core.exist (Core.exist
    (recordForm P V (u3 none) (u2 none) (some none) none (u4 r) (u4 y) ⊓
    Core.univ (Core.univ (Core.univ (Core.univ
      ((eligibleF P V (u4 (u4 R)) (u4 (u4 x)) (u3 none) (u2 none) (some none) none).imp
       (prior (u3 none) (u2 none) (some none) none
         (u4 (u3 none)) (u4 (u2 none)) (u5 none) (u4 none)).not))))))))

variable (E D P V) in
def Step (R x y r : M) :=
  graphValue E R x y ∧ ∃ d, defines E D P V d r y ∧
    ∀ e, (∃ t, graphValue E R x t ∧ ∃ s, defines E D P V e s t) → ¬ before E e d

include C
theorem priorSpec (v : α → M) (a c n f b d k g : α) :
    Core.satisfies E (prior a c n f b d k g) v ↔
    before E ⟨v a,v c,v n,v f⟩ ⟨v b,v d,v k,v g⟩ := by
  simp only [prior,before,sat_inf,sat_or,sat_eq,memClause,lexFSpec C]

theorem stepSpec (V : Rel 0) (v : α → M) (R x y r : α) :
    Core.satisfies E (stepF P V R x y r) v ↔ Step E D P V (v R) (v x) (v y) (v r) := by
  simp only [stepF,eligibleF,Step,sat_inf,sat_ex,sat_all,sat_imp,sat_not,sat_eval,
    recordSpec C,priorSpec C,Option.elim,← ex4 C,← all4 C]

include G
theorem best (R x : M) (h : ∃ y, graphValue E R x y ∧ realOD E D P V y) :
    let ok := fun d => ∃ y, graphValue E R x y ∧ ∃ r, defines E D P V d r y
    ∃! d, ok d ∧ ∀ e, ok e → ¬ before E e d :=
  leastWitness C G (q := graphValue E R x)
    ⟨Fin 3,inferInstance,Core.eval 0 1 2,![.inr R,.inr x,.inl ()],fun _ => sat_eval _ _ _ _⟩ h

theorem deterministic {R x y z r : M} (h : Step E D P V R x y r)
    (k : Step E D P V R x z r) : y = z := by
  obtain ⟨a,d,b,c⟩ := h
  obtain ⟨l,e,m,n⟩ := k
  have eq : d = e := (best C G R x ⟨y,a,d,r,b⟩).unique ⟨⟨y,a,r,b⟩,c⟩ ⟨⟨z,l,r,m⟩,n⟩
  subst e
  exact RealDecoder.definesUnique C G b m

theorem restrictRelation (R X : M) (h : SerialOn E X R)
    (hx : ∀ x, E x X → realOD E D P V x) :
    ∃ S, SerialOn E X S ∧ ∀ x y, graphValue E S x y → ∃ r, Step E D P V R x y r := by
  let q := fun z => ∃ x y, kuratowski E x y z ∧ ∃ r, Step E D P V R x y r
  have dq : DefP E q := by
    refine ⟨Fin 2,inferInstance,Core.exist (Core.exist (Core.pair (some none) none (u2 0) ⊓
      Core.exist (stepF P V (u3 1) (u2 none) (some none) none))),![.inl (),.inr R],?_⟩
    intro v
    simp only [sat_ex,sat_inf,sat_pair,stepSpec C,Option.elim,q]
    rfl
  obtain ⟨S,hs⟩ := cutP C.H R dq
  refine ⟨S,⟨fun z hz => h.1 z ((hs z).mp hz).1,?_⟩,?_⟩
  · intro x hxx
    obtain ⟨y,hy,g⟩ := h.2 x hxx
    obtain ⟨d,⟨⟨t,gt,r,hr⟩,lt⟩,_⟩ := best C G R x ⟨y,g,hx y hy⟩
    obtain ⟨z,hz,k⟩ := gt
    obtain ⟨a,_,b,hb,l⟩ := h.1 z hz
    obtain ⟨rfl,rfl⟩ := (pairEquality E C.H _ _ _ _ _ _ k l).mp rfl
    exact ⟨_,hb,z,(hs z).mpr ⟨hz,_,_,k,r,⟨z,hz,k⟩,d,hr,lt⟩,k⟩
  · rintro x y ⟨z,hz,k⟩
    obtain ⟨_,a,b,l,t⟩ := (hs z).mp hz
    obtain ⟨rfl,rfl⟩ := (pairEquality E C.H _ _ _ _ _ _ k l).mp rfl
    exact t

omit G
variable (E D P V) in
def AtStep (R f i r : M) :=
  ∃ m x y, nextSet E i m ∧ graphValue E f i x ∧ graphValue E f m y ∧ Step E D P V R x y r

def atF (P : Programs) (V : Rel 0) (R f i r : α) : Form α :=
  Core.exist (Core.exist (Core.exist (Core.successor (u3 i) (u2 none) ⊓
    Core.eval (u3 f) (u3 i) (some none) ⊓ Core.eval (u3 f) (u2 none) none ⊓
    stepF P V (u3 R) (some none) none (u3 r))))

theorem atSpec (V : Rel 0) (v : α → M) (R f i r : α) :
    Core.satisfies E (atF P V R f i r) v ↔ AtStep E D P V (v R) (v f) (v i) (v r) := by
  simp only [atF,AtStep,sat_ex,sat_inf,Core.successor,nextSet,sat_all,sat_iff,memClause,
    sat_or,sat_eq,sat_eval,stepSpec C,Option.elim,and_assoc]

theorem record (ac : Core.satisfies E Core.choiceAx default) (R f : M)
    (h : ∀ i, E i o → ∃ r, AtStep E D P V R f i r) :
    ∃ z, setIncl E z o ∧ ∀ i : Num E o, ∃ r, AtStep E D P V R f i.val r ∧
      ∀ j : Num E o, E (D.ops.pair i j).val z ↔ E j.val r := by
  obtain ⟨B,hB⟩ := power C.H o
  let A := fun i b => ∀ r, E r b ↔ E r B ∧ AtStep E D P V R f i r
  have tot (i : M) (_ : E i o) : ∃! b, A i b := by
    have dp : DefP E (AtStep E D P V R f i) :=
      ⟨Fin 4,inferInstance,atF P V 0 1 2 3,![.inr R,.inr f,.inr i,.inl ()],
        fun _ => atSpec C V _ _ _ _ _⟩
    obtain ⟨b,hb⟩ := cutP C.H B dp
    exact ⟨b,hb,fun c hc => extSet C.H fun r => (hc r).trans (hb r).symm⟩
  let p : Rel 3 := Core.univ ((Core.mem none (some none)).iff
    (Core.mem none (u3 0) ⊓ atF P V (u3 1) (u3 2) (u2 none) none))
  obtain ⟨F,hF,e⟩ := graphOf C.H o A p ![B,R,f] (by
    intro i b
    simp only [instanceRel,p,sat_all,sat_iff,sat_inf,memClause,atSpec C,Option.elim,A]
    rfl) tot
  obtain ⟨g,hg,l⟩ := (choiceSemantics E).mp ac o F ⟨hF,by
    intro i hi b hb
    obtain ⟨r,hr⟩ := h i hi
    have sub : setIncl E r o := by
      obtain ⟨_,_,_,_,_,_,_,_,d,_⟩ := hr
      exact d.1
    exact ⟨r,(((e i b).mp hb).2 r).mpr ⟨(hB r).mpr sub,hr⟩⟩⟩
  obtain ⟨z,hz,bits⟩ := joinGraph C o g hg
  refine ⟨z,hz,?_⟩
  intro i
  obtain ⟨b,hb⟩ := (hF.1.1 _).mp i.property
  obtain ⟨r,hr,v⟩ := l _ i.property b hb
  obtain ⟨br,ar⟩ := (((e _ _).mp hb).2 r).mp hr
  exact ⟨r,ar,bits i r v ((hB r).mp br)⟩

/- Agreement is internal induction, so the uniqueness also applies to
indices beyond the standard numerals of the ambient structure. -/
include G in
theorem samePath {R f g a : M} (hf : graphOn E f o) (hg : graphOn E g o)
    (sf : ∃ i, voidSet E i ∧ graphValue E f i a)
    (sg : ∃ i, voidSet E i ∧ graphValue E g i a)
    (steps : ∀ i, E i o → ∃ r, AtStep E D P V R f i r ∧ AtStep E D P V R g i r) :
    f = g := by
  let q := fun i => ∃ x, graphValue E f i x ∧ graphValue E g i x
  have both : ∀ i, E i o → q i := by
    refine indBy C.H C.ho q (Core.exist (Core.eval (u2 0) (some none) none ⊓
      Core.eval (u2 1) (some none) none)) ![f,g] ?_ ?_ ?_
    · intro i
      simp only [sat_ex,sat_inf,sat_eval,Option.elim,q]
      rfl
    · intro i hi
      obtain ⟨j,hj,u⟩ := sf
      obtain ⟨k,hk,v⟩ := sg
      rw [voidEq C.H hj hi] at u
      rw [voidEq C.H hk hi] at v
      exact ⟨a,u,v⟩
    · rintro i m hi hm ⟨x,u,v⟩
      obtain ⟨r,⟨j,b,y,hj,l,t,s⟩,k,c,z,hk,w,e,h⟩ := steps i hi
      have ej := nextEq C.H hj hm
      have ek := nextEq C.H hk hm
      have eb := valEq hf l u
      have ec := valEq hg w v
      subst j k b c
      exact ⟨y,t,(deterministic C G s h).symm ▸ e⟩
  apply graphExt C.H hf hg
  intro i y
  constructor
  · intro v
    obtain ⟨x,l,t⟩ := both i ((hf.1.1 i).mpr ⟨_,v⟩)
    rwa [valEq hf v l]
  · intro v
    obtain ⟨x,l,t⟩ := both i ((hg.1.1 i).mpr ⟨_,v⟩)
    rwa [valEq hg v t]

def replay (P : Programs) (V : Rel 0) (w R a z f : α) : Form α :=
  Core.functionGraph f w ⊓
  Core.exist (Core.empty none ⊓ Core.eval (some f) none (some a)) ⊓
  Core.ball w (Core.exist (RealSubstitution.slice P (some none) (u2 z) none ⊓
    atF P V (u2 R) (u2 f) (some none) none))

omit C in
theorem graphSpec (v : α → M) (f w : α) :
    Core.satisfies E (Core.functionGraph f w) v ↔ graphOn E (v f) (v w) :=
  (graphFormulas E v f w f).2.2.1

theorem replaySpec (V : Rel 0) (v : α → M) (w R a z f : α) :
    Core.satisfies E (replay P V w R a z f) v ↔
    graphOn E (v f) (v w) ∧ (∃ i, voidSet E i ∧ graphValue E (v f) i (v a)) ∧
    ∀ i, E i (v w) → ∃ r,
      Core.satisfies E (RealSubstitution.slice P (some none) (u2 z) none)
        (fun j => j.elim r (fun k => k.elim i v)) ∧ AtStep E D P V (v R) (v f) i r := by
  simp only [replay,Core.ball,sat_all,sat_imp,memClause,sat_inf,graphSpec,sat_ex,sat_eval,
    sat_empty,atSpec C,Option.elim,and_assoc]

include G in
theorem pathOD {R f a z : M} (hf : graphOn E f o)
    (sf : ∃ i, voidSet E i ∧ graphValue E f i a)
    (data : ∀ i : Num E o, ∃ r, AtStep E D P V R f i.val r ∧
      ∀ j : Num E o, E (D.ops.pair i j).val z ↔ E j.val r)
    (hw : realOD E D P V o) (hr : realOD E D P V R)
    (ha : realOD E D P V a) (hz : realOD E D P V z) :
    definedFrom E (realOD E D P V) f := by
  let v := ![o,R,a,z]
  refine ⟨4,replay P V (some 0) (some 1) (some 2) (some 3) none,v,?_,?_⟩
  · intro i
    fin_cases i
    · exact hw
    · exact hr
    · exact ha
    · exact hz
  intro g
  rw [replaySpec C]
  let read := fun i r => Core.satisfies E
    (RealSubstitution.slice P (some none) (u2 (some (3 : Fin 4))) none)
    (fun j => j.elim r (fun k => k.elim i (fun l => l.elim g v)))
  change (graphOn E g o ∧ (∃ i, voidSet E i ∧ graphValue E g i a) ∧
    ∀ i, E i o → ∃ r, read i r ∧ AtStep E D P V R g i r) ↔ g = f
  have retrieve (i : M) (hi : E i o) :
      ∃ t, AtStep E D P V R f i t ∧ ∀ r, read i r ↔ r = t := by
    obtain ⟨t,ht,bits⟩ := data ⟨i,hi⟩
    have sub : setIncl E t o := by
      obtain ⟨_,_,_,_,_,_,_,_,d,_⟩ := ht
      exact d.1
    exact ⟨t,ht,fun r => RealSubstitution.sliceSpec C
      (fun j : Option (Option (Option (Fin 4))) =>
        j.elim r (fun k => k.elim i (fun l => l.elim g v)))
      (some none) (u2 (some 3)) none ⟨i,hi⟩ rfl t sub bits⟩
  constructor
  · rintro ⟨hg,sg,h⟩
    apply samePath C G (R := R) hg hf sg sf
    intro i hi
    obtain ⟨r,l,k⟩ := h i hi
    obtain ⟨t,ht,e⟩ := retrieve i hi
    exact ⟨t,(e r).mp l ▸ k,ht⟩
  · intro eq
    rw [eq]
    refine ⟨hf,sf,?_⟩
    intro i hi
    obtain ⟨t,ht,e⟩ := retrieve i hi
    exact ⟨t,(e t).mpr rfl,ht⟩

local notation "𝒲" => W E D P V
theorem memberOD {x : M} (h : x ∈ 𝒲) : realOD E D P V x := by
  have pred : realOD E D P V = point E (odForm P V) Fin.elim0 :=
    funext fun t => propext (odSpec C V t).symm
  unfold W at h
  rw [pred] at h ⊢
  exact HOD.get h

theorem graphMember (cl : ∀ x, definedFrom E (realOD E D P V) x → realOD E D P V x)
    {f : M} (hf : definedFrom E (realOD E D P V) f)
    (pairs : ∀ z, E z f → ∃ i ∈ 𝒲, ∃ x ∈ 𝒲, kuratowski E i x z) : f ∈ 𝒲 := by
  have pred : realOD E D P V = point E (odForm P V) Fin.elim0 :=
    funext fun t => propext (odSpec C V t).symm
  unfold W at pairs ⊢
  rw [pred] at cl hf pairs ⊢
  refine HOD.join C.H (cl f hf) ?_
  intro z hz
  obtain ⟨i,hi,x,hx,k⟩ := pairs z hz
  exact HOD.orderedPair C.H cl hi hx k

include G in
theorem ambientPath (ac : Core.satisfies E Core.choiceAx default)
    (d : Core.transitiveClass E 𝒲) (re : ∀ r, setIncl E r o → r ∈ 𝒲)
    (cl : ∀ x, definedFrom E (realOD E D P V) x → realOD E D P V x)
    {X R a : M} (Xw : X ∈ 𝒲) (Rw : R ∈ 𝒲) (h : SerialOn E X R) (ha : E a X) :
    ∃ f ∈ 𝒲, graphOn E f o ∧ (∃ i, E i o ∧ voidSet E i ∧ graphValue E f i a) ∧
      ∀ i, E i o → ∃ m, E m o ∧ nextSet E i m ∧
        ∃ x, E x X ∧ ∃ y, E y X ∧ graphValue E f i x ∧ graphValue E f m y ∧ graphValue E R x y := by
  obtain ⟨S,hs,k⟩ := restrictRelation C G R X h (fun _ hx => memberOD C (d _ _ hx Xw))
  obtain ⟨f,hf,start,steps⟩ :=
    dcReal.mp (acImpliesDC E C.H ac) o C.ho X S ⟨⟨a,ha⟩,hs⟩ a ha
  obtain ⟨z,hz,data⟩ := record C ac R f (by
    intro i hi
    obtain ⟨m,_,n,x,_,y,_,l,t,g⟩ := steps i hi
    obtain ⟨r,b⟩ := k x y g
    exact ⟨r,m,x,y,n,l,t,b⟩)
  have ow := re o (fun _ => id)
  obtain ⟨i,_,hi,u⟩ := start
  have od := pathOD C G hf ⟨i,hi,u⟩ data (memberOD C ow) (memberOD C Rw)
    (memberOD C (d _ _ ha Xw)) (memberOD C (re z hz))
  refine ⟨f,graphMember C cl od ?_,hf,⟨i,((hf.1.1 i).mpr ⟨_,u⟩),hi,u⟩,?_⟩
  · intro p hp
    obtain ⟨j,hj,x,hx⟩ := hf.2 p hp
    obtain ⟨_,_,_,y,hy,_,_,l,_⟩ := steps j hj
    have eq := valEq hf ⟨p,hp,hx⟩ l
    subst y
    exact ⟨j,d _ _ hj ow,x,d _ _ hy Xw,hx⟩
  · intro j hj
    obtain ⟨m,hm,n,x,hx,y,hy,l,t,g⟩ := steps j hj
    obtain ⟨r,b⟩ := k x y g
    exact ⟨m,hm,n,x,hx,y,hy,l,t,b.1⟩

include G in
theorem insideDC (ac : Core.satisfies E Core.choiceAx default)
    (inner : Core.innerModel E Core.ZF 𝒲) (re : ∀ r, setIncl E r o → r ∈ 𝒲)
    (cl : ∀ x, definedFrom E (realOD E D P V) x → realOD E D P V x) :
    Core.inside E 𝒲 Core.dependentChoiceAx default := by
  have : Nonempty 𝒲 := ⟨⟨o,re o (fun _ => id)⟩⟩
  have d : Absolute.Down E 𝒲 := inner.1
  have H : modelsZF (Absolute.sub E 𝒲) := inner.2.2
  change Core.satisfies (Absolute.sub E 𝒲) Core.dependentChoiceAx default
  apply dcReal.mpr
  rintro w hw X R ⟨_,h⟩ a ha
  have up := Absolute.omegaUp C.H d hw (fun i hi =>
    ((omegaOrder _ H w hw).2 i hi).2.2.1)
  have eq : w.val = o := extSet C.H fun i =>
    ⟨up.2 o C.ho.1 i,C.ho.2 _ up.1 i⟩
  have serial : SerialOn E X.val R.val := by
    constructor
    · intro z hz
      obtain ⟨x,hx,y,hy,k⟩ := h.1 ⟨z,d _ _ hz R.property⟩ hz
      exact ⟨x.val,hx,y.val,hy,Absolute.pairUp d k⟩
    · intro x hx
      let b : 𝒲 := ⟨x,d _ _ hx X.property⟩
      obtain ⟨y,hy,k⟩ := h.2 b hx
      exact ⟨y.val,hy,(Absolute.valueIff d R b y).mp k⟩
  obtain ⟨f,hf,onF,start,steps⟩ :=
    ambientPath C G ac inner.1 re cl X.property R.property serial (a := a.val) ha
  rw [← eq] at onF
  let F : 𝒲 := ⟨f,hf⟩
  refine ⟨F,(Absolute.graphIff d F w).mpr onF,?_,?_⟩
  · obtain ⟨i,hi,vi,l⟩ := start
    rw [← eq] at hi
    let b : 𝒲 := ⟨i,d _ _ hi w.property⟩
    exact ⟨b,hi,fun t => vi t.val,(Absolute.valueIff d F b a).mpr l⟩
  · intro i hi
    obtain ⟨m,hm,n,x,hx,y,hy,l,t,g⟩ := steps i.val ((congrArg (E i.val) eq).mp hi)
    rw [← eq] at hm
    let j : 𝒲 := ⟨m,d _ _ hm w.property⟩
    let b : 𝒲 := ⟨x,d _ _ hx X.property⟩
    let c : 𝒲 := ⟨y,d _ _ hy X.property⟩
    exact ⟨j,hm,fun s => (n s.val).trans (or_congr Iff.rfl Subtype.val_inj),
      b,hx,c,hy,(Absolute.valueIff d F i b).mpr l,(Absolute.valueIff d F j c).mpr t,
      (Absolute.valueIff d R b c).mpr g⟩

omit C in
theorem model : Expected.model.{u} := by
  obtain ⟨rank,V,h⟩ := Hereditary.model.{u}
  refine ⟨rank,V,?_⟩
  intro M _ E H
  have zf : modelsZF E := fun σ hσ => H σ (Set.mem_insert_of_mem _ hσ)
  have ac : Core.satisfies E Core.choiceAx default := H _ (Set.mem_insert _ _)
  obtain ⟨G,k⟩ := h E zf
  refine ⟨G,?_⟩
  intro o D P C
  obtain ⟨inner,re,_,cl⟩ := k D P C
  refine ⟨⟨inner.1,inner.2.1,?_⟩,re⟩
  intro σ hσ
  rcases Set.mem_insert_iff.mp hσ with rfl|mem
  · exact insideDC C G ac inner re cl
  · exact inner.2.2 σ mem

end PC2D1.FND06.InnerDC
