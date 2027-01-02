import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Bernstein
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.LevelCertificates
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.BernsteinOrder
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.BernsteinTrees
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.BernsteinHistory
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND06.Bernstein
open JointFoundations.FND02 JointFoundations.FND02.Core
open Core.Absolute Core.Canonical Core.Constructible Core.Omega Core.Truth Codes
open PC2D1.FND06.Constructible CountableLevels
open private boundedOrder from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Constructible
universe u
variable {M : Type u} {D : M → Prop} {R : M → M → Prop}
  {good : M → Prop} {path : M → M → Prop} {p q : Picks M}

/-- No induction on an external presentation of the model order is needed. -/
theorem pickedColors (cmp : ∀ x, D x → ∀ y, D y → x = y ∨ R x y ∨ R y x)
    (run : ∀ t, D t → Step D R good path p t)
    {t : M} (dt : D t) (ht : good t) :
    ∀ b, ∃ x, path t x ∧ Color D p b x := by
  obtain ⟨x,y,hx,hy,hf,hg⟩ := (run t dt).1 ht
  intro b
  cases b with
  | true => exact ⟨y,hy.1.1.2,hy.1.1.1.1,iff_of_true ⟨t,dt,(hg y).mpr rfl⟩ rfl⟩
  | false =>
    refine ⟨x,hx.1.2,hx.1.1.1,iff_of_false ?_ (by decide)⟩
    rintro ⟨s,ds,hs⟩
    rcases cmp s ds t dt with rfl | l | l
    · exact hy.1.2 ((hg x).mp hs).symm
    · exact hx.1.1.2.2 s ds l true hs
    · by_cases h : good s
      · obtain ⟨a,b,_,hb,_,eq⟩ := (run s ds).1 h
        obtain rfl := (eq x).mp hs
        exact hb.1.1.1.2.2 t dt l false ((hf x).mpr rfl)
      · exact (run s ds).2 h true x hs

theorem stepUnique (cmp : ∀ x, D x → ∀ y, D y → x = y ∨ R x y ∨ R y x)
    {t : M} (hp : Step D R good path p t) (hq : Step D R good path q t)
    (prior : ∀ s, D s → R s t → ∀ b x, p b s x ↔ q b s x) :
    ∀ b x, p b t x ↔ q b t x := by
  have eq (x) : Free D R p t x ↔ Free D R q t x := by
    unfold Free
    exact and_congr_right' (and_congr_right' (forall_congr' fun s =>
      forall_congr' fun ds => forall_congr' fun l => forall_congr' fun b =>
        not_congr (prior s ds l b x)))
  by_cases h : good t
  · obtain ⟨x,y,hx,hy,hf,hg⟩ := hp.1 h
    obtain ⟨a,b,ha,hb,hi,hj⟩ := hq.1 h
    simp only [First,eq] at hx hy
    have e : x = a := by
      rcases cmp x hx.1.1.1 a ha.1.1.1 with e | l | l
      · exact e
      · exact (ha.2 x hx.1 l).elim
      · exact (hx.2 a ha.1 l).elim
    subst a
    have e : y = b := by
      rcases cmp y hy.1.1.1.1 b hb.1.1.1.1 with e | l | l
      · exact e
      · exact (hb.2 y hy.1 l).elim
      · exact (hy.2 b hb.1 l).elim
    subst b
    rintro (_|_) z
    · exact (hf z).trans (hi z).symm
    · exact (hg z).trans (hj z).symm
  · exact fun b x => iff_of_false (hp.2 h b x) (hq.2 h b x)

variable [Nonempty M] {E : M → M → Prop} {o r : M}
  {P : Programs} {ord c : Form (Fin 3)}

theorem realWell (H : modelsZF E) {B : Machine E o} (ctx : Context B P)
    (cov : ∀ x, x ∈ relativeL E P r) (W : Laws E P true r ord c)
    (O : RealOrder E o r c) :
    ∃ A, (∀ x, E x A ↔ setIncl E x o) ∧ Well E A (At E true r c) := by
  obtain ⟨A,_,_,hA,_⟩ := O
  exact ⟨A,hA,boundedOrder H (hierarchyLaws ctx false true r) W A (fun x _ => cov x)⟩

open Reflection
open Trees (separate eqD nextD voidD graphOnD prefixD nearbyD natInd prefixTotal decodePrefix)

theorem graphDef (E : M → M → Prop) (f : M) {α : Type} (x y : α) :
    Reflection.D E (fun s => graphValue E f (s x) (s y)) := by
  refine ⟨Fin 3,inferInstance,Core.eval 0 1 2,![.inr f,.inl x,.inl y],fun s => ?_⟩
  exact (graphFormulas E (Sum.elim s id ∘ ![.inr f,.inl x,.inl y]) 0 1 2).2.1

theorem graphAgreement (E : M → M → Prop) (f g : M) :
    Reflection.D E (fun s : Unit → M => ∀ x, graphValue E f (s ()) x ↔ graphValue E g (s ()) x) := by
  apply Reflection.D.all
  have a := graphDef E f (some ()) none
  have b := graphDef E g (some ()) none
  exact ((a.imp b).and (b.imp a)).cong fun _ => iff_iff_implies_and_implies.symm

theorem colorsExist (H : modelsZF E) {A : M} (dom : ∀ x, E x A ↔ D x) (f : Bool → M) :
    ∃ C : Bool → M, ∀ b x, E x (C b) ↔ Color D (fun i => graphValue E (f i)) b x := by
  let hit := fun x => ∃ t, D t ∧ graphValue E (f true) t x
  have d : Reflection.D E (fun s : Unit → M => hit (s ())) := by
    unfold hit
    apply Reflection.D.ex
    have h : Reflection.D E (fun v : Option Unit → M => D (v none)) :=
      ((Reflection.D.mem E true false).sub (fun b => if b then .inl none else .inr A)).cong
        fun v => dom (v none)
    exact h.and (graphDef E (f true) none (some ()))
  obtain ⟨a,ha⟩ := separate H A hit d
  obtain ⟨b,hb⟩ := separate H A (fun x => ¬ hit x) d.neg
  refine ⟨fun i => if i then a else b,?_⟩
  intro i x
  cases i
  · exact (hb x).trans (and_congr (dom x) (by simp [hit]))
  · exact (ha x).trans (and_congr (dom x) (by simp [hit]))

omit [Nonempty M] in
/-- Querying just the history through x suffices, even for a path chosen
strictly ahead of its own stage. -/
theorem colorThrough (cmp : ∀ x, D x → ∀ y, D y → x = y ∨ R x y ∨ R y x)
    (run : ∀ t, D t → Step D R good path p t) (b : Bool) {x} (dx : D x) :
    Color D p b x ↔ ((∃ t, D t ∧ (R t x ∨ t = x) ∧ p true t x) ↔ b = true) := by
  rw [Color, and_iff_right dx]
  refine iff_congr ?_ Iff.rfl
  constructor
  · rintro ⟨t,dt,h⟩
    refine ⟨t,dt,?_,h⟩
    rcases cmp t dt x dx with e|l|l
    · exact .inr e
    · exact .inl l
    by_cases ht : good t
    · obtain ⟨a,y,_,hy,_,eq⟩ := (run t dt).1 ht
      exact (hy.1.1.1.2.1 ((eq x).mp h ▸ l)).elim
    · exact ((run t dt).2 ht true x h).elim
  · rintro ⟨t,dt,_,h⟩
    exact ⟨t,dt,h⟩

def CodesPerfect (E : M → M → Prop) (o : M) :=
  ∀ K, ClosedPerfect E o (fun x => E x K) →
    ∃ t, setIncl E t o ∧ Good E o t ∧ ∀ x, setIncl E x o → Path E o t x → E x K

def HasRun (E : M → M → Prop) (o : M) (R : M → M → Prop) :=
  ∃ h : Bool → M, ∀ t, setIncl E t o →
    Step (fun x => setIncl E x o) R (Good E o) (Path E o) (fun b => graphValue E (h b)) t

def Checks (E : M → M → Prop) (o : M) (P : Programs) (r : M) (R : M → M → Prop)
    (test : Bool → Test) :=
  ∀ h : Bool → M, (∀ t, setIncl E t o →
    Step (fun x => setIncl E x o) R (Good E o) (Path E o) (fun b => graphValue E (h b)) t) →
    ∀ b x, setIncl E x o →
    let right := ((∃ t, setIncl E t o ∧ (R t x ∨ t = x) ∧ graphValue E (h true) t x) ↔ b = true)
    (right → ∃ d f g a, Binary E o d ∧ Binary E o f ∧ Binary E o g ∧
      Binary E o a ∧ Matrix E o (test b) r x d f g a) ∧
    ∀ d f g a, Binary E o d → Binary E o f → Binary E o g → Binary E o a →
      Matrix E o (test b) r x d f g a → right ∧ Record E o P r R
        (fun i => graphValue E (h i)) x d f g

theorem assemble (H : modelsZF E) {A : M} (dom : ∀ x, E x A ↔ setIncl E x o)
    (W : Well E A R) (trees : CodesPerfect E o) (existsRun : HasRun E o R)
    {test : Bool → Test} (cert : Checks E o P r R test) : Result E o P r R test := by
  obtain ⟨h,run⟩ := existsRun
  obtain ⟨C,hC⟩ := colorsExist H dom h
  have cmp := fun x hx y hy => W.2.2.1 x ((dom x).mpr hx) y ((dom y).mpr hy)
  refine ⟨h,C,run,hC,?_,?_⟩
  · intro K hK b
    obtain ⟨t,dt,gt,inc⟩ := trees K hK
    obtain ⟨x,hx,col⟩ := pickedColors cmp run dt gt b
    exact ⟨x,inc x col.1 hx,(hC b x).mpr col⟩
  · intro b x dx
    obtain ⟨complete,sound⟩ := cert h run b x dx
    have eq := (hC b x).trans (colorThrough cmp run b dx)
    refine ⟨⟨fun hx => complete (eq.mp hx),?_⟩,fun d f g a hd hf hg ha m =>
      (sound d f g a hd hf hg ha m).2⟩
    rintro ⟨d,f,g,a,hd,hf,hg,ha,m⟩
    exact eq.mpr (sound d f g a hd hf hg ha m).1

/-- Remaining construction inside a model which already satisfies V=L[r].
The test syntax must be chosen uniformly before the model is supplied. -/
def Internal.{v} (P : Programs) (ord c : Form (Fin 3)) (test : Bool → Test) : Prop :=
  ∀ {N : Type v} [Nonempty N] (F : N → N → Prop), modelsZF F →
    Core.satisfies F Core.choiceAx default →
    ∀ w a, ∀ B : Machine F w, Context B P → B.codeSets → setIncl F a w →
    (∀ x, x ∈ relativeL F P a) → Laws F P true a ord c →
    StageBounds F P w a → RealStages F P w a → RealOrder F w a c →
    CodesPerfect F w ∧ HasRun F w (At F true a c) ∧ Checks F w P a (At F true a c) test

theorem reduceToInternal
    (build : ∀ P ord c, ∃ test, Internal.{u} P ord c test) :
    Expected.bernstein.{u} := by
  obtain ⟨P,T,q,c,hT,H⟩ := LevelCertificates.internal.{u}
  obtain ⟨test,ht⟩ := build P q c
  refine ⟨P,q,c,test,?_⟩
  intro N _ F Z w hw a ha
  obtain ⟨agree,step⟩ := H F Z
  obtain ⟨K,_,_,ne,v,r,hv,hr,I⟩ := step w hw a ha
  let S := relativeL F P a
  let J := sub F S
  have ZJ : modelsZF J := fun σ h => K.2.2 σ ((memZFC σ).mpr (.inr h))
  have ac : Core.satisfies J Core.choiceAx default :=
    K.2.2 _ ((memZFC _).mpr (.inl rfl))
  obtain ⟨m,hm,_,_,⟨B,l,rep,codes,L,syn,_⟩,_⟩ :=
    agree S K.1 (fun σ h => ZJ σ (hT h))
  have e : m = v :=
    (extensionalitySemantics J).mp (ZJ _ (by simp [memZF])) _ _ fun x =>
      ⟨hm.2 v I.1.1 x,I.1.2 m hm.1 x⟩
  subst m
  refine ⟨K,?_,ne,v,r,hv,hr,I,?_⟩
  · rw [← hv]
    exact ⟨B,l,rep,codes⟩
  obtain ⟨_,dr,cov,W,bounds,stages,O⟩ := I
  have ctx : Context L P := ⟨ZJ,hm,syn.1,syn.2.1⟩
  obtain ⟨A,dom,well⟩ := realWell ZJ ctx cov W O
  obtain ⟨trees,run,cert⟩ := ht J ZJ ac v r L ctx syn.2.2.1 dr cov W bounds stages O
  exact assemble ZJ dom well trees run cert

local macro "proveDef" : tactic => `(tactic|
  (repeat' first
    | with_reducible apply Reflection.D.and
    | with_reducible apply Reflection.D.ex
    | with_reducible apply Reflection.D.all
    | with_reducible apply Reflection.D.neg
    | with_reducible apply Reflection.D.imp
    | with_reducible apply Reflection.D.mem
    | with_reducible apply nextD
    | with_reducible apply eqD
    | with_reducible apply voidD
    | with_reducible apply graphOnD
    | with_reducible apply Reflection.graphD
    | dsimp only [Function.comp_apply]))

theorem prefixTree (H : modelsZF E) (o K : M) :
    ∃ t, ∀ k, E k t ↔ E k o ∧ ∃ x, E x K ∧ ∃ n, E n o ∧ Prefix E x n k := by
  apply separate H o
  apply Reflection.D.ex
  apply Reflection.D.and
  · exact (Reflection.D.mem E true false).sub (fun b => if b then .inl none else .inr K)
  apply Reflection.D.ex
  apply Reflection.D.and
  · exact (Reflection.D.mem E true false).sub (fun b => if b then .inl none else .inr o)
  exact prefixD E (some none) none (some (some ()))

theorem codesPerfect (H : modelsZF E)
    (total : ∀ x, setIncl E x o → ∀ n, E n o → ∃ k, E k o ∧ Prefix E x n k)
    (decode : ∀ x y n m k, setIncl E x o → setIncl E y o → E n o → E m o →
      Prefix E x n k → Prefix E y m k → Nearby E x y n) : CodesPerfect E o := by
  intro K h
  obtain ⟨t,ht⟩ := prefixTree H o K
  have branch (x) (hx : E x K) : Path E o t x := by
    intro n hn
    obtain ⟨k,hk,p⟩ := total x (h.2.1 x hx) n hn
    exact ⟨k,p,(ht k).mpr ⟨hk,x,hx,n,hn,p⟩⟩
  have inc (x) (dx : setIncl E x o) (p : Path E o t x) : E x K := by
    apply h.2.2.1 x dx
    intro n hn
    obtain ⟨k,hk,e⟩ := p n hn
    obtain ⟨_,y,hy,m,hm,py⟩ := (ht k).mp e
    exact ⟨y,hy,decode x y n m k dx (h.2.1 y hy) hn hm hk py⟩
  refine ⟨t,fun k hk => ((ht k).mp hk).1,⟨?_,?_⟩,inc⟩
  · have eq : (fun x => setIncl E x o ∧ Path E o t x) = (fun x => E x K) :=
      funext fun x => propext ⟨fun hx => inc x hx.1 hx.2,fun hx => ⟨h.2.1 x hx,branch x hx⟩⟩
    rw [eq]
    exact h
  · intro k hk
    obtain ⟨_,x,hx,n,hn,p⟩ := (ht k).mp hk
    exact ⟨x,n,h.2.1 x hx,branch x hx,hn,p⟩

omit [Nonempty M] in
/-- A level need not have all the paths. For a proposed least path in
the level, it suffices that every smaller real belongs to that level. -/
theorem liftStep {B : M → Prop} (inc : ∀ x, B x → D x)
    (down : ∀ x, B x → ∀ y, D y → R y x → B y)
    {t : M} (bt : B t) (s : Step B R good path p t) :
    Step D R good path p t := by
  have free (z) (bz : B z) : Free B R p t z ↔ Free D R p t z :=
    ⟨fun h => ⟨inc z bz,h.2.1,fun i hi l => h.2.2 i (down t bt i hi l) l⟩,
     fun h => ⟨bz,h.2.1,fun i hi => h.2.2 i (inc i hi)⟩⟩
  refine ⟨?_,s.2⟩
  intro h
  obtain ⟨x,y,hx,hy,hf,hg⟩ := s.1 h
  have bx := hx.1.1.1
  have by' := hy.1.1.1.1
  refine ⟨x,y,⟨⟨(free x bx).mp hx.1.1,hx.1.2⟩,?_⟩,
    ⟨⟨⟨(free y by').mp hy.1.1.1,hy.1.1.2⟩,hy.1.2⟩,?_⟩,hf,hg⟩
  · intro z hz l
    exact hx.2 z ⟨(free z (down x bx z hz.1.1 l)).mpr hz.1,hz.2⟩ l
  · intro z hz l
    exact hy.2 z ⟨⟨(free z (down y by' z hz.1.1.1 l)).mpr hz.1.1,hz.1.2⟩,hz.2⟩ l

/-- Compare a recorded history on an internal initial segment U with
a full run on A. The segment of stages U and the larger segment B of
candidate paths can have different endpoints. -/
theorem historyUnique (H : modelsZF E) {A U : M} (W : Well E A R)
    (dom : ∀ x, E x A ↔ D x) {B : M → Prop}
    (inc : ∀ x, B x → D x) (down : ∀ x, B x → ∀ y, D y → R y x → B y)
    (small : ∀ x, E x U → B x)
    (initial : ∀ x, E x U → ∀ y, D y → R y x → E y U)
    (f g : Bool → M)
    (hp : ∀ t, E t U → Step B R good path (fun b => graphValue E (f b)) t)
    (hq : ∀ t, D t → Step D R good path (fun b => graphValue E (g b)) t) :
    ∀ t, E t U → ∀ b x, graphValue E (f b) t x ↔ graphValue E (g b) t x := by
  let Q := fun t => ∀ b x, graphValue E (f b) t x ↔ graphValue E (g b) t x
  have d : Reflection.D E (fun s : Unit → M => Q (s ())) := by
    apply ((graphAgreement E (f false) (g false)).and (graphAgreement E (f true) (g true))).cong
    intro s
    exact ⟨fun h b => by cases b <;> [exact h.1;exact h.2],fun h => ⟨h false,h true⟩⟩
  obtain ⟨V,hV⟩ := separate H U (fun t => ¬ Q t) d.neg
  intro t ht
  change Q t
  by_contra bad
  have sub : setIncl E V A := fun x hx =>
    (dom x).mpr (inc x (small x ((hV x).mp hx).1))
  obtain ⟨s,hs,ls⟩ := W.1 V sub ⟨t,(hV t).mpr ⟨ht,bad⟩⟩
  obtain ⟨us,ne⟩ := (hV s).mp hs
  have bs := small s us
  apply ne
  apply stepUnique (fun x hx y hy => W.2.2.1 x ((dom x).mpr hx) y ((dom y).mpr hy))
    (liftStep inc down bs (hp s us)) (hq s (inc s bs))
  intro i hi l
  exact Classical.byContradiction fun n => ls i ((hV i).mpr ⟨initial s us i hi l,n⟩) l

/-- Separate the set of disagreements, so the minimum is taken internally. -/
theorem runUnique (H : modelsZF E) {A : M} (W : Well E A R)
    (dom : ∀ x, E x A ↔ D x) (f g : Bool → M)
    (hp : ∀ t, D t → Step D R good path (fun b => graphValue E (f b)) t)
    (hq : ∀ t, D t → Step D R good path (fun b => graphValue E (g b)) t) :
    ∀ t, D t → ∀ b x, graphValue E (f b) t x ↔ graphValue E (g b) t x := by
  intro t dt
  exact historyUnique H W dom (B := D) (fun _ => id) (fun _ _ _ hy _ => hy)
    (fun x => (dom x).mp) (fun _ _ y hy _ => (dom y).mpr hy) f g
    (fun t ht => hp t ((dom t).mp ht)) hq t ((dom t).mpr dt)

theorem levelDown (H : modelsZF E) (L : Laws E P true r ord c)
    {i m : M} (oi : isOrdSet E i) (lev : level E P false true r i m)
    {x y} (hx : E x m) (l : At E true r c y x) : E y m := by
  obtain ⟨w,hw,_⟩ := L.1 i oi
  obtain ⟨z,hz,hp⟩ := (L.2.2.2.1 i m w lev hw x hx y).mp l
  obtain ⟨a,ha,b,_,hp'⟩ := ((L.2.1 i w hw).2 m lev).1 z hz
  exact ((pairEquality E H y x a b z z hp hp').mp rfl).1.symm ▸ ha

theorem canonicalHistory (H : modelsZF E) (L : Laws E P true r ord c)
    {i m A : M} (oi : isOrdSet E i) (lev : level E P false true r i m)
    (dom : ∀ x, E x A ↔ setIncl E x o) (W : Well E A (At E true r c))
    {x} (dx : setIncl E x o) (xm : E x m)
    (f g : Bool → M)
    (localRun : ∀ t, setIncl E t o → At E true r c t x ∨ t = x →
      Step (fun z => setIncl E z o ∧ E z m) (At E true r c) (Good E o) (Path E o)
        (fun b => graphValue E (f b)) t)
    (run : ∀ t, setIncl E t o → Step (fun z => setIncl E z o) (At E true r c)
      (Good E o) (Path E o) (fun b => graphValue E (g b)) t) :
    ∀ t, setIncl E t o → At E true r c t x ∨ t = x →
      ∀ b z, graphValue E (f b) t z ↔ graphValue E (g b) t z := by
  obtain ⟨d,hd⟩ := L.2.2.2.2 x
  have defn : Reflection.D E (fun s : Unit → M => At E true r c (s ()) x ∨ s () = x) := by
    have a : Reflection.D E (fun s : Unit → M => E (s ()) d) :=
      (Reflection.D.mem E true false).sub (fun b => if b then .inl () else .inr d)
    have e : Reflection.D E (fun s : Unit → M => s () = x) :=
      (eqD E true false).sub (fun b => if b then .inl () else .inr x)
    exact (a.neg.imp e).cong fun s => by rw [hd]; tauto
  obtain ⟨U,hU⟩ := separate H A (fun t => At E true r c t x ∨ t = x) defn
  have small : ∀ t, E t U → setIncl E t o ∧ E t m := by
    intro t ht
    obtain ⟨dt,l⟩ := (hU t).mp ht
    exact ⟨(dom t).mp dt,l.elim (levelDown H L oi lev xm) (fun e => e.symm ▸ xm)⟩
  have initial : ∀ t, E t U → ∀ y, setIncl E y o → At E true r c y t → E y U := by
    intro t ht y hy l
    obtain ⟨dt,e⟩ := (hU t).mp ht
    refine (hU y).mpr ⟨(dom y).mpr hy,.inl ?_⟩
    rcases e with k | rfl
    · exact W.2.2.2 y ((dom y).mpr hy) t dt x ((dom x).mpr dx) l k
    · exact l
  intro t ht lt
  exact historyUnique H W dom (B := fun z => setIncl E z o ∧ E z m)
    (fun _ h => h.1) (fun _ h _ hy l => ⟨hy,levelDown H L oi lev h.2 l⟩)
    small initial f g (fun i hi => localRun i (small i hi).1 ((hU i).mp hi).2) run t
    ((hU t).mpr ⟨(dom t).mpr ht,lt⟩)

open private nextEq voidEq naturalFacts restrOn comparable noLoop
  from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

theorem perfectTreeCodes (H : modelsZF E) (ho : leastInductive E o) : CodesPerfect E o :=
  codesPerfect H (fun x _ => prefixTotal H ho x)
    (fun x y n m k _ _ hn hm p q => (decodePrefix H ho n hn m x y k hm p q).2)


section Selection
variable (E : M → M → Prop) {α : Type}

def Branch (o t x : M) := setIncl E x o ∧ Path E o t x

def Row (f t : M) (b : Bool) (x : M) :=
  ∃ w y, graphValue E f t w ∧
    (if b then kuratowski E y x w else kuratowski E x y w)

def Available (o t f x : M) :=
  Branch E o t x ∧ ¬ (∃ w, graphValue E f x w) ∧
    ∀ s, ¬ Row E f s false x ∧ ¬ Row E f s true x

def Pick (o r t f a b : M) :=
  First (graphValue E r) (Available E o t f) a ∧
  First (graphValue E r) (fun z => Available E o t f z ∧ z ≠ a) b

def Assign (o r t f w : M) :=
  (Good E o t → ∃ a b, Pick E o r t f a b ∧ kuratowski E a b w) ∧
  (¬ Good E o t → voidSet E w)

theorem pairD (x y z : α) : Reflection.D E (fun s => kuratowski E (s x) (s y) (s z)) := by
  refine ⟨Fin 3,inferInstance,Core.pair 0 1 2,![.inl x,.inl y,.inl z],fun s => ?_⟩
  exact (graphFormulas E (Sum.elim s id ∘ ![.inl x,.inl y,.inl z]) 0 1 2).1

theorem inclD (x o : α) : Reflection.D E (fun s => setIncl E (s x) (s o)) := by
  unfold setIncl
  proveDef

theorem pathD (o t x : α) : Reflection.D E (fun s => Path E (s o) (s t) (s x)) := by
  unfold Path
  proveDef
  all_goals apply prefixD

theorem branchD (o t x : α) : Reflection.D E (fun s => Branch E (s o) (s t) (s x)) :=
  (inclD E x o).and (pathD E o t x)

theorem goodD (o t : α) : Reflection.D E (fun s => Good E (s o) (s t)) := by
  change Reflection.D E (fun s => ClosedPerfect E (s o) (Branch E (s o) (s t)) ∧ _)
  unfold ClosedPerfect
  simp only [ne_eq]
  proveDef
  all_goals first | apply branchD | apply nearbyD | apply pathD | apply inclD | apply prefixD

theorem rowD (f t : α) (b : Bool) (x : α) :
    Reflection.D E (fun s => Row E (s f) (s t) b (s x)) := by
  cases b <;> simp only [Row, Bool.false_eq_true, ite_false, ite_true] <;> proveDef
  all_goals apply pairD

theorem availableD (o t f x : α) :
    Reflection.D E (fun s => Available E (s o) (s t) (s f) (s x)) := by
  unfold Available
  proveDef
  all_goals first | apply branchD | apply rowD

theorem pickD (o r t f a b : α) :
    Reflection.D E (fun s => Pick E (s o) (s r) (s t) (s f) (s a) (s b)) := by
  simp only [Pick, First, ne_eq]
  proveDef
  all_goals apply availableD

theorem assignD (o r t f w : α) :
    Reflection.D E (fun s => Assign E (s o) (s r) (s t) (s f) (s w)) := by
  unfold Assign
  proveDef
  all_goals first | apply pickD | apply goodD | apply pairD

end Selection

open Core.Recursion
theorem asRule {Q : M → M → M → Prop}
    (h : Reflection.D E (fun s : Fin 3 → M => Q (s 0) (s 1) (s 2))) :
    ∃ (n : ℕ) (p : Rule n) (v : Fin n → M), ∀ x g y, ruleValue E p v x g y ↔ Q x g y := by
  classical
  obtain ⟨ι,i,p,f,h⟩ := h
  let _ := Core.interpret E
  let _ := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  let v : ι → M := fun j => (f j).elim (fun _ => Classical.arbitrary M) id
  let k : ι → Option (Option (Option (Fin (Fintype.card ι)))) :=
    fun j => (f j).elim (![some (some none),some none,none]) (fun _ => some (some (some (e j))))
  refine ⟨_,FirstOrder.Language.Formula.relabel k p,v ∘ e.symm,fun x g y =>
    FirstOrder.Language.Formula.realize_relabel.trans ?_⟩
  refine Iff.trans ?_ (h ![x,g,y])
  apply iff_of_eq
  unfold JointFoundations.FND02.satisfies
  congr 1
  funext j
  simp only [Function.comp_apply,k,Option.elim]
  cases hj : f j with
  | inl b => fin_cases b <;> rfl
  | inr a => simp [v,hj]


def Fresh (E : M → M → Prop) (o : M) :=
  ∀ t, setIncl E t o → Good E o t → ∀ B, injectsInto E B o →
    ∀ f, graphOn E f B → ∀ a, ∃ x, Available E o t f x ∧ x ≠ a

theorem leastOf (H : modelsZF E) {A : M} (W : Well E A R) {Q : M → Prop}
    (d : Reflection.D E (fun s : Unit → M => Q (s ())))
    (bound : ∀ x, Q x → E x A) (ex : ∃ x, Q x) :
    ∃! x, First R Q x := by
  obtain ⟨B,hB⟩ := separate H A Q d
  have mem (x) : E x B ↔ Q x := (hB x).trans (and_iff_right_of_imp (bound x))
  obtain ⟨x,hx⟩ := ex
  obtain ⟨a,ha,least⟩ := W.1 B (fun i h => ((hB i).mp h).1) ⟨x,(mem x).mpr hx⟩
  have pa := (mem a).mp ha
  refine ⟨a,⟨pa,fun y hy => least y ((mem y).mpr hy)⟩,?_⟩
  intro y hy
  rcases W.2.2.1 y (bound y hy.1) a (bound a pa) with e|l|l
  · exact e
  · exact (least y ((mem y).mpr hy.1) l).elim
  · exact (hy.2 a pa l).elim

theorem assignTotal (H : modelsZF E) (ho : leastInductive E o)
    {A : M} (dom : ∀ x, E x A ↔ setIncl E x o) (W : Well E A (graphValue E r))
    (fresh : Fresh E o) {t B f : M} (ht : E t A) (small : injectsInto E B o)
    (gf : graphOn E f B) : ∃! w, Assign E o r t f w := by
  by_cases h : Good E o t
  · have ex := fresh t ((dom t).mp ht) h B small f gf
    have d : Reflection.D E (fun s : Unit → M => Available E o t f (s ())) :=
      (availableD E (0 : Fin 4) 1 2 3).sub ![.inr o,.inr t,.inr f,.inl ()]
    have bd (x) (hx : Available E o t f x) := (dom x).mpr hx.1.1
    obtain ⟨x,hx,_⟩ := ex t
    obtain ⟨a,ha,ua⟩ := leastOf H W d bd ⟨x,hx⟩
    have da : Reflection.D E (fun s : Unit → M => s () ≠ a) :=
      ((eqD E true false).sub (fun i => if i then .inl () else .inr a)).neg
    obtain ⟨b,hb,ub⟩ := leastOf H W (Q := fun x => Available E o t f x ∧ x ≠ a)
      (d.and da) (fun y hy => bd y hy.1) (ex a)
    obtain ⟨w,hw,uw⟩ := pairExists E H a b
    refine ⟨w,⟨fun _ => ⟨a,b,⟨ha,hb⟩,hw⟩,fun nh => (nh h).elim⟩,?_⟩
    intro z hz
    obtain ⟨a',b',⟨la,lb⟩,pair⟩ := hz.1 h
    rw [ua a' la] at lb pair
    rw [ub b' lb] at pair
    exact uw z pair
  · obtain ⟨z,_,hz⟩ := ho.1.1
    exact ⟨z,⟨fun ht' => (h ht').elim,fun _ => hz⟩,fun y hy => voidEq H (hy.2 h) hz⟩

theorem selectionRun (H : modelsZF E) (ho : leastInductive E o)
    {A : M} (dom : ∀ x, E x A ↔ setIncl E x o) (W : Well E A (graphValue E r))
    (fresh : Fresh E o) (small : ∀ t, E t A → ∀ B, predecessors E A r t B → injectsInto E B o) :
    ∃ f, graphOn E f A ∧ ∀ t, E t A → ∃ B, predecessors E A r t B ∧
      ∃ g, isRestriction E f B g ∧ ∃ w, graphValue E f t w ∧ Assign E o r t g w := by
  have d : Reflection.D E (fun s : Fin 3 → M => Assign E o r (s 0) (s 1) (s 2)) :=
    (assignD E (0 : Fin 5) 1 2 3 4).sub ![.inr o,.inr r,.inl 0,.inl 1,.inl 2]
  obtain ⟨n,p,v,hp⟩ := asRule (Q := Assign E o r) d
  have total : totalRule E p v A r := by
    intro t ht B hB g gg
    simp only [hp]
    exact assignTotal H ho dom W fresh ht (small t ht B hB) gg
  obtain ⟨f,sol,_⟩ := (closureAndSetRecursion E H).2 p v A r W.1 total
  refine ⟨f,sol.2.1,?_⟩
  intro t ht
  obtain ⟨B,hB,g,hg,w,hw,s⟩ := sol.2.2 t ht
  exact ⟨B,hB,g,hg,w,hw,(hp t g w).mp s⟩


theorem relationSet (H : modelsZF E) (A B : M)
    (d : Reflection.D E (fun s : Bool → M => R (s true) (s false))) :
    ∃ f, ∀ x y, graphValue E f x y ↔ E x A ∧ E y B ∧ R x y := by
  obtain ⟨prod,hp,_⟩ := existsProduct E H A B
  let Q := fun z => ∃ x y, kuratowski E x y z ∧ R x y
  have defn : Reflection.D E (fun s : Unit → M => Q (s ())) := by
    unfold Q
    apply Reflection.D.ex
    apply Reflection.D.ex
    exact (pairD E (some none) none (some (some ()))).and
      (d.sub (fun b => if b then .inl (some none) else .inl none))
  obtain ⟨f,hf⟩ := separate H prod Q defn
  refine ⟨f,fun x y => ?_⟩
  constructor
  · rintro ⟨z,hz,pz⟩
    obtain ⟨h,u,v,p,l⟩ := (hf z).mp hz
    obtain ⟨a,ha,b,hb,k⟩ := (hp z).mp h
    obtain ⟨rfl,rfl⟩ := (pairEquality E H x y a b z z pz k).mp rfl
    obtain ⟨rfl,rfl⟩ := (pairEquality E H x y u v z z pz p).mp rfl
    exact ⟨ha,hb,l⟩
  · rintro ⟨hx,hy,l⟩
    obtain ⟨z,hz,_⟩ := pairExists E H x y
    exact ⟨z,(hf z).mpr ⟨(hp z).mpr ⟨x,hx,y,hy,hz⟩,x,y,hz,l⟩,hz⟩

theorem rowPair (H : modelsZF E) {f A t w a b : M}
    (gf : graphOn E f A) (ht : E t A) (val : graphValue E f t w) (pair : kuratowski E a b w) :
    ∀ i x, Row E f t i x ↔ x = if i then b else a := by
  intro i x
  constructor
  · rintro ⟨u,y,h,p⟩
    obtain rfl := (gf.1.2 t ht).unique val h
    cases i
    · exact ((pairEquality E H x y a b w w p pair).mp rfl).1
    · exact ((pairEquality E H y x a b w w p pair).mp rfl).2
  · rintro rfl
    cases i
    · exact ⟨w,b,val,pair⟩
    · exact ⟨w,a,val,pair⟩

omit [Nonempty M] in
theorem rowEmpty {f A t w : M} (gf : graphOn E f A) (ht : E t A)
    (val : graphValue E f t w) (empty : voidSet E w) (i : Bool) (x : M) :
    ¬ Row E f t i x := by
  rintro ⟨u,y,h,p⟩
  obtain rfl := (gf.1.2 t ht).unique val h
  cases i <;> simp only [Bool.false_eq_true, ite_false, ite_true] at p <;>
    obtain ⟨s,_,v,_,k⟩ := p <;> exact empty s ((k s).mpr (.inl rfl))

theorem restrictionValue (H : modelsZF E) {f g B i x : M} (h : isRestriction E f B g) :
    graphValue E g i x ↔ E i B ∧ graphValue E f i x := by
  constructor
  · rintro ⟨z,hz,p⟩
    obtain ⟨k,u,hu,v,q⟩ := (h z).mp hz
    obtain ⟨rfl,rfl⟩ := (pairEquality E H i x u v z z p q).mp rfl
    exact ⟨hu,z,k,p⟩
  · rintro ⟨hi,z,hz,p⟩
    exact ⟨z,(h z).mpr ⟨hz,i,hi,x,p⟩,p⟩

theorem availableIff (H : modelsZF E) {A t f g B : M}
    (dom : ∀ x, E x A ↔ setIncl E x o)
    (order : ∀ x y, E x A → E y A → (graphValue E r x y ↔ R x y))
    (dt : E t A) (gf : graphOn E f A) (pred : predecessors E A r t B)
    (res : isRestriction E f B g) (x : M) :
    Available E o t g x ↔
    Free (fun z => setIncl E z o) R (fun b i => Row E f i b) t x ∧ Path E o t x := by
  have iffB (i) : E i B ↔ setIncl E i o ∧ R i t := by
    rw [pred i, ← dom i]
    exact and_congr_right fun h => order i t h dt
  have row (i b) : Row E g i b x ↔ E i B ∧ Row E f i b x := by
    constructor
    · rintro ⟨w,y,hw,k⟩
      obtain ⟨hi,v⟩ := (restrictionValue H res).mp hw
      exact ⟨hi,w,y,v,k⟩
    · rintro ⟨hi,w,y,hw,k⟩
      exact ⟨w,y,(restrictionValue H res).mpr ⟨hi,hw⟩,k⟩
  constructor
  · rintro ⟨⟨dx,path⟩,notDom,avoid⟩
    refine ⟨⟨dx,?_,?_⟩,path⟩
    · intro l
      obtain ⟨w,v⟩ := (gf.1.1 x).mp ((dom x).mpr dx)
      exact notDom ⟨w,(restrictionValue H res).mpr ⟨(iffB x).mpr ⟨dx,l⟩,v⟩⟩
    · intro i di l b h
      have k := (row i b).mpr ⟨(iffB i).mpr ⟨di,l⟩,h⟩
      cases b with
      | false => exact (avoid i).1 k
      | true => exact (avoid i).2 k
  · rintro ⟨⟨dx,l,avoid⟩,path⟩
    refine ⟨⟨dx,path⟩,?_,fun i => ?_⟩
    · rintro ⟨w,hw⟩
      exact l ((iffB x).mp ((restrictionValue H res).mp hw).1).2
    · have none (b) : ¬ Row E g i b x := by
        intro h
        obtain ⟨hi,k⟩ := (row i b).mp h
        obtain ⟨di,lt⟩ := (iffB i).mp hi
        exact avoid i di lt b k
      exact ⟨none false,none true⟩


theorem runFromFresh (H : modelsZF E) (ho : leastInductive E o)
    {A : M} (dom : ∀ x, E x A ↔ setIncl E x o) (W : Well E A R)
    (defn : Reflection.D E (fun s : Bool → M => R (s true) (s false)))
    (fresh : Fresh E o)
    (small : ∀ t, E t A → ∀ B, (∀ x, E x B → R x t) → injectsInto E B o) :
    HasRun E o R := by
  obtain ⟨w,hw⟩ := relationSet H A A defn
  have ord' (x y) (hx : E x A) (hy : E y A) : graphValue E w x y ↔ R x y :=
    (hw x y).trans (by simp [hx,hy])
  have well : Well E A (graphValue E w) := W.congr fun x hx y hy => ord' x y hx hy
  obtain ⟨f,gf,sol⟩ := selectionRun H ho dom well fresh
    (fun t ht B pred => small t ht B fun x hx => ((hw x t).mp ((pred x).mp hx).2).2.2)
  let p : Picks M := fun b t => Row E f t b
  have run (t) (dt : setIncl E t o) :
      Step (fun z => setIncl E z o) R (Good E o) (Path E o) p t := by
    have ht := (dom t).mpr dt
    obtain ⟨B,pred,g,res,z,v,rule⟩ := sol t ht
    have avail := availableIff H dom ord' ht gf pred res
    refine ⟨?_,fun bad => rowEmpty gf ht v (rule.2 bad)⟩
    intro good
    obtain ⟨a,b,⟨ha,hb⟩,pair⟩ := rule.1 good
    have eq := rowPair H gf ht v pair
    refine ⟨a,b,⟨(avail a).mp ha.1,?_⟩,
      ⟨⟨(avail b).mp hb.1.1,hb.1.2⟩,?_⟩,eq false,eq true⟩
    · intro x hx l
      have av := (avail x).mpr hx
      exact ha.2 x av ((ord' x a ((dom x).mpr av.1.1) ((dom a).mpr ha.1.1.1)).mpr l)
    · intro x hx l
      have av := (avail x).mpr hx.1
      exact hb.2 x ⟨av,hx.2⟩ ((ord' x b ((dom x).mpr av.1.1) ((dom b).mpr hb.1.1.1.1)).mpr l)
  have tables (b : Bool) : ∃ h, graphValue E h = p b := by
    have d : Reflection.D E (fun s : Bool → M => p b (s true) (s false)) :=
      (rowD E (0 : Fin 3) 1 b 2).sub ![.inr f,.inl true,.inl false]
    obtain ⟨h,hh⟩ := relationSet H A A (R := p b) d
    refine ⟨h,funext fun t => funext fun x => propext ((hh t x).trans ?_)⟩
    refine ⟨fun k => k.2.2,fun k => ?_⟩
    have ht : E t A := by
      obtain ⟨z,_,v,_⟩ := k
      exact (gf.1.1 t).mpr ⟨z,v⟩
    refine ⟨ht,(dom x).mpr ?_,k⟩
    have s := run t ((dom t).mp ht)
    by_cases good : Good E o t
    · obtain ⟨a,y,ha,hy,hf,hg⟩ := s.1 good
      cases b
      · rw [(hf x).mp k]
        exact ha.1.1.1
      · rw [(hg x).mp k]
        exact hy.1.1.1.1
    · exact (s.2 good b x k).elim
  choose h hh using tables
  refine ⟨h,?_⟩
  rw [show (fun b => graphValue E (h b)) = p from funext hh]
  exact run

theorem canonicalRun (H : modelsZF E) (ho : leastInductive E o)
    {A : M} (dom : ∀ x, E x A ↔ setIncl E x o) (W : Well E A (At E true r c))
    (L : Laws E P true r ord c) (bounds : StageBounds E P o r)
    (stages : RealStages E P o r) (fresh : Fresh E o) :
    HasRun E o (At E true r c) := by
  have defn : Reflection.D E (fun s : Bool → M => At E true r c (s true) (s false)) := by
    refine ⟨Fin 3,inferInstance,c,![.inr r,.inl true,.inl false],fun s => ?_⟩
    unfold At
    apply iff_of_eq
    congr 1
    funext i
    fin_cases i <;> rfl
  apply runFromFresh H ho dom W defn fresh
  intro t ht B pred
  obtain ⟨i,m,oi,_,ci,lev,tm⟩ := stages t ((dom t).mp ht)
  have sub : Core.Omega.incl E B m := fun x hx => levelDown H L oi lev tm (pred x hx)
  obtain ⟨f,gf,into,inj⟩ := bounds.1 i m lev ci
  obtain ⟨g,hg,_⟩ := existsRestriction E H f B
  exact ⟨g,restrOn H gf sub hg,fun x y v => into x y ((restrictionValue H hg).mp v).2,
    fun x y z u v => inj x y z ((restrictionValue H hg).mp u).2 ((restrictionValue H hg).mp v).2⟩


open private dcReal relationOf graphOf
  from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_02

/-- Dependent choice with a transition depending on the internal natural index. -/
theorem indexedChoice (H : modelsZF E) (ho : leastInductive E o)
    (ac : Core.satisfies E Core.choiceAx default)
    {X : M} (T : M → M → M → Prop)
    (defn : Reflection.D E (fun v : Fin 3 → M => T (v 0) (v 1) (v 2)))
    (ne : ∃ x, E x X)
    (serial : ∀ i, E i o → ∀ x, E x X → ∃ y, E y X ∧ T i x y) :
    ∃ f, graphOn E f o ∧ (∀ i x, graphValue E f i x → E x X) ∧
      ∀ i j x y, E i o → Next E i j → graphValue E f i x → graphValue E f j y → T i x y := by
  obtain ⟨A,hA,_⟩ := existsProduct E H o X
  let S := fun p q => ∃ i j x y, kuratowski E i x p ∧ kuratowski E j y q ∧ Next E i j ∧ T i x y
  have ds : Reflection.D E (fun v : Bool → M => S (v true) (v false)) := by
    unfold S
    proveDef
    all_goals first | apply pairD | exact defn.sub ![.inl (some (some (some none))),.inl (some none),.inl none]
  obtain ⟨_,p,v,hp⟩ := Reflection.D.binary (R := S) ds
  obtain ⟨rel,typed,edges⟩ := relationOf H A A S p v hp
  have step (u) (hu : E u A) : ∃ w, E w A ∧ graphValue E rel u w := by
    obtain ⟨i,hi,x,hx,k⟩ := (hA u).mp hu
    obtain ⟨j,hj,ij⟩ := ho.1.2 i hi
    obtain ⟨y,hy,t⟩ := serial i hi x hx
    obtain ⟨w,l,_⟩ := pairExists E H j y
    have hw := (hA w).mpr ⟨j,hj,y,hy,l⟩
    exact ⟨w,hw,(edges u w).mpr ⟨hu,hw,i,j,x,y,k,l,ij,t⟩⟩
  obtain ⟨a,ha⟩ := ne
  obtain ⟨z,hz,vz⟩ := ho.1.1
  obtain ⟨b,kb,_⟩ := pairExists E H z a
  have hb := (hA b).mpr ⟨z,hz,a,ha,kb⟩
  obtain ⟨f,gf,⟨u,_,vu,start⟩,path⟩ :=
    dcReal.mp (acImpliesDC E H ac) o ho A rel ⟨⟨b,hb⟩,typed,step⟩ b hb
  let Q := fun i x => ∃ w, graphValue E f i w ∧ kuratowski E i x w
  have dq : Reflection.D E (fun s : Bool → M => Q (s true) (s false)) := by
    unfold Q
    apply Reflection.D.ex
    exact (graphDef E f (some true) none).and (pairD E (some true) (some false) none)
  have advance (i j x) (hi : E i o) (ij : Next E i j) (qx : Q i x) :
      ∃ y, Q j y ∧ T i x y := by
    obtain ⟨w,fw,k⟩ := qx
    obtain ⟨m,_,im,s,_,t,_,fs,ft,e⟩ := path i hi
    obtain ⟨n,l,c,d,kc,kd,nl,h⟩ := ((edges s t).mp e).2.2
    obtain ⟨rfl,rfl⟩ := (pairEquality E H i x n c w s k kc).mp ((gf.1.2 i hi).unique fw fs)
    rw [nextEq H im ij] at ft
    rw [nextEq H nl ij] at kd
    exact ⟨d,⟨t,ft,kd⟩,h⟩
  have total : ∀ i, E i o → ∃ x, Q i x := by
    apply natInd H ho
    · apply Reflection.D.ex
      exact dq.sub fun b => if b then .inl (some ()) else .inl none
    · intro i vi
      rw [voidEq H vi vu]
      exact ⟨a,b,start,voidEq H vz vu ▸ kb⟩
    · rintro i j hi ij ⟨x,q⟩
      obtain ⟨y,hy,_⟩ := advance i j x hi ij q
      exact ⟨y,hy⟩
  have uniq (i) (hi : E i o) (x y) (qx : Q i x) (qy : Q i y) : x = y := by
    obtain ⟨p,hp,k⟩ := qx
    obtain ⟨q,hq,l⟩ := qy
    exact ((pairEquality E H i x i y p q k l).mp ((gf.1.2 i hi).unique hp hq)).2
  obtain ⟨_,q,v,hq⟩ := Reflection.D.binary (R := Q) dq
  obtain ⟨g,gg,eq⟩ := graphOf H o Q q v hq (fun i hi => by
    obtain ⟨x,hx⟩ := total i hi
    exact ⟨x,hx,fun y hy => uniq i hi y x hy hx⟩)
  refine ⟨g,gg,?_,?_⟩
  · intro i x h
    obtain ⟨hi,w,fw,k⟩ := (eq i x).mp h
    obtain ⟨_,_,_,s,hs,_,_,fs,_⟩ := path i hi
    obtain ⟨j,_,y,hy,l⟩ := (hA s).mp hs
    exact ((pairEquality E H i x j y w s k l).mp ((gf.1.2 i hi).unique fw fs)).2.symm ▸ hy
  · intro i j x y hi ij hx hy
    obtain ⟨b',qb,t⟩ := advance i j x hi ij ((eq i x).mp hx).2
    obtain ⟨hj,qy⟩ := (eq j y).mp hy
    exact uniq j hj b' y qb qy ▸ t


def Narrows (E : M → M → Prop) (x n y m : M) :=
  setIncl E n m ∧ Nearby E y x n

omit [Nonempty M] in
theorem Narrows.trans {x n y m z k : M} (h : Narrows E x n y m) (g : Narrows E y m z k) :
    Narrows E x n z k :=
  ⟨fun i hi => g.1 i (h.1 i hi),fun i hi => (g.2 i (h.1 i hi)).trans (h.2 i hi)⟩

omit [Nonempty M] in
theorem Narrows.transfer {x n y m z : M} (h : Narrows E x n y m) (g : Nearby E z y m) :
    Nearby E z x n := fun i hi => (g i (h.1 i hi)).trans (h.2 i hi)

theorem commonNat (H : modelsZF E) (ho : leastInductive E o)
    {n i} (hn : E n o) (hi : E i o) : ∃ m, E m o ∧ setIncl E n m ∧ E i m := by
  obtain ⟨j,hj,ij⟩ := ho.1.2 i hi
  have l := (ij i).mpr (.inr rfl)
  rcases comparable H ho n hn j hj with e|e|e
  · exact ⟨n,hn,fun _ => id,(naturalFacts H ho n hn).2.1 j e i l⟩
  · exact ⟨j,hj,e ▸ (show setIncl E j j from fun _ => id),l⟩
  · exact ⟨j,hj,(naturalFacts H ho j hj).2.1 n e,l⟩

theorem avoidOne (H : modelsZF E) (ho : leastInductive E o)
    {t : M} (good : Good E o t) {x n} (hx : Branch E o t x) (hn : E n o)
    (Q : M → Prop) (single : ∀ a b, Q a → Q b → a = b) :
    ∃ y m, Branch E o t y ∧ E m o ∧ Narrows E x n y m ∧
      ∀ z, setIncl E z o → Nearby E z y m → ¬ Q z := by
  by_cases e : ∃ a, setIncl E a o ∧ Q a
  · obtain ⟨a,ha,q⟩ := e
    have ex : ∃ y, Branch E o t y ∧ y ≠ a ∧ Nearby E y x n := by
      by_cases eq : x = a
      · subst a
        obtain ⟨y,hy,ne,l⟩ := good.1.2.2.2 x hx n hn
        exact ⟨y,hy,ne,fun i hi => (l i hi).symm⟩
      · exact ⟨x,hx,eq,fun _ _ => Iff.rfl⟩
    obtain ⟨y,hy,ne,l⟩ := ex
    have diff : ∃ i, E i o ∧ ¬ (E i y ↔ E i a) := by
      by_contra! same
      apply ne
      apply (extensionalitySemantics E).mp (H _ (by simp [memZF]))
      intro i
      exact ⟨fun h => (same i (hy.1 i h)).mp h,fun h => (same i (ha i h)).mpr h⟩
    obtain ⟨i,hi,neq⟩ := diff
    obtain ⟨m,hm,nm,im⟩ := commonNat H ho hn hi
    refine ⟨y,m,hy,hm,⟨nm,l⟩,?_⟩
    intro z _ near p
    rw [single z a p q] at near
    exact neq (near i im).symm
  · exact ⟨x,n,hx,hn,⟨fun _ => id,fun _ _ => Iff.rfl⟩,fun z hz _ q => e ⟨z,hz,q⟩⟩

def Safe (E : M → M → Prop) (o u f a i x n : M) :=
  ∀ z, setIncl E z o → Nearby E z x n →
    z ≠ a ∧ ¬ graphValue E u z i ∧
    ∀ s, graphValue E u s i → ¬ Row E f s false z ∧ ¬ Row E f s true z

theorem safeRefine (H : modelsZF E) (ho : leastInductive E o)
    {t u f B : M} (good : Good E o t) (gf : graphOn E f B)
    (gu : graphOn E u B) (inj : ∀ x y i, graphValue E u x i → graphValue E u y i → x = y)
    (a i : M) (hi : E i o) {x n} (hx : Branch E o t x) (hn : E n o) :
    ∃ y m, Branch E o t y ∧ E m o ∧ Narrows E x n y m ∧ E i m ∧ Safe E o u f a i y m := by
  let Q := fun (b : Bool) z => ∃ s, graphValue E u s i ∧ Row E f s b z
  have uniq (b) (v w) (p : Q b v) (q : Q b w) : v = w := by
    obtain ⟨s,hs,z,c,hz,pc⟩ := p
    obtain ⟨j,hj,l,d,hl,pd⟩ := q
    obtain rfl := inj s j i hs hj
    have h := (gf.1.2 s ((gu.1.1 s).mpr ⟨i,hs⟩)).unique hz hl
    cases b
    · exact ((pairEquality E H v c w d z l pc pd).mp h).1
    · exact ((pairEquality E H c v d w z l pc pd).mp h).2
  obtain ⟨j,hj,nj,ij⟩ := commonNat H ho hn hi
  obtain ⟨v,k,hv,hk,h₁,e₁⟩ := avoidOne H ho good hx hj (fun z => z = a)
    (fun _ _ p q => p.trans q.symm)
  obtain ⟨w,l,hw,hl,h₂,e₂⟩ := avoidOne H ho good hv hk (fun z => graphValue E u z i)
    (fun _ _ => inj _ _ i)
  obtain ⟨r,d,hr,hd,h₃,e₃⟩ := avoidOne H ho good hw hl (Q false) (uniq false)
  obtain ⟨y,m,hy,hm,h₄,e₄⟩ := avoidOne H ho good hr hd (Q true) (uniq true)
  have h := ((h₁.trans h₂).trans h₃).trans h₄
  refine ⟨y,m,hy,hm,Narrows.trans (show Narrows E x n x j from ⟨nj,fun _ _ => Iff.rfl⟩) h,
    h.1 i ij,?_⟩
  intro z hz near
  have l₃ := h₄.transfer near
  have l₂ := h₃.transfer l₃
  exact ⟨e₁ z hz (h₂.transfer l₂),e₂ z hz l₂,fun s hs =>
    ⟨fun p => e₃ z hz l₃ ⟨s,hs,p⟩,fun p => e₄ z hz near ⟨s,hs,p⟩⟩⟩


def Advance (E : M → M → Prop) (o u f a i p q : M) :=
  ∃ x n y m, kuratowski E x n p ∧ kuratowski E y m q ∧
    Narrows E x n y m ∧ E i m ∧ Safe E o u f a i y m

def State (E : M → M → Prop) (g i x n : M) :=
  ∃ p, graphValue E g i p ∧ kuratowski E x n p

section Steps
variable (E : M → M → Prop) {α : Type}

theorem safeD (o u f a i y m : α) :
    Reflection.D E (fun s => Safe E (s o) (s u) (s f) (s a) (s i) (s y) (s m)) := by
  simp only [Safe,ne_eq]
  proveDef
  all_goals first | apply inclD | apply nearbyD | apply rowD

theorem narrowsD (x n y m : α) :
    Reflection.D E (fun s => Narrows E (s x) (s n) (s y) (s m)) :=
  (inclD E n m).and (nearbyD E y x n)

theorem advanceD (o u f a i p q : α) :
    Reflection.D E (fun s => Advance E (s o) (s u) (s f) (s a) (s i) (s p) (s q)) := by
  unfold Advance
  proveDef
  all_goals first | apply pairD | apply narrowsD | apply safeD

theorem stateD (g i x n : α) :
    Reflection.D E (fun s => State E (s g) (s i) (s x) (s n)) := by
  unfold State
  proveDef
  all_goals apply pairD

end Steps

def Chain (E : M → M → Prop) (o t u f a g : M) :=
  graphOn E g o ∧
  (∀ i, E i o → ∃ x n, State E g i x n ∧ Branch E o t x ∧ E n o) ∧
  ∀ i j x n y m, E i o → Next E i j → State E g i x n → State E g j y m →
    Narrows E x n y m ∧ E i m ∧ Safe E o u f a i y m

theorem chainExists (H : modelsZF E) (ho : leastInductive E o)
    (ac : Core.satisfies E Core.choiceAx default)
    {A : M} (dom : ∀ x, E x A ↔ setIncl E x o)
    {t u f B : M} (good : Good E o t) (gf : graphOn E f B)
    (gu : graphOn E u B) (inj : ∀ x y i, graphValue E u x i → graphValue E u y i → x = y)
    (a : M) : ∃ g, Chain E o t u f a g := by
  obtain ⟨K,hK⟩ := separate H A (Path E o t)
    ((pathD E (0 : Fin 3) 1 2).sub ![.inr o,.inr t,.inl ()])
  have branch (x) : E x K ↔ Branch E o t x := (hK x).trans (and_congr_left' (dom x))
  obtain ⟨X,hX,_⟩ := existsProduct E H K o
  have ne : ∃ p, E p X := by
    obtain ⟨x,hx⟩ := good.1.1
    obtain ⟨n,hn,_⟩ := ho.1.1
    obtain ⟨p,k,_⟩ := pairExists E H x n
    exact ⟨p,(hX p).mpr ⟨x,(branch x).mpr hx,n,hn,k⟩⟩
  have d : Reflection.D E (fun s : Fin 3 → M => Advance E o u f a (s 0) (s 1) (s 2)) :=
    (advanceD E (0 : Fin 7) 1 2 3 4 5 6).sub
      ![.inr o,.inr u,.inr f,.inr a,.inl 0,.inl 1,.inl 2]
  have serial (i) (hi : E i o) (p) (hp : E p X) :
      ∃ q, E q X ∧ Advance E o u f a i p q := by
    obtain ⟨x,hx,n,hn,k⟩ := (hX p).mp hp
    obtain ⟨y,m,hy,hm,s⟩ := safeRefine H ho good gf gu inj a i hi ((branch x).mp hx) hn
    obtain ⟨q,l,_⟩ := pairExists E H y m
    exact ⟨q,(hX q).mpr ⟨y,(branch y).mpr hy,m,hm,l⟩,x,n,y,m,k,l,s⟩
  obtain ⟨g,gg,into,adv⟩ := indexedChoice H ho ac (Advance E o u f a) d ne serial
  refine ⟨g,gg,?_,?_⟩
  · intro i hi
    obtain ⟨p,v⟩ := (gg.1.1 i).mp hi
    obtain ⟨x,hx,n,hn,k⟩ := (hX p).mp (into i p v)
    exact ⟨x,n,⟨p,v,k⟩,(branch x).mp hx,hn⟩
  · rintro i j x n y m hi ij ⟨p,v,k⟩ ⟨q,w,l⟩
    obtain ⟨x',n',y',m',k',l',h⟩ := adv i j p q hi ij v w
    obtain ⟨rfl,rfl⟩ := (pairEquality E H x n x' n' p p k k').mp rfl
    obtain ⟨rfl,rfl⟩ := (pairEquality E H y m y' m' q q l l').mp rfl
    exact h

theorem stateUnique (H : modelsZF E) {g i x n y m} (gg : graphOn E g o)
    (hi : E i o) (p : State E g i x n) (q : State E g i y m) : x = y ∧ n = m := by
  obtain ⟨a,v,k⟩ := p
  obtain ⟨b,w,l⟩ := q
  exact (pairEquality E H x n y m a b k l).mp ((gg.1.2 i hi).unique v w)

theorem chainNested (H : modelsZF E) (ho : leastInductive E o)
    {t u f a g} (h : Chain E o t u f a g) :
    ∀ j, E j o → ∀ i x n y m, E i j → State E g i x n → State E g j y m → Narrows E x n y m := by
  apply natInd H ho
  · suffices d : Reflection.D E (fun s : Bool → M => ∀ i x n y m, E i (s false) →
        State E (s true) i x n → State E (s true) (s false) y m → Narrows E x n y m) from
      d.sub (fun b => if b then .inr g else .inl ())
    proveDef
    all_goals first | apply stateD | apply narrowsD
  · intro j hj i _ _ _ _ ij
    exact (hj i ij).elim
  · intro j k hj jk ih i x n y m ik p q
    obtain ⟨z,l,r,_⟩ := h.2.1 j hj
    rcases (jk i).mp ik with ij|rfl
    · exact (ih i x n z l ij p r).trans (h.2.2 j k z l y m hj jk r q).1
    · exact (h.2.2 i k x n y m hj jk p q).1


theorem freshPaths (H : modelsZF E) (ho : leastInductive E o)
    (ac : Core.satisfies E Core.choiceAx default)
    {A : M} (dom : ∀ x, E x A ↔ setIncl E x o) : Fresh E o := by
  intro t _ good B small f gf a
  obtain ⟨u,gu,into,inj⟩ := small
  obtain ⟨g,h⟩ := chainExists H ho ac dom good gf gu inj a
  let bit := fun k => ∃ j x n, State E g j x n ∧ E k n ∧ E k x
  have d : Reflection.D E (fun s : Unit → M => bit (s ())) := by
    suffices dd : Reflection.D E (fun s : Bool → M =>
        ∃ j x n, State E (s true) j x n ∧ E (s false) n ∧ E (s false) x) from
      dd.sub (fun b => if b then .inr g else .inl ())
    proveDef
    all_goals apply stateD
  obtain ⟨z,hz⟩ := separate H o bit d
  have dz : setIncl E z o := fun k hk => ((hz k).mp hk).1
  have near (i x n) (hi : E i o) (hn : E n o) (p : State E g i x n) : Nearby E z x n := by
    intro k hk
    constructor
    · intro e
      obtain ⟨_,j,y,m,q,km,ky⟩ := (hz k).mp e
      have hj : E j o := by
        obtain ⟨w,v,_⟩ := q
        exact (h.1.1.1 j).mpr ⟨w,v⟩
      rcases comparable H ho i hi j hj with l|rfl|l
      · exact ((chainNested H ho h i hi j y m x n l q p).2 k km).mpr ky
      · exact (stateUnique H h.1 hj p q).1.symm ▸ ky
      · exact ((chainNested H ho h j hj i x n y m l p q).2 k hk).mp ky
    · intro e
      exact (hz k).mpr ⟨(naturalFacts H ho n hn).1 k hk,i,x,n,p,hk,e⟩
  have limitAt (i) (hi : E i o) :
      (∃ y, Branch E o t y ∧ Nearby E z y i) ∧
      z ≠ a ∧ ¬ graphValue E u z i ∧
        ∀ s, graphValue E u s i → ¬ Row E f s false z ∧ ¬ Row E f s true z := by
    obtain ⟨j,hj,ij⟩ := ho.1.2 i hi
    obtain ⟨x,n,p,_⟩ := h.2.1 i hi
    obtain ⟨y,m,q,hy,hm⟩ := h.2.1 j hj
    obtain ⟨_,im,safe⟩ := h.2.2 i j x n y m hi ij p q
    have close := near j y m hj hm q
    exact ⟨⟨y,hy,fun k hk => close k ((naturalFacts H ho m hm).2.1 i im k hk)⟩,
      safe z dz close⟩
  have bz : Branch E o t z := good.1.2.2.1 z dz (fun i hi => (limitAt i hi).1)
  obtain ⟨i,hi,_⟩ := ho.1.1
  refine ⟨z,⟨bz,?_,?_⟩,(limitAt i hi).2.1⟩
  · intro e
    obtain ⟨j,hj⟩ := (gu.1.1 z).mp ((gf.1.1 z).mpr e)
    exact (limitAt j (into z j hj)).2.2.1 hj
  · intro s
    have avoid (b) (p : Row E f s b z) : False := by
      have hs : E s B := by
        obtain ⟨v,_,hv,_⟩ := p
        exact (gf.1.1 s).mpr ⟨v,hv⟩
      obtain ⟨j,hj⟩ := (gu.1.1 s).mp hs
      have l := (limitAt j (into s j hj)).2.2.2 s hj
      cases b with
      | false => exact l.1 p
      | true => exact l.2 p
    exact ⟨avoid false,avoid true⟩

/-- The internal Bernstein recursion and its perfect-set property, prior
to projecting the two definitions from real certificates. -/
theorem coloring (H : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    {B : Machine E o} (ctx : Context B P)
    (cov : ∀ x, x ∈ relativeL E P r) (L : Laws E P true r ord c)
    (bounds : StageBounds E P o r) (stages : RealStages E P o r) (O : RealOrder E o r c) :
    let D := fun x => setIncl E x o
    ∃ (f C : Bool → M),
      let p := fun b => graphValue E (f b)
      (∀ t, D t → Step D (At E true r c) (Good E o) (Path E o) p t) ∧
      (∀ b x, E x (C b) ↔ Color D p b x) ∧
      ∀ K, ClosedPerfect E o (fun x => E x K) → ∀ b, ∃ x, E x K ∧ E x (C b) := by
  obtain ⟨A,dom,W⟩ := realWell H ctx cov L O
  obtain ⟨f,run⟩ := canonicalRun H ctx.ho dom W L bounds stages (freshPaths H ctx.ho ac dom)
  obtain ⟨C,hC⟩ := colorsExist H dom f
  refine ⟨f,C,run,hC,?_⟩
  intro K hK b
  obtain ⟨t,dt,gt,inc⟩ := perfectTreeCodes H ctx.ho K hK
  have cmp := fun x hx y hy => W.2.2.1 x ((dom x).mpr hx) y ((dom y).mpr hy)
  obtain ⟨x,hx,col⟩ := pickedColors cmp run dt gt b
  exact ⟨x,inc x col.1 hx,(hC b x).mpr col⟩

def CertificateGoal.{v} (P : Programs) (ord c : Form (Fin 3)) (test : Bool → Test) : Prop :=
  ∀ {N : Type v} [Nonempty N] (F : N → N → Prop), modelsZF F →
    Core.satisfies F Core.choiceAx default →
    ∀ w a, ∀ B : Machine F w, Context B P → B.codeSets → setIncl F a w →
    (∀ x, x ∈ relativeL F P a) → Laws F P true a ord c →
    StageBounds F P w a → RealStages F P w a → RealOrder F w a c →
    Checks F w P a (At F true a c) test

theorem reduceToCertificates
    (build : ∀ P ord c, ∃ test, CertificateGoal.{u} P ord c test) :
    Expected.bernstein.{u} := by
  apply reduceToInternal
  intro P ord c
  obtain ⟨test,cert⟩ := build P ord c
  refine ⟨test,?_⟩
  intro N _ F H ac w a B ctx codes da cov L bounds stages O
  obtain ⟨A,dom,W⟩ := realWell H ctx cov L O
  exact ⟨perfectTreeCodes H ctx.ho,
    canonicalRun H ctx.ho dom W L bounds stages (freshPaths H ctx.ho ac dom),
    cert F H ac w a B ctx codes da cov L bounds stages O⟩


section Levels

variable {B : Machine E o}
def AtLimit (E : M → M → Prop) (P : Programs) (r : M) (Q : M → M → Prop) (t i : M) :=
  OrdinalRec.limitAt E i ∧ ∃ m, level E P false true r i m ∧ Q t m

theorem levelD (ctx : Context B P) {α : Type} (a i m : α) :
    Reflection.D E (fun s => level E P false true (s a) (s i) (s m)) := by
  refine ⟨Fin 3,inferInstance,levelForm P true 0 1 2,![.inl a,.inl i,.inl m],fun s => ?_⟩
  exact levelFormSpec ctx true (Sum.elim s id ∘ ![.inl a,.inl i,.inl m]) 0 1 2

theorem limitD (ctx : Context B P) (r : M) {Q : M → M → Prop}
    (d : Def₂ E Q) : Def₂ E (AtLimit E P r Q) := by
  intro α t i
  unfold AtLimit OrdinalRec.limitAt
  apply Reflection.D.and
  · apply Reflection.D.and (voidD E i).neg
    apply Reflection.D.neg
    apply Reflection.D.ex
    exact nextD E none (some i)
  apply Reflection.D.ex
  exact ((levelD ctx (0 : Fin 3) 1 2).sub ![.inr r,.inl (some i),.inl none]).and (d (some t) none)

/-- A countable family of requirements, each persistent on larger levels,
can be satisfied at a single internally countable limit level. -/
theorem commonLevel (ctx : Context B P) (ac : Core.satisfies E Core.choiceAx default)
    {A : M} (ne : ∃ t, E t A) (small : injectsInto E A o) {Q : M → M → Prop}
    (d : Def₂ E Q)
    (up : ∀ t m n, setIncl E m n → Q t m → Q t n)
    (ex : ∀ t, E t A → ∃ i, isOrdSet E i ∧ injectsInto E i o ∧ AtLimit E P r Q t i) :
    ∃ i m, isOrdSet E i ∧ OrdinalRec.limitAt E i ∧ injectsInto E i o ∧
      level E P false true r i m ∧ ∀ t, E t A → Q t m := by
  have H := ctx.H
  let S := AtLimit E P r Q
  have ds : Def₂ E S := limitD ctx r d
  obtain ⟨_,p,v,hp⟩ := Reflection.D.binary (R := fun t => Reflection.Least E (S t))
    (leastDef ds true false)
  have tot (t) (ht : E t A) : ∃! i, Reflection.Least E (S t) i := by
    obtain ⟨i,oi,_,h⟩ := ex t ht
    exact Reflection.least H (P := S t)
      ((ds true false).sub (β := Unit) (fun b => if b then .inr t else .inl ())) ⟨i,oi,h⟩
  obtain ⟨f,gf,val⟩ := graphOf H A _ p v hp tot
  have each (t i) (h : graphValue E f t i) : injectsInto E i o := by
    obtain ⟨ht,oi,_,least⟩ := (val t i).mp h
    obtain ⟨j,oj,cj,hj⟩ := ex t ht
    rcases (ordinalComparison E H i j oi oj).1 with l|eq|l
    · exact injectionTrans H (inclusionInjection H (oj.1 i l)) cj
    · exact eq.symm ▸ cj
    · exact (least j l hj).elim
  obtain ⟨u,hu,cu⟩ := boundedUnion E H ac o o (firstUncountables E H ac o ctx.ho).1
    ctx.ho (fun _ => id) A f gf small each
  have ou : isOrdSet E u := by
    apply ordOfTransitiveMembers H
    · intro x hx y hy
      obtain ⟨t,i,h,xi⟩ := (hu x).mp hx
      exact (hu y).mpr ⟨t,i,h,((val t i).mp h).2.1.1 x xi y hy⟩
    · intro x hx
      obtain ⟨t,i,h,xi⟩ := (hu x).mp hx
      exact (ordMember ((val t i).mp h).2.1 xi).1
  have bound (t i) (h : graphValue E f t i) : E i u ∨ i = u := by
    rcases (ordinalComparison E H i u ((val t i).mp h).2.1 ou).1 with l|e|l
    · exact .inl l
    · exact .inr e
    · exact (noLoop H u ((hu u).mpr ⟨t,i,h,l⟩)).elim
  have lim : OrdinalRec.limitAt E u := by
    constructor
    · intro empty
      obtain ⟨t,ht⟩ := ne
      obtain ⟨i,v⟩ := (gf.1.1 t).mp ht
      exact ((val t i).mp v).2.2.1.1.1 (fun x hx => empty x ((hu x).mpr ⟨t,i,v,hx⟩))
    · rintro ⟨j,hj⟩
      obtain ⟨t,i,h,ji⟩ := (hu j).mp ((hj j).mpr (.inr rfl))
      rcases bound t i h with l|rfl
      · rcases (hj i).mp l with k|rfl
        · exact noLoop H i ((ordMember ou l).1 j ji i k)
        · exact noLoop H i ji
      · exact ((val t i).mp h).2.2.1.1.2 ⟨j,hj⟩
  have L := hierarchyLaws ctx false true r
  obtain ⟨m,hm,_⟩ := L.1 u ou
  refine ⟨u,m,ou,lim,cu,hm,?_⟩
  intro t ht
  obtain ⟨i,hi⟩ := (gf.1.1 t).mp ht
  obtain ⟨_,n,hn,q⟩ := ((val t i).mp hi).2.2.1
  rcases bound t i hi with l|e
  · exact up t n m (((L.2.1 u m hm).2.2.2.1 i n l hn).1) q
  · subst i
    exact (L.1 u ou).unique hn hm ▸ q
end Levels


def Covered (E : M → M → Prop) (P : Programs) (o r : M) (Q : M → Prop) :=
  ∃ i m, isOrdSet E i ∧ OrdinalRec.limitAt E i ∧ injectsInto E i o ∧
    level E P false true r i m ∧ Q m

theorem mergeLevels {B : Machine E o} (ctx : Context B P)
    {Q S : M → Prop} (q : Covered E P o r Q) (s : Covered E P o r S)
    (upQ : ∀ m n, setIncl E m n → Q m → Q n)
    (upS : ∀ m n, setIncl E m n → S m → S n) :
    Covered E P o r (fun m => Q m ∧ S m) := by
  obtain ⟨i,m,oi,li,ci,mi,hq⟩ := q
  obtain ⟨j,n,oj,lj,cj,nj,hs⟩ := s
  have L := hierarchyLaws ctx false true r
  rcases (ordinalComparison E ctx.H i j oi oj).1 with l|rfl|l
  · exact ⟨j,n,oj,lj,cj,nj,upQ m n (((L.2.1 j n nj).2.2.2.1 i m l mi).1) hq,hs⟩
  · exact ⟨i,m,oi,li,ci,mi,hq,(L.1 i oi).unique nj mi ▸ hs⟩
  · exact ⟨i,m,oi,li,ci,mi,hq,upS n m (((L.2.1 i m mi).2.2.2.1 j n l nj).1) hs⟩

theorem historyLevel {B : Machine E o} (ctx : Context B P)
    (ac : Core.satisfies E Core.choiceAx default) (L : Laws E P true r ord c)
    (bounds : StageBounds E P o r) (stages : RealStages E P o r)
    {h : Bool → M} (run : ∀ t, setIncl E t o →
      Step (fun z => setIncl E z o) (At E true r c) (Good E o) (Path E o)
        (fun b => graphValue E (h b)) t)
    {x} (dx : setIncl E x o) :
    Covered E P o r (fun m => E x m ∧ ∀ t, setIncl E t o → At E true r c t x ∨ t = x →
      E t m ∧ ∀ b z, graphValue E (h b) t z → E z m) := by
  obtain ⟨i,n,oi,_,ci,lev,xn⟩ := stages x dx
  obtain ⟨A,hA⟩ := separate ctx.H n (fun t => setIncl E t o)
    ((inclD E true false).sub (fun b => if b then .inl () else .inr o))
  have xa := (hA x).mpr ⟨xn,dx⟩
  have small : injectsInto E A o :=
    injectionTrans ctx.H (inclusionInjection ctx.H (fun z hz => ((hA z).mp hz).1))
      (bounds.1 i n lev ci)
  let Q := fun t m => E t m ∧ ∀ b z, graphValue E (h b) t z → E z m
  have d : Def₂ E Q := by
    intro α t m
    have each (b) : Reflection.D E (fun v : α → M => ∀ z, graphValue E (h b) (v t) z → E z (v m)) := by
      apply Reflection.D.all
      exact (graphDef E (h b) (some t) none).imp (Reflection.D.mem E none (some m))
    apply (Reflection.D.mem E t m).and
    exact ((each false).and (each true)).cong fun _ =>
      ⟨fun l b => by cases b <;> [exact l.1;exact l.2],fun l => ⟨l false,l true⟩⟩
  have ex (t) (ht : E t A) :
      ∃ j, isOrdSet E j ∧ injectsInto E j o ∧ AtLimit E P r Q t j := by
    have dt := ((hA t).mp ht).2
    have cov : Covered E P o r (Q t) := by
      by_cases g : Good E o t
      · obtain ⟨a,b,ha,hb,fa,fb⟩ := (run t dt).1 g
        have cs (z) (dz : setIncl E z o) : Covered E P o r (fun m => E z m) := stages z dz
        have ab := mergeLevels ctx (cs a ha.1.1.1) (cs b hb.1.1.1.1)
          (fun _ _ l => l a) (fun _ _ l => l b)
        obtain ⟨j,m,oj,lj,cj,jm,tm,am,bm⟩ := mergeLevels ctx (cs t dt) ab
          (fun _ _ l => l t) (fun _ _ l h => ⟨l a h.1,l b h.2⟩)
        refine ⟨j,m,oj,lj,cj,jm,tm,?_⟩
        intro k z hz
        cases k
        · exact ((fa z).mp hz).symm ▸ am
        · exact ((fb z).mp hz).symm ▸ bm
      · obtain ⟨j,m,oj,lj,cj,jm,tm⟩ := stages t dt
        exact ⟨j,m,oj,lj,cj,jm,tm,fun b z hz => ((run t dt).2 g b z hz).elim⟩
    obtain ⟨j,m,oj,lj,cj,jm,q⟩ := cov
    exact ⟨j,oj,cj,lj,m,jm,q⟩
  obtain ⟨j,m,oj,lj,cj,jm,q⟩ := commonLevel ctx ac ⟨x,xa⟩ small d
    (fun t _ _ l h => ⟨l t h.1,fun b z hz => l z (h.2 b z hz)⟩) ex
  refine ⟨j,m,oj,lj,cj,jm,(q x xa).1,?_⟩
  intro t dt e
  exact q t ((hA t).mpr ⟨e.elim (levelDown ctx.H L oi lev xn) (fun eq => eq.symm ▸ xn),dt⟩)


theorem orD {α : Type} {F G : (α → M) → Prop}
    (p : Reflection.D E F) (q : Reflection.D E G) : Reflection.D E (fun s => F s ∨ G s) :=
  (p.neg.imp q).cong fun _ => by tauto

theorem enumerateLevel (H : modelsZF E) {m x : M} (small : injectsInto E m o) (xm : E x m) :
    ∃ e, graphOn E e o ∧ ∀ z, E z m ↔ ∃ n, E n o ∧ graphValue E e n z := by
  obtain ⟨f,gf,into,inj⟩ := small
  let Q := fun i y => graphValue E f y i ∨ (¬ (∃ z, graphValue E f z i)) ∧ y = x
  have d : Reflection.D E (fun s : Bool → M => Q (s true) (s false)) := by
    apply orD (graphDef E f false true)
    apply Reflection.D.and
    · apply Reflection.D.neg
      apply Reflection.D.ex
      exact graphDef E f none (some true)
    · exact (eqD E true false).sub (fun b => if b then .inl false else .inr x)
  have tot (i) (_ : E i o) : ∃! y, Q i y := by
    by_cases hi : ∃ z, graphValue E f z i
    · obtain ⟨z,hz⟩ := hi
      exact ⟨z,.inl hz,fun y hy => hy.elim (fun h => inj y z i h hz)
        (fun h => (h.1 ⟨z,hz⟩).elim)⟩
    · exact ⟨x,.inr ⟨hi,rfl⟩,fun y hy => hy.elim (fun h => (hi ⟨y,h⟩).elim) And.right⟩
  obtain ⟨_,p,v,hp⟩ := Reflection.D.binary (R := Q) d
  obtain ⟨e,ge,he⟩ := graphOf H o Q p v hp tot
  refine ⟨e,ge,fun z => ⟨?_,?_⟩⟩
  · intro hz
    obtain ⟨n,v⟩ := (gf.1.1 z).mp hz
    exact ⟨n,into z n v,(he n z).mpr ⟨into z n v,.inl v⟩⟩
  · rintro ⟨n,_,v⟩
    rcases ((he n z).mp v).2 with h|⟨_,rfl⟩
    · exact (gf.1.1 z).mpr ⟨n,h⟩
    · exact xm

theorem pullRelation (H : modelsZF E) {e} (ge : graphOn E e o)
    (d : Reflection.D E (fun s : Bool → M => R (s true) (s false))) :
    ∃ w, Binary E o w ∧ ∀ j k u v, graphValue E e j u → graphValue E e k v →
      (graphValue E w j k ↔ R u v) := by
  let Q := fun j k => ∃ u v, graphValue E e j u ∧ graphValue E e k v ∧ R u v
  have defn : Reflection.D E (fun s : Bool → M => Q (s true) (s false)) := by
    unfold Q
    apply Reflection.D.ex
    apply Reflection.D.ex
    exact (graphDef E e (some (some true)) (some none)).and
      ((graphDef E e (some (some false)) none).and
        (d.sub fun b => if b then .inl (some none) else .inl none))
  obtain ⟨_,p,v,hp⟩ := Reflection.D.binary (R := Q) defn
  obtain ⟨w,typed,hw⟩ := relationOf H o o Q p v hp
  refine ⟨w,?_,?_⟩
  · intro z hz
    obtain ⟨i,hi,j,hj,h⟩ := typed z hz
    exact ⟨i,j,hi,hj,h⟩
  · intro j k u v ju kv
    have hj := (ge.1.1 j).mpr ⟨u,ju⟩
    have hk := (ge.1.1 k).mpr ⟨v,kv⟩
    rw [hw]
    refine ⟨?_,fun h => ⟨hj,hk,u,v,ju,kv,h⟩⟩
    rintro ⟨_,_,a,b,ha,hb,h⟩
    rwa [(ge.1.2 j hj).unique ju ha,(ge.1.2 k hk).unique kv hb]

theorem recordAt {B : Machine E o} (ctx : Context B P)
    (L : Laws E P true r ord c)
    (bounds : StageBounds E P o r)
    {h : Bool → M} {x i m} (oi : isOrdSet E i) (li : OrdinalRec.limitAt E i)
    (ci : injectsInto E i o) (lev : level E P false true r i m) (xm : E x m)
    (cov : ∀ t, setIncl E t o → At E true r c t x ∨ t = x →
      E t m ∧ ∀ b z, graphValue E (h b) t z → E z m) :
    ∃ d f g e, Binary E o d ∧ Binary E o f ∧ Binary E o g ∧ Diagram E o d m e ∧
      Record E o P r (At E true r c) (fun b => graphValue E (h b)) x d f g := by
  obtain ⟨e,ge,onto⟩ := enumerateLevel ctx.H (bounds.1 i m lev ci) xm
  obtain ⟨d,bd,mem⟩ := pullRelation ctx.H ge (R := E) (Reflection.D.mem E true false)
  obtain ⟨l,hl⟩ := L.2.2.2.2 x
  let Q := fun b u v => setIncl E u o ∧ (At E true r c u x ∨ u = x) ∧ graphValue E (h b) u v
  have defn (b) : Reflection.D E (fun s : Bool → M => Q b (s true) (s false)) := by
    have less : Reflection.D E (fun s : Bool → M => At E true r c (s true) x) :=
      ((Reflection.D.mem E true false).sub (fun j => if j then .inl true else .inr l)).cong
        (fun s => hl (s true))
    have eq : Reflection.D E (fun s : Bool → M => s true = x) :=
      (eqD E true false).sub (fun j => if j then .inl true else .inr x)
    exact ((inclD E true false).sub (fun j => if j then .inl true else .inr o)).and
      ((orD less eq).and (graphDef E (h b) true false))
  obtain ⟨f,bf,first⟩ := pullRelation ctx.H ge (R := Q false) (defn false)
  obtain ⟨g,bg,second⟩ := pullRelation ctx.H ge (R := Q true) (defn true)
  refine ⟨d,f,g,e,bd,bf,bg,⟨((hierarchyLaws ctx false true r).2.1 i m lev).2.1,ge,onto,mem⟩,i,m,e,oi,li,ci,lev,xm,ge,onto,?_,cov⟩
  intro j k u v ju kv
  refine ⟨mem j k u v ju kv,?_⟩
  rintro (_|_)
  · exact first j k u v ju kv
  · exact second j k u v ju kv


theorem recordExists {B : Machine E o} (ctx : Context B P)
    (ac : Core.satisfies E Core.choiceAx default) (L : Laws E P true r ord c)
    (bounds : StageBounds E P o r) (stages : RealStages E P o r)
    {h : Bool → M} (run : ∀ t, setIncl E t o →
      Step (fun z => setIncl E z o) (At E true r c) (Good E o) (Path E o)
        (fun b => graphValue E (h b)) t)
    {x} (dx : setIncl E x o) :
    ∃ d f g, Binary E o d ∧ Binary E o f ∧ Binary E o g ∧
      Record E o P r (At E true r c) (fun b => graphValue E (h b)) x d f g := by
  obtain ⟨i,m,oi,li,ci,lev,xm,cov⟩ := historyLevel ctx ac L bounds stages run dx
  obtain ⟨d,f,g,_,bd,bf,bg,_,rec'⟩ := recordAt ctx L bounds oi li ci lev xm cov
  exact ⟨d,f,g,bd,bf,bg,rec'⟩

/-- A proposed record is judged only up to x. The stage equation uses
the level's real domain. The proposed pick graphs need no global recursion
property, and values away from the history are ignored. -/
def LocalRecord (E : M → M → Prop) (o : M) (P : Programs) (r : M)
    (R : M → M → Prop) (b : Bool) (x d f g : M) :=
  ∃ (h : Bool → M) (i m e : M),
    isOrdSet E i ∧ OrdinalRec.limitAt E i ∧ injectsInto E i o ∧
    level E P false true r i m ∧ E x m ∧ graphOn E e o ∧
    (∀ z, E z m ↔ ∃ n, E n o ∧ graphValue E e n z) ∧
    (∀ j k u v, graphValue E e j u → graphValue E e k v →
      ((graphValue E d j k ↔ E u v) ∧
       ∀ l, graphValue E (if l then g else f) j k ↔
        setIncl E u o ∧ (R u x ∨ u = x) ∧ graphValue E (h l) u v)) ∧
    (∀ t, setIncl E t o → R t x ∨ t = x → E t m ∧
      Step (fun z => setIncl E z o ∧ E z m) R (Good E o) (Path E o)
        (fun l => graphValue E (h l)) t) ∧
    ((∃ j k, graphValue E e k x ∧ graphValue E g j k) ↔ b = true)

omit [Nonempty M] in
theorem restrictStep {B : M → Prop} (inc : ∀ x, B x → D x)
    (down : ∀ x, B x → ∀ y, D y → R y x → B y)
    {t : M} (bt : B t) (inside : ∀ b z, p b t z → B z)
    (s : Step D R good path p t) : Step B R good path p t := by
  have free (z) (bz : B z) : Free B R p t z ↔ Free D R p t z :=
    ⟨fun h => ⟨inc z bz,h.2.1,fun i hi l => h.2.2 i (down t bt i hi l) l⟩,
     fun h => ⟨bz,h.2.1,fun i hi => h.2.2 i (inc i hi)⟩⟩
  refine ⟨?_,s.2⟩
  intro h
  obtain ⟨x,y,hx,hy,hf,hg⟩ := s.1 h
  have bx := inside false x ((hf x).mpr rfl)
  have by' := inside true y ((hg y).mpr rfl)
  refine ⟨x,y,⟨⟨(free x bx).mpr hx.1.1,hx.1.2⟩,?_⟩,
    ⟨⟨⟨(free y by').mpr hy.1.1.1,hy.1.1.2⟩,hy.1.2⟩,?_⟩,hf,hg⟩
  · intro z hz
    exact hx.2 z ⟨(free z hz.1.1).mp hz.1,hz.2⟩
  · intro z hz
    exact hy.2 z ⟨⟨(free z hz.1.1.1).mp hz.1.1,hz.1.2⟩,hz.2⟩

omit [Nonempty M] in
theorem pickDomain {t} (s : Step D R good path p t) (b z) (v : p b t z) : D z := by
  by_cases h : good t
  · obtain ⟨x,y,hx,hy,hf,hg⟩ := s.1 h
    cases b
    · rw [(hf z).mp v]
      exact hx.1.1.1
    · rw [(hg z).mp v]
      exact hy.1.1.1.1
  · exact (s.2 h b z v).elim

theorem secondBit (H : modelsZF E) {e m g x : M} (ge : graphOn E e o)
    (onto : ∀ z, E z m ↔ ∃ n, E n o ∧ graphValue E e n z)
    (xm : E x m) (bg : Binary E o g)
    (tab : ∀ j k u, graphValue E e j u → graphValue E e k x →
      (graphValue E g j k ↔ D u ∧ (R u x ∨ u = x) ∧ p true u x))
    (cov : ∀ u, D u → R u x ∨ u = x → E u m) :
    (∃ j k, graphValue E e k x ∧ graphValue E g j k) ↔
      ∃ u, D u ∧ (R u x ∨ u = x) ∧ p true u x := by
  constructor
  · rintro ⟨j,k,hk,h⟩
    have jo : E j o := by
      obtain ⟨z,hz,q⟩ := h
      obtain ⟨a,b,ha,_,q'⟩ := bg z hz
      exact ((pairEquality E H j k a b z z q q').mp rfl).1.symm ▸ ha
    obtain ⟨u,hu⟩ := (ge.1.1 j).mp jo
    exact ⟨u,(tab j k u hu hk).mp h⟩
  · rintro ⟨u,du,l,h⟩
    obtain ⟨k,_,hk⟩ := (onto x).mp xm
    obtain ⟨j,_,hj⟩ := (onto u).mp (cov u du l)
    exact ⟨j,k,hk,(tab j k u hj hk).mpr ⟨du,l,h⟩⟩


theorem localRecordIff (H : modelsZF E) (L : Laws E P true r ord c)
    {A : M} (dom : ∀ x, E x A ↔ setIncl E x o) (W : Well E A (At E true r c))
    {h : Bool → M} (run : ∀ t, setIncl E t o →
      Step (fun z => setIncl E z o) (At E true r c) (Good E o) (Path E o)
        (fun b => graphValue E (h b)) t)
    {x d f g} (dx : setIncl E x o) (bg : Binary E o g) (b : Bool) :
    LocalRecord E o P r (At E true r c) b x d f g ↔
      (((∃ t, setIncl E t o ∧ (At E true r c t x ∨ t = x) ∧ graphValue E (h true) t x) ↔
        b = true) ∧ Record E o P r (At E true r c) (fun l => graphValue E (h l)) x d f g) := by
  constructor
  · rintro ⟨k,i,m,e,oi,li,ci,lev,xm,ge,onto,tab,hist,bit⟩
    have agree := canonicalHistory H L oi lev dom W dx xm k h
      (fun t dt l => (hist t dt l).2) run
    have actual (j n u v) (ju : graphValue E e j u) (nv : graphValue E e n v) (l : Bool) :
        graphValue E (if l then g else f) j n ↔ setIncl E u o ∧
          (At E true r c u x ∨ u = x) ∧ graphValue E (h l) u v :=
      ((tab j n u v ju nv).2 l).trans (and_congr_right fun du =>
        and_congr_right fun le => agree u du le l v)
    have eq := secondBit H (D := fun z => setIncl E z o) (R := At E true r c)
      (p := fun l => graphValue E (h l)) ge onto xm bg
      (fun j n u ju nx => actual j n u x ju nx true) (fun u du le => (hist u du le).1)
    refine ⟨eq.symm.trans bit,i,m,e,oi,li,ci,lev,xm,ge,onto,
      fun j n u v ju nv => ⟨(tab j n u v ju nv).1,actual j n u v ju nv⟩,?_⟩
    intro t dt le
    exact ⟨(hist t dt le).1,fun l z hz =>
      (pickDomain (hist t dt le).2 l z ((agree t dt le l z).mpr hz)).2⟩
  · rintro ⟨bit,i,m,e,oi,li,ci,lev,xm,ge,onto,tab,hist⟩
    have eq := secondBit H (D := fun z => setIncl E z o) (R := At E true r c)
      (p := fun l => graphValue E (h l)) ge onto xm bg
      (fun j n u ju nx => (tab j n u x ju nx).2 true) (fun u du le => (hist u du le).1)
    refine ⟨h,i,m,e,oi,li,ci,lev,xm,ge,onto,tab,?_,eq.trans bit⟩
    intro t dt le
    obtain ⟨tm,picks⟩ := hist t dt le
    exact ⟨tm,restrictStep (fun _ p => p.1)
      (fun _ p _ dz l => ⟨dz,levelDown H L oi lev p.2 l⟩) ⟨dt,tm⟩
      (fun l z hz => ⟨pickDomain (run t dt) l z hz,picks l z hz⟩) (run t dt)⟩

def Recognizes (E : M → M → Prop) (o : M) (P : Programs) (r : M)
    (R : M → M → Prop) (test : Bool → Test) :=
  ∀ b x d f g, setIncl E x o → Binary E o d → Binary E o f → Binary E o g →
    (LocalRecord E o P r R b x d f g ↔
      ∃ a, Binary E o a ∧ Matrix E o (test b) r x d f g a)

theorem checksOfRecognizes {B : Machine E o} (ctx : Context B P)
    (ac : Core.satisfies E Core.choiceAx default) (L : Laws E P true r ord c)
    (bounds : StageBounds E P o r) (stages : RealStages E P o r)
    {A : M} (dom : ∀ x, E x A ↔ setIncl E x o) (W : Well E A (At E true r c))
    {test : Bool → Test} (recog : Recognizes E o P r (At E true r c) test) :
    Checks E o P r (At E true r c) test := by
  intro h run b x dx
  constructor
  · intro bit
    obtain ⟨d,f,g,bd,bf,bg,rec'⟩ := recordExists ctx ac L bounds stages run dx
    obtain ⟨a,ha,ok⟩ := (recog b x d f g dx bd bf bg).mp
      ((localRecordIff ctx.H L dom W run dx bg b).mpr ⟨bit,rec'⟩)
    exact ⟨d,f,g,a,bd,bf,bg,ha,ok⟩
  · intro d f g a bd bf bg ha ok
    exact (localRecordIff ctx.H L dom W run dx bg b).mp
      ((recog b x d f g dx bd bf bg).mpr ⟨a,ha,ok⟩)


namespace Test

variable {V : Fin 7 → M → M → Prop} {s : ℕ → M} {w : ℕ}

omit [Nonempty M] in
theorem holds_imp (p q : Test) :
    holds E o V s (implies p q) ↔ (holds E o V s p → holds E o V s q) := by
  simp [implies,holds]

omit [Nonempty M] in
theorem holds_iff (p q : Test) :
    holds E o V s (iffTest p q) ↔ (holds E o V s p ↔ holds E o V s q) := by
  rw [iffTest,holds,holds_imp,holds_imp]
  exact iff_iff_implies_and_implies.symm

theorem natHF (H : modelsZF E) (ho : leastInductive E o) {i} (hi : E i o) : HF E o i := by
  obtain ⟨j,hj,ij⟩ := ho.1.2 i hi
  exact ⟨j,j,(ij i).mpr (.inr rfl),(naturalFacts H ho j hj).2.1,hj,
    inclusionInjection H (fun _ => id)⟩

theorem holds_someNat (H : modelsZF E) (ho : leastInductive E o) (sw : s w = o) (p : Test) :
    holds E o V s (someNat w p) ↔ ∃ i, E i o ∧ holds E o V (push s i) p := by
  rw [someNat,holds]
  apply exists_congr
  intro i
  rw [holds,holds]
  change HF E o i ∧ E i (s w) ∧ holds E o V (push s i) p ↔ _
  rw [sw]
  exact and_iff_right_of_imp fun h => natHF H ho h.1

theorem holds_allNat (H : modelsZF E) (ho : leastInductive E o) (sw : s w = o) (p : Test) :
    holds E o V s (allNat w p) ↔ ∀ i, E i o → holds E o V (push s i) p := by
  rw [allNat,holds,holds_someNat H ho sw]
  simp only [holds,not_exists,not_and,Classical.not_not]

/-- In the membership diagram every nonempty subset of indices has a
minimal element. Slot 6 varies universally in Matrix. -/
def founded : Test :=
  implies (someNat 0 (.bit 6 0 0))
    (someNat 0 (.conj (.bit 6 0 0) (allNat 1 (implies (.bit 6 0 0) (.neg (.bit 2 0 1))))))

theorem foundedIff (H : modelsZF E) (ho : leastInductive E o) (r x d f g a : M) :
    Matrix E o founded r x d f g a ↔ minimalProperty E o d := by
  let V := fun y => ![fun i _ => E i r, fun i _ => E i x, graphValue E d,
      graphValue E f, graphValue E g, graphValue E a, fun i _ => E i y]
  have h (y) (hy : setIncl E y o) :
      holds E o (V y) (fun _ => o) founded ↔
      ((∃ i, E i y) → ∃ i, E i y ∧ ∀ j, E j y → ¬ graphValue E d j i) := by
    unfold founded
    rw [holds_imp,holds_someNat H ho rfl,holds_someNat H ho rfl]
    apply imp_congr
    · apply exists_congr
      intro i
      change (E i o ∧ E i o ∧ E i o ∧ E i y) ↔ E i y
      exact ⟨fun p => p.2.2.2,fun p => ⟨hy i p,hy i p,hy i p,p⟩⟩
    · apply exists_congr
      intro i
      rw [holds,holds_allNat H ho (show push (fun _ => o) i 1 = o from rfl)]
      simp only [holds_imp,holds]
      change (E i o ∧ (E i o ∧ E i o ∧ E i y) ∧
        ∀ j, E j o → (E j o ∧ E j o ∧ E j y) → ¬ (E j o ∧ E i o ∧ graphValue E d j i)) ↔ _
      exact ⟨fun p => ⟨p.2.1.2.2,fun j hj l =>
        p.2.2 j (hy j hj) ⟨hy j hj,hy j hj,hj⟩ ⟨hy j hj,p.1,l⟩⟩,
        fun p => ⟨hy i p.1,⟨hy i p.1,hy i p.1,p.1⟩,fun j _ hj l => p.2 j hj.2.2 l.2.2⟩⟩
  exact ⟨fun m y hy => (h y hy).mp (m y hy),fun m y hy => (h y hy).mpr (m y hy)⟩
end Test

theorem enumerationFounded (H : modelsZF E) {d e : M} (ge : graphOn E e o)
    (tab : ∀ j k u v, graphValue E e j u → graphValue E e k v →
      (graphValue E d j k ↔ E u v)) : minimalProperty E o d := by
  intro y hy ne
  obtain ⟨e',res,_⟩ := existsRestriction E H e y
  obtain ⟨a,ha,_⟩ := existsRange E H e'
  obtain ⟨j,hj⟩ := ne
  obtain ⟨u,ju⟩ := (ge.1.1 j).mp (hy j hj)
  have ua := (ha u).mpr ⟨j,(restrictionValue H res).mpr ⟨hj,ju⟩⟩
  obtain ⟨v,hv,minimal⟩ := (foundationSemantics E).mp (H _ (by simp [memZF])) a ⟨u,ua⟩
  obtain ⟨i,iv⟩ := (ha v).mp hv
  obtain ⟨hi,vi⟩ := (restrictionValue H res).mp iv
  refine ⟨i,hi,?_⟩
  intro k hk l
  obtain ⟨w,kw⟩ := (ge.1.1 k).mp (hy k hk)
  exact minimal w ((tab k i w v kw vi).mp l)
    ((ha w).mpr ⟨k,(restrictionValue H res).mpr ⟨hk,kw⟩⟩)


namespace Test
open FirstOrder.Language
universe v
variable {N : Type v} {V : Fin 7 → M → M → Prop} {s : ℕ → M}
  {w : ℕ} {F : N → N → Prop} {name : M → N → Prop}

/-- Names need not be unique. Extensionality allows us to compile equality
by comparing the two columns of the membership oracle. -/
structure Presentation (E : M → M → Prop) (o : M) (V : Fin 7 → M → M → Prop)
    (F : N → N → Prop) (name : M → N → Prop) : Prop where
  typed : ∀ i x, name i x → E i o
  total : ∀ i, E i o → ∃ x, name i x
  onto : ∀ x, ∃ i, name i x
  edge : ∀ i j x y, name i x → name j y → (V 2 i j ↔ F x y)
  ext : ∀ x y, (∀ z, F z x ↔ F z y) → x = y

def same (w a b : ℕ) : Test :=
  allNat w (iffTest (.bit 2 0 (a+1)) (.bit 2 0 (b+1)))

omit [Nonempty M] in
theorem edgeIff (pres : Presentation E o V F name) {a b : ℕ} {x y : N}
    (hx : name (s a) x) (hy : name (s b) y) :
    holds E o V s (.bit 2 a b) ↔ F x y := by
  rw [holds,and_iff_right (pres.typed _ _ hx),and_iff_right (pres.typed _ _ hy)]
  exact pres.edge _ _ _ _ hx hy

theorem sameIff (H : modelsZF E) (ho : leastInductive E o) (sw : s w = o)
    (pres : Presentation E o V F name) {a b : ℕ} {x y : N}
    (hx : name (s a) x) (hy : name (s b) y) :
    holds E o V s (same w a b) ↔ x = y := by
  rw [same,holds_allNat H ho sw]
  have cmp (i z) (h : name i z) :
      holds E o V (push s i) (iffTest (.bit 2 0 (a+1)) (.bit 2 0 (b+1))) ↔
        (F z x ↔ F z y) := by
    rw [holds_iff]
    exact iff_congr (edgeIff pres (s := push s i) (a := 0) (b := a+1) h hx)
      (edgeIff pres (s := push s i) (a := 0) (b := b+1) h hy)
  constructor
  · intro all
    apply pres.ext
    intro z
    obtain ⟨i,h⟩ := pres.onto z
    exact (cmp i z h).mp (all i (pres.typed i z h))
  · rintro rfl i hi
    obtain ⟨z,h⟩ := pres.total i hi
    exact (cmp i z h).mpr Iff.rfl

variable {α : Type} {n : ℕ}

def termIndex (a : α → ℕ) (b : Fin n → ℕ) (t : L.Term (α ⊕ Fin n)) : ℕ :=
  match t with
  | .var i => Sum.elim a b i
  | .func f _ => nomatch f

omit [Nonempty M] in
theorem termName [L.Structure N] {a : α → ℕ} {b : Fin n → ℕ} {v : α → N} {u : Fin n → N}
    (va : ∀ i, name (s (a i)) (v i)) (ub : ∀ i, name (s (b i)) (u i))
    (t : L.Term (α ⊕ Fin n)) :
    name (s (termIndex a b t)) (t.realize (Sum.elim v u)) := by
  cases t with
  | var i => cases i with
    | inl i => exact va i
    | inr i => exact ub i
  | func f => exact nomatch f

/-- The same finite oracle test works for all models, presentations and
valuations. At a binder the new name is pushed into register zero. -/
theorem compileFormula (p : L.BoundedFormula α n) (a : α → ℕ) (b : Fin n → ℕ) (w : ℕ) :
    ∃ test : Test, ∀ {U : Type u} [Nonempty U] {E : U → U → Prop} {o : U}
      {V : Fin 7 → U → U → Prop} {s : ℕ → U} {Y : Type v} [Nonempty Y]
      {F : Y → Y → Prop} {name : U → Y → Prop},
      modelsZF E → leastInductive E o → s w = o → Presentation E o V F name →
      ∀ (v : α → Y) (z : Fin n → Y),
        (∀ i, name (s (a i)) (v i)) → (∀ i, name (s (b i)) (z i)) →
        letI := Core.interpret F
        holds E o V s test ↔ p.Realize v z := by
  induction p generalizing w a with
  | falsum =>
    refine ⟨.neg (.eq w w),?_⟩
    intro U _ E o V s Y _ F name H ho sw pres v z va zb
    exact iff_of_false (fun h => h rfl) id
  | equal q r =>
    refine ⟨same w (termIndex a b q) (termIndex a b r),?_⟩
    intro U _ E o V s Y _ F name H ho sw pres v z va zb
    letI := Core.interpret F
    exact sameIff H ho sw pres (termName va zb q) (termName va zb r)
  | rel r ts =>
    refine ⟨.bit 2 (termIndex a b (ts (Fin.cast r.down.symm 0)))
      (termIndex a b (ts (Fin.cast r.down.symm 1))),?_⟩
    intro U _ E o V s Y _ F name H ho sw pres v z va zb
    letI := Core.interpret F
    exact edgeIff pres (termName va zb (ts (Fin.cast r.down.symm 0)))
      (termName va zb (ts (Fin.cast r.down.symm 1)))
  | imp p q ip iq =>
    obtain ⟨t,ht⟩ := ip a b w
    obtain ⟨r,hr⟩ := iq a b w
    refine ⟨implies t r,?_⟩
    intro U _ E o V s Y _ F name H ho sw pres v z va zb
    exact (holds_imp _ _).trans (imp_congr (ht H ho sw pres v z va zb) (hr H ho sw pres v z va zb))
  | @all n p ih =>
    let b' : Fin (n+1) → ℕ := Fin.snoc (fun i => b i + 1) 0
    obtain ⟨t,ht⟩ := ih (fun i => a i + 1) b' (w+1)
    refine ⟨allNat w t,?_⟩
    intro U _ E o V s Y _ F name H ho sw pres v z va zb
    letI := Core.interpret F
    have step (i y) (h : name i y) : holds E o V (push s i) t ↔ p.Realize v (Fin.snoc z y) := by
      refine ht H ho (s := push s i) sw pres v (Fin.snoc z y) va ?_
      intro j
      cases j using Fin.lastCases with
      | last => simpa only [b',Fin.snoc_last] using (show name (push s i 0) y from h)
      | cast j => simpa only [b',Fin.snoc_castSucc] using
          (show name (push s i (b j + 1)) (z j) from zb j)
    rw [holds_allNat H ho sw]
    constructor
    · intro h y
      obtain ⟨i,hi⟩ := pres.onto y
      exact (step i y hi).mp (h i (pres.typed i y hi))
    · intro h i hi
      obtain ⟨y,hy⟩ := pres.total i hi
      exact (step i y hy).mpr (h y)

end Test


def Columns (E : M → M → Prop) (o d i j : M) :=
  ∀ k, E k o → (graphValue E d k i ↔ graphValue E d k j)

def Coherent (E : M → M → Prop) (o d : M) :=
  ∀ i j, E i o → E j o → Columns E o d i j →
    ∀ k, E k o → (graphValue E d i k ↔ graphValue E d j k)

theorem columnsD {α : Type} (E : M → M → Prop) (o d : M) (i j : α) :
    Reflection.D E (fun s => Columns E o d (s i) (s j)) := by
  unfold Columns
  apply Reflection.D.all
  apply Reflection.D.imp
  · exact (Reflection.D.mem E true false).sub (fun b => if b then .inl none else .inr o)
  have a := graphDef E d none (some i)
  have b := graphDef E d none (some j)
  exact ((a.imp b).and (b.imp a)).cong fun _ => iff_iff_implies_and_implies.symm

theorem representatives (H : modelsZF E) (ho : leastInductive E o) (d : M) :
    ∃ A, setIncl E A o ∧
      (∀ i, E i o → ∃! j, E j A ∧ Columns E o d j i) := by
  let Q := fun i => ∀ j, E j i → ¬ Columns E o d j i
  have defn : Reflection.D E (fun s : Unit → M => Q (s ())) := by
    unfold Q
    apply Reflection.D.all
    exact (Reflection.D.mem E none (some ())).imp (columnsD E o d none (some ())).neg
  obtain ⟨A,hA⟩ := separate H o Q defn
  refine ⟨A,fun i hi => ((hA i).mp hi).1,?_⟩
  intro i hi
  have dc : Reflection.D E (fun s : Unit → M => Columns E o d (s ()) i) :=
    (columnsD E o d true false).sub (fun b => if b then .inl () else .inr i)
  obtain ⟨S,hS⟩ := separate H o (fun j => Columns E o d j i) dc
  obtain ⟨j,hj,minimal⟩ := (Verify.omegaOrd H ho).2.1 S
    (fun k hk => ((hS k).mp hk).1) ⟨i,(hS i).mpr ⟨hi,fun _ _ => Iff.rfl⟩⟩
  obtain ⟨jo,ji⟩ := (hS j).mp hj
  refine ⟨j,⟨(hA j).mpr ⟨jo,?_⟩,ji⟩,?_⟩
  · intro k kj eq
    exact minimal k ((hS k).mpr ⟨(naturalFacts H ho j jo).1 k kj,
      fun t ht => (eq t ht).trans (ji t ht)⟩) kj
  · rintro k ⟨ka,ki⟩
    obtain ⟨ko,q⟩ := (hA k).mp ka
    rcases comparable H ho j jo k ko with kj|e|jk
    · exact (minimal k ((hS k).mpr ⟨ko,ki⟩) kj).elim
    · exact e
    · exact (q j jk (fun t ht => (ji t ht).trans (ki t ht).symm)).elim

theorem collapseDiagram (H : modelsZF E) (ho : leastInductive E o) {d : M}
    (wf : minimalProperty E o d) (coh : Coherent E o d) :
    ∃ m e, Diagram E o d m e := by
  obtain ⟨A,subA,rep⟩ := representatives H ho d
  have wfA : minimalProperty E A d :=
    fun S hs => wf S (fun t ht => subA t (hs t ht))
  have ext : Collapse.extensional (fun i => E i A) (graphValue E d) := by
    intro x hx y hy eq
    apply (rep y (subA y hy)).unique _ ⟨hy,fun _ _ => Iff.rfl⟩
    refine ⟨hx,?_⟩
    intro k hk
    obtain ⟨j,⟨hj,jk⟩,_⟩ := rep k hk
    have same := coh j k (subA j hj) hk jk
    exact (same x (subA x hx)).symm.trans ((eq j hj).trans (same y (subA y hy)))
  obtain ⟨m,f,⟨gf,tr,_,_,onto,_,edge⟩,_,_⟩ := Mostowski.sets E H A d wfA ext
  let Q := fun i x => ∃ j, graphValue E f j x ∧ Columns E o d j i
  have defn : Reflection.D E (fun s : Bool → M => Q (s true) (s false)) := by
    unfold Q
    apply Reflection.D.ex
    exact (graphDef E f none (some false)).and (columnsD E o d none (some true))
  obtain ⟨_,p,v,hp⟩ := Reflection.D.binary (R := Q) defn
  have tot (i) (hi : E i o) : ∃! x, Q i x := by
    obtain ⟨j,⟨hj,ji⟩,un⟩ := rep i hi
    obtain ⟨x,hx,ux⟩ := gf.1.2 j hj
    refine ⟨x,⟨j,hx,ji⟩,?_⟩
    rintro y ⟨k,hy,ki⟩
    rw [un k ⟨(gf.1.1 k).mpr ⟨y,hy⟩,ki⟩] at hy
    exact ux y hy
  obtain ⟨e,ge,he⟩ := graphOf H o Q p v hp tot
  refine ⟨m,e,tr,ge,?_,?_⟩
  · intro x
    refine (onto x).trans ?_
    constructor
    · rintro ⟨i,ix⟩
      have io := subA i ((gf.1.1 i).mpr ⟨x,ix⟩)
      exact ⟨i,io,(he i x).mpr ⟨io,i,ix,fun _ _ => Iff.rfl⟩⟩
    · rintro ⟨i,_,ix⟩
      obtain ⟨_,j,jx,_⟩ := (he i x).mp ix
      exact ⟨j,jx⟩
  · intro i j x y ix jy
    obtain ⟨hi,k,kx,ki⟩ := (he i x).mp ix
    obtain ⟨hj,l,ly,lj⟩ := (he j y).mp jy
    have hk := subA k ((gf.1.1 k).mpr ⟨x,kx⟩)
    exact (coh k i hk hi ki j hj).symm.trans
      ((lj k hk).symm.trans (edge k l x y kx ly))

theorem presentationOfDiagram (H : modelsZF E) {d m e : M} (h : Diagram E o d m e)
    {V : Fin 7 → M → M → Prop} (hv : V 2 = graphValue E d) :
    Test.Presentation E o V (sub E ({x | E x m}))
      (fun i x => graphValue E e i x.val) := by
  obtain ⟨tr,ge,onto,edge⟩ := h
  refine ⟨fun i x ix => (ge.1.1 i).mpr ⟨x.val,ix⟩,?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨x,ix⟩ := (ge.1.1 i).mp hi
    exact ⟨⟨x,(onto x).mpr ⟨i,hi,ix⟩⟩,ix⟩
  · intro x
    obtain ⟨i,_,ix⟩ := (onto x.val).mp x.property
    exact ⟨i,ix⟩
  · intro i j x y ix jy
    rw [hv]
    exact edge i j _ _ ix jy
  · intro x y eq
    apply Subtype.ext
    apply (extensionalitySemantics E).mp (H _ (by simp [memZF]))
    intro z
    exact ⟨fun hz => (eq ⟨z,tr _ x.property z hz⟩).mp hz,
      fun hz => (eq ⟨z,tr _ y.property z hz⟩).mpr hz⟩


namespace Test
def coherent : Test :=
  allNat 0 (allNat 1 (implies (same 2 1 0)
    (allNat 2 (iffTest (.bit 2 2 0) (.bit 2 1 0)))))

theorem coherentIff (H : modelsZF E) (ho : leastInductive E o)
    {V : Fin 7 → M → M → Prop} {d : M} (hv : V 2 = graphValue E d) :
    holds E o V (fun _ => o) coherent ↔ Coherent E o d := by
  rw [coherent,holds_allNat H ho rfl]
  refine forall_congr' fun i => ?_
  rw [holds_allNat H ho (w := 1) rfl]
  rw [show (∀ j, E i o → E j o → Columns E o d i j →
      ∀ k, E k o → (graphValue E d i k ↔ graphValue E d j k)) ↔
      (E i o → ∀ j, E j o → Columns E o d i j →
      ∀ k, E k o → (graphValue E d i k ↔ graphValue E d j k)) from
        ⟨fun h hi j => h j hi,fun h j hi => h hi j⟩]
  refine forall_congr' fun hi => forall_congr' fun j => forall_congr' fun hj => ?_
  rw [holds_imp,same,holds_allNat H ho (w := 2) rfl,holds_allNat H ho (w := 2) rfl]
  apply imp_congr
  · unfold Columns
    refine forall_congr' fun k => forall_congr' fun hk => ?_
    rw [holds_iff,holds,holds]
    change (E k o ∧ E i o ∧ V 2 k i ↔ E k o ∧ E j o ∧ V 2 k j) ↔ _
    simp only [hi,hj,hk,hv,true_and]
  · refine forall_congr' fun k => forall_congr' fun hk => ?_
    rw [holds_iff,holds,holds]
    change (E i o ∧ E k o ∧ V 2 i k ↔ E j o ∧ E k o ∧ V 2 j k) ↔ _
    simp only [hi,hj,hk,hv,true_and]

def diagramTest : Test := .conj founded coherent

theorem diagramIff (H : modelsZF E) (ho : leastInductive E o) (r x d f g a : M) :
    Matrix E o diagramTest r x d f g a ↔ ∃ m e, Diagram E o d m e := by
  let V := fun y => ![fun i _ => E i r, fun i _ => E i x, graphValue E d,
      graphValue E f, graphValue E g, graphValue E a, fun i _ => E i y]
  have c (y) := coherentIff H ho (V := V y) (d := d) rfl
  constructor
  · intro t
    apply collapseDiagram H ho
    · exact (foundedIff H ho r x d f g a).mp (fun y hy => (t y hy).1)
    · exact (c o).mp (t o (fun _ => id)).2
  · rintro ⟨m,e,h⟩
    obtain ⟨tr,ge,onto,tab⟩ := h
    have coh : Coherent E o d := by
      intro i j hi hj eq k hk
      obtain ⟨u,iu⟩ := (ge.1.1 i).mp hi
      obtain ⟨v,jv⟩ := (ge.1.1 j).mp hj
      obtain ⟨w,kw⟩ := (ge.1.1 k).mp hk
      have uv : u = v := by
        apply (extensionalitySemantics E).mp (H _ (by simp [memZF]))
        intro z
        have agree (hz : E z m) : E z u ↔ E z v := by
          obtain ⟨l,hl,lz⟩ := (onto z).mp hz
          exact (tab l i z u lz iu).symm.trans ((eq l hl).trans (tab l j z v lz jv))
        exact ⟨fun zu => (agree (tr u ((onto u).mpr ⟨i,hi,iu⟩) z zu)).mp zu,
          fun zv => (agree (tr v ((onto v).mpr ⟨j,hj,jv⟩) z zv)).mpr zv⟩
      rw [tab i k u w iu kw,tab j k v w jv kw,uv]
    have wf := enumerationFounded H ge tab
    exact fun y hy => ⟨(foundedIff H ho r x d f g a).mpr wf y hy,(c y).mpr coh⟩
end Test


namespace Test
theorem compileSentence (σ : L.Sentence) :
    ∃ t : Test, ∀ {U : Type u} [Nonempty U] {E : U → U → Prop} {o d m e : U}
      {V : Fin 7 → U → U → Prop} [Nonempty ↥({x | E x m} : Set U)],
      modelsZF E → leastInductive E o → Diagram E o d m e → V 2 = graphValue E d →
      (holds E o V (fun _ => o) t ↔ Core.satisfies (sub E {x | E x m}) σ default) := by
  obtain ⟨t,ht⟩ := compileFormula.{u,u} σ Empty.elim Fin.elim0 0
  refine ⟨t,?_⟩
  intro U _ E o d m e V _ H ho diag hv
  have pres := presentationOfDiagram H diag hv
  exact ht H ho (s := fun _ => o) rfl pres default default
    (fun i => nomatch i) (fun i => Fin.elim0 i)

theorem compileTheory (T : Finset L.Sentence) :
    ∃ t : Test, ∀ {U : Type u} [Nonempty U] {E : U → U → Prop} {o d m e : U}
      {V : Fin 7 → U → U → Prop} [Nonempty ↥({x | E x m} : Set U)],
      modelsZF E → leastInductive E o → Diagram E o d m e → V 2 = graphValue E d →
      (holds E o V (fun _ => o) t ↔ Models (sub E {x | E x m}) T) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨.eq 0 0,?_⟩
    intro U _ E o d m e V _ H ho diag hv
    simp [holds,Models]
  | @insert σ T _ ih =>
    obtain ⟨t,ht⟩ := ih
    obtain ⟨p,hp⟩ := compileSentence.{u} σ
    refine ⟨.conj p t,?_⟩
    intro U _ E o d m e V _ H ho diag hv
    rw [holds,hp H ho diag hv,ht H ho diag hv]
    simp [Models]

theorem modelTest (T : Finset L.Sentence) :
    ∃ t : Test, ∀ {U : Type u} [Nonempty U] {E : U → U → Prop} {o : U},
      modelsZF E → leastInductive E o → ∀ r x d f g a,
      Matrix E o t r x d f g a ↔
        ∃ m e, Diagram E o d m e ∧
          ∃ _ : Nonempty ↥({x | E x m} : Set U), Models (sub E {x | E x m}) T := by
  obtain ⟨p,hp⟩ := compileTheory.{u} T
  refine ⟨.conj diagramTest p,?_⟩
  intro U _ E o H ho r x d f g a
  let V := fun y => ![fun i _ => E i r, fun i _ => E i x, graphValue E d,
      graphValue E f, graphValue E g, graphValue E a, fun i _ => E i y]
  have eq := diagramIff H ho r x d f g a
  constructor
  · intro h
    obtain ⟨m,e,diag⟩ := eq.mp (fun y hy => (h y hy).1)
    obtain ⟨z,hz,_⟩ := ho.1.1
    obtain ⟨v,hv⟩ := (diag.2.1.1.1 z).mp hz
    letI : Nonempty ↥({x | E x m} : Set U) := ⟨⟨v,(diag.2.2.1 v).mpr ⟨z,hz,hv⟩⟩⟩
    exact ⟨m,e,diag,inferInstance,(hp H ho diag (V := V o) rfl).mp (h o (fun _ => id)).2⟩
  · rintro ⟨m,e,diag,ne,mt⟩ y hy
    exact ⟨eq.mpr ⟨m,e,diag⟩ y hy,(hp H ho diag (V := V y) rfl).mpr mt⟩
end Test


/-- Semantic counterpart of Result. The level and the local checks are
specified here by their mathematical meanings. -/
def Semantic (E : M → M → Prop) (o : M) (P : Programs) (r : M)
    (R : M → M → Prop) :=
  let D := fun z => setIncl E z o
  ∃ (h C : Bool → M),
    let p := fun b => graphValue E (h b)
    (∀ t, D t → Step D R (Good E o) (Path E o) p t) ∧
    (∀ b x, E x (C b) ↔ Color D p b x) ∧
    (∀ K, ClosedPerfect E o (fun x => E x K) → ∀ b, ∃ x, E x K ∧ E x (C b)) ∧
    ∀ b x, D x →
      (E x (C b) ↔ ∃ d f g, Binary E o d ∧ Binary E o f ∧ Binary E o g ∧
        LocalRecord E o P r R b x d f g) ∧
      ∀ d f g, Binary E o g → LocalRecord E o P r R b x d f g →
        Record E o P r R p x d f g

theorem semanticColoring (H : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    {B : Machine E o} (ctx : Context B P)
    (cov : ∀ x, x ∈ relativeL E P r) (L : Laws E P true r ord c)
    (bounds : StageBounds E P o r) (stages : RealStages E P o r) (O : RealOrder E o r c) :
    Semantic E o P r (At E true r c) := by
  obtain ⟨h,C,run,col,hit⟩ := coloring H ac ctx cov L bounds stages O
  obtain ⟨A,dom,W⟩ := realWell H ctx cov L O
  refine ⟨h,C,run,col,hit,?_⟩
  intro b x dx
  have cmp := fun x hx y hy => W.2.2.1 x ((dom x).mpr hx) y ((dom y).mpr hy)
  have eq := (col b x).trans (colorThrough cmp run b dx)
  refine ⟨⟨?_,?_⟩,fun d f g bg lr => ((localRecordIff H L dom W run dx bg b).mp lr).2⟩
  · intro hx
    obtain ⟨d,f,g,bd,bf,bg,rec'⟩ := recordExists ctx ac L bounds stages run dx
    exact ⟨d,f,g,bd,bf,bg,(localRecordIff H L dom W run dx bg b).mpr ⟨eq.mp hx,rec'⟩⟩
  · rintro ⟨d,f,g,_,_,bg,lr⟩
    exact eq.mpr ((localRecordIff H L dom W run dx bg b).mp lr).1

/-- Specialize the construction to the actual inner model, retaining
the finite theory witnessing agreement for use in certification. -/
theorem inRelativeL :
    ∃ (P : Programs) (q c : Form (Fin 3)) (T : Finset L.Sentence),
      (T : L.Theory) ⊆ Core.ZF ∧
      ∀ {N : Type u} [Nonempty N] (F : N → N → Prop), modelsZF F →
        (∀ (U : Set N) [Nonempty U], Down F U → Models (sub F U) T → Agreement F U P) ∧
        ∀ w, leastInductive F w → ∀ a, setIncl F a w →
          let S := relativeL F P a
          Core.innerModel F Core.ZFC S ∧
          (∃ B : Machine F w, B.Laws ∧ B.represents P ∧ B.codeSets) ∧
          ∃ (_ : Nonempty S) (v r : S), v.val = w ∧ r.val = a ∧ InClass F P q c S v r ∧
            (∃ B : Machine (sub F S) v, Context B P ∧ B.codeSets) ∧
            Semantic (sub F S) v P r (At (sub F S) true r c) := by
  obtain ⟨P,T,q,c,hT,H⟩ := LevelCertificates.internal.{u}
  refine ⟨P,q,c,T,hT,?_⟩
  intro N _ F Z
  obtain ⟨agree,step⟩ := H F Z
  refine ⟨agree,?_⟩
  intro w hw a ha
  obtain ⟨K,_,_,ne,v,r,hv,hr,I⟩ := step w hw a ha
  let S := relativeL F P a
  let J := sub F S
  have ZJ : modelsZF J := fun σ h => K.2.2 σ ((memZFC σ).mpr (.inr h))
  have ac : Core.satisfies J Core.choiceAx default :=
    K.2.2 _ ((memZFC _).mpr (.inl rfl))
  obtain ⟨m,hm,_,_,⟨B,l,rep,codes,L,syn,_⟩,_⟩ :=
    agree S K.1 (fun σ h => ZJ σ (hT h))
  have e : m = v :=
    (extensionalitySemantics J).mp (ZJ _ (by simp [memZF])) _ _ fun x =>
      ⟨hm.2 v I.1.1 x,I.1.2 m hm.1 x⟩
  subst m
  have ctx : Context L P := ⟨ZJ,hm,syn.1,syn.2.1⟩
  refine ⟨K,?_,ne,v,r,hv,hr,I,⟨L,ctx,syn.2.2.1⟩,?_⟩
  · rw [← hv]
    exact ⟨B,l,rep,codes⟩
  obtain ⟨_,_,cov,W,bounds,stages,O⟩ := I
  exact semanticColoring ZJ ac ctx cov W bounds stages O

theorem Semantic.result {test : Bool → Test}
    (sem : Semantic E o P r R) (recog : Recognizes E o P r R test) :
    Result E o P r R test := by
  obtain ⟨h,C,run,col,hit,ok⟩ := sem
  refine ⟨h,C,run,col,hit,?_⟩
  intro b x dx
  obtain ⟨eq,sound⟩ := ok b x dx
  refine ⟨⟨?_,?_⟩,fun d f g a bd bf bg da mat =>
    sound d f g bg ((recog b x d f g dx bd bf bg).mpr ⟨a,da,mat⟩)⟩
  · intro hx
    obtain ⟨d,f,g,bd,bf,bg,local'⟩ := eq.mp hx
    obtain ⟨a,da,mat⟩ := (recog b x d f g dx bd bf bg).mp local'
    exact ⟨d,f,g,a,bd,bf,bg,da,mat⟩
  · rintro ⟨d,f,g,a,bd,bf,bg,da,mat⟩
    exact eq.mpr ⟨d,f,g,bd,bf,bg,(recog b x d f g dx bd bf bg).mpr ⟨a,da,mat⟩⟩


open private identify covers covers_iff from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.PredicateCondensation

theorem diagramSmall (H : modelsZF E) (ho : leastInductive E o)
    {d m e} (h : Diagram E o d m e) : injectsInto E m o := by
  let S := fun x i => graphValue E e i x
  have ds : Def₂ E S := fun x i => graphDef E e i x
  obtain ⟨_,p,v,hp⟩ := Reflection.D.binary (R := fun x => Reflection.Least E (S x))
    (leastDef ds true false)
  have tot (x) (hx : E x m) : ∃! i, Reflection.Least E (S x) i := by
    obtain ⟨i,hi,ix⟩ := (h.2.2.1 x).mp hx
    exact Reflection.least H (P := S x)
      ((ds true false).sub (β := Unit) (fun b => if b then .inr x else .inl ()))
      ⟨i,ordMember (Verify.omegaOrd H ho) hi,ix⟩
  obtain ⟨f,gf,val⟩ := graphOf H m _ p v hp tot
  have inv (x i) (xi : graphValue E f x i) : graphValue E e i x := ((val x i).mp xi).2.2.1
  have into (x i) (xi : graphValue E f x i) := (h.2.1.1.1 i).mpr ⟨x,inv x i xi⟩
  exact ⟨f,gf,into,fun x y i xi yi => (h.2.1.1.2 i (into x i xi)).unique (inv x i xi) (inv y i yi)⟩

/-- When the diagram satisfies the finite agreement theory and every
element is on an internal level, its entire collapse is a genuine countable
limit level. Slot two of the oracle vector reads the membership diagram. -/
theorem Test.levelCheck (P : Programs) (T : Finset L.Sentence) (w n : ℕ) :
    ∃ t : Test, ∀ {U : Type u} [Nonempty U] {F : U → U → Prop} {a d m e r : U}
      {B : Machine F a} {V : Fin 7 → U → U → Prop} {s : ℕ → U},
      Context B P →
      (∀ (S : Set U) [Nonempty S], Down F S → Models (sub F S) T → Agreement F S P) →
      Diagram F a d m e → V 2 = graphValue F d → s w = a → graphValue F e (s n) r →
      ∀ hr : F r m,
      (letI : Nonempty (Condense.domain F m) := ⟨⟨r,hr⟩⟩
       Models (sub F (Condense.domain F m)) T) →
      (Test.holds F a V s t ↔
        (letI : Nonempty (Condense.domain F m) := ⟨⟨r,hr⟩⟩
         ∀ x, x ∈ relativeL (sub F (Condense.domain F m)) P ⟨r,hr⟩)) ∧
      (Test.holds F a V s t → ∃ i, isOrdSet F i ∧ OrdinalRec.limitAt F i ∧
        injectsInto F i a ∧ level F P false true r i m) := by
  obtain ⟨t,ht⟩ := Test.compileFormula.{u,u} (covers P) (fun _ => n) Fin.elim0 w
  refine ⟨t,?_⟩
  intro U _ F a d m e r B V s ctx agree diag hv sw name hr mt
  letI : Nonempty (Condense.domain F m) := ⟨⟨r,hr⟩⟩
  let b : Condense.domain F m := ⟨r,hr⟩
  have pres := presentationOfDiagram ctx.H diag hv
  have eq := (ht ctx.H ctx.ho sw pres (fun _ => b) default
    (fun _ => name) (fun i => Fin.elim0 i)).trans (covers_iff (sub F (Condense.domain F m)) P b)
  refine ⟨eq,?_⟩
  intro ok
  obtain ⟨_,_,_,_,_,st⟩ := agree (Condense.domain F m) (fun x y h k => diag.1 y k x h) mt
  obtain ⟨i,height,oi,li,lev⟩ := identify ctx diag.1 st b (eq.mp ok)
  exact ⟨i,oi,li,injectionTrans ctx.H (inclusionInjection ctx.H
    (fun x hx => ((height x).mp hx).1)) (diagramSmall ctx.H ctx.ho diag),lev⟩


open private segment fixesReal mapFormula from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.PredicateCondensation
open Codes.Grid Condense

/-- Extra information available on a collapse of a hull of a reflected segment. -/
def Reflected (E : M → M → Prop) (P : Programs) (T : Finset L.Sentence) (r m : M) :=
  Core.transSet E m ∧ ∃ hr : E r m,
    letI : Nonempty (domain E m) := ⟨⟨r,hr⟩⟩
    Models (sub E (domain E m)) T ∧
    ∀ x, x ∈ relativeL (sub E (domain E m)) P ⟨r,hr⟩

section ReflectionOfHistory
variable {B : Machine E o} {T : Finset L.Sentence}

theorem reflectReals (ctx : Context B P)
    (ac : Core.satisfies E Core.choiceAx default)
    (hT : (T : L.Theory) ⊆ Core.ZF)
    (agree : ∀ (S : Set M) [Nonempty S], Down E S → Models (sub E S) T → Agreement E S P)
    (hr : setIncl E r o) (cov : ∀ x, x ∈ relativeL E P r)
    {m} (small : injectsInto E m o) (om : setIncl E o m) :
    Covered E P o r (fun n => Reflected E P T r n ∧
      ∀ y, E y m → setIncl E y o → E y n) := by
  obtain ⟨t,tr,ot,mt,rt,models,cover⟩ := segment ctx hT cov m
  let nt : Nonempty (domain E t) := ⟨⟨o,ot⟩⟩
  have bound : Hull.Bound E o o :=
    ⟨ctx.H,ctx.ho,ac,omegaInitial ctx.H ac ctx.ho,fun _ h => h⟩
  obtain ⟨seed,st,smallSeed,ms,rs⟩ := GCHProof.adjoin bound small (tr m mt) rt
  obtain ⟨e,ok,me,_⟩ := setSatGuard E ctx.H o ctx.ho B P ctx.Lw ctx.R t (fun no => no o ot)
  obtain ⟨X,sx,ix,d,s,ag,_⟩ := skolemHull E ctx.H ac o ctx.ho B P ctx.Lw ctx.R
    t e ok o bound.hk bound.le seed st smallSeed
  have inc := s.2.2.1
  have md : Core.membershipGraph E X d :=
    ⟨s.1,fun y z hy hz => ((s.2.2.2 y hy).2 z hz).trans (me y z (inc y hy) (inc z hz))⟩
  have el := (elementaryMembership_iff E ctx.H o ctx.ho B P ctx.Lw ctx.R X t).mpr
    ⟨inc,d,e,md,⟨ok,me⟩,ag⟩
  obtain ⟨n,f,gr,I,nb,transfer,_⟩ := collapseOf ctx tr el
  have ox : incl E o X := fun y h => sx y (ms y (om y h))
  have rx := sx r rs
  have fr := fixesReal ctx.H bound.hk.1 ox I rx hr
  let a : domain E n := ⟨r,(I.2.2.2.1 r).mpr ⟨r,fr⟩⟩
  let b : domain E X := ⟨r,rx⟩
  have covX := (standard ctx md ⟨ok,me⟩ inc ag (covers P) (fun _ => b)).mpr cover
  have cn := (covers_iff (sub E (domain E n)) P a).mp
    (mapFormula I b a fr (covers P) covX)
  have mn : Models (sub E (domain E n)) T := fun σ hs => transfer σ (models σ hs)
  obtain ⟨_,_,_,_,_,levels⟩ := agree (domain E n) (fun y z h k => I.1 z k y h) mn
  obtain ⟨i,height,oi,li,lev⟩ := identify ctx I.1 levels a cn
  have size : sameSize E X n := ⟨f,gr,I.2.2.2.1,I.2.2.2.2.1⟩
  have subN : setIncl E i n := fun y h => ((height y).mp h).1
  refine ⟨i,n,oi,li,injectionTrans ctx.H (inclusionInjection ctx.H subN)
    (injectionTrans ctx.H (sizeInjections ctx.H size).2 ix),lev,⟨I.1,a.property,mn,cn⟩,?_⟩
  intro y ym dy
  exact (I.2.2.2.1 y).mpr ⟨y,fixesReal ctx.H bound.hk.1 ox I (sx y (ms y ym)) dy⟩


/-- A single reflected level contains the history, including picks made
at earlier stages that lie above the current real in the canonical order. -/
theorem reflectedRecord (ctx : Context B P)
    (ac : Core.satisfies E Core.choiceAx default)
    (hT : (T : L.Theory) ⊆ Core.ZF)
    (agree : ∀ (S : Set M) [Nonempty S], Down E S → Models (sub E S) T → Agreement E S P)
    (hr : setIncl E r o) (cov : ∀ x, x ∈ relativeL E P r)
    (L : Laws E P true r ord c)
    (bounds : StageBounds E P o r) (stages : RealStages E P o r)
    {h : Bool → M} (run : ∀ t, setIncl E t o →
      Step (fun z => setIncl E z o) (At E true r c) (Good E o) (Path E o)
        (fun b => graphValue E (h b)) t)
    {x} (dx : setIncl E x o) :
    ∃ d f g m e, Binary E o d ∧ Binary E o f ∧ Binary E o g ∧
      Diagram E o d m e ∧ Reflected E P T r m ∧ E o m ∧ E x m ∧
      Record E o P r (At E true r c) (fun b => graphValue E (h b)) x d f g := by
  have hist := historyLevel ctx ac L bounds stages run dx
  have om : Covered E P o r (fun m => E o m) := stages o (fun _ => id)
  obtain ⟨i,m,_,_,ci,lev,mo,xm,all⟩ := mergeLevels ctx om hist
    (fun _ _ l => l o) (fun _ _ l a =>
      ⟨l x a.1,fun t dt lt => ⟨l t (a.2 t dt lt).1,
        fun b z hz => l z ((a.2 t dt lt).2 b z hz)⟩⟩)
  have tr := ((hierarchyLaws ctx false true r).2.1 i m lev).2.1
  obtain ⟨j,n,oj,lj,cj,jn,ref,inc⟩ :=
    reflectReals ctx ac hT agree hr cov (bounds.1 i m lev ci) (tr o mo)
  have xn := inc x xm dx
  obtain ⟨d,f,g,e,bd,bf,bg,diag,rec'⟩ := recordAt (h := h) ctx L bounds oj lj cj jn xn
    (fun t dt lt => ⟨inc t (all t dt lt).1 dt,fun b z hz =>
      inc z ((all t dt lt).2 b z hz) (pickDomain (run t dt) b z hz)⟩)
  exact ⟨d,f,g,n,e,bd,bf,bg,diag,ref,inc o mo (fun _ => id),xn,rec'⟩

end ReflectionOfHistory

namespace Test
variable {a d e m : M} {V : Fin 7 → M → M → Prop} {s : ℕ → M} {w : ℕ}

def Numerals (E : M → M → Prop) (o d a : M) :=
  ∀ n, E n o → (∃ j, E j o ∧ graphValue E a n j) ∧
    ∀ j, E j o → graphValue E a n j →
      ∀ k, E k o → (graphValue E d k j ↔ ∃ i, E i o ∧ E i n ∧ graphValue E a i k)

def Names (E : M → M → Prop) (o e a : M) :=
  ∀ n, E n o → (∃ j, E j o ∧ graphValue E a n j) ∧
    ∀ j, E j o → graphValue E a n j → graphValue E e j n

/-- Use both directions of the column test, with all representatives. -/
theorem numeralTable (H : modelsZF E) (ho : leastInductive E o)
    (diag : Diagram E o d m e) (om : setIncl E o m) :
    ∃ a, Binary E o a ∧ (∀ i k, E i o → E k o → (graphValue E a i k ↔ graphValue E e k i)) ∧
      Numerals E o d a := by
  obtain ⟨_,p,v,hp⟩ := Reflection.D.binary (R := fun i j => graphValue E e j i)
    (graphDef E e false true)
  obtain ⟨a,typed,ha⟩ := relationOf H o o _ p v hp
  refine ⟨a,?_,?_,?_⟩
  · intro z hz
    obtain ⟨i,hi,j,hj,h⟩ := typed z hz
    exact ⟨i,j,hi,hj,h⟩
  · intro i k hi hk
    rw [ha,and_iff_right hi,and_iff_right hk]
  intro n hn
  obtain ⟨j,hj,vj⟩ := (diag.2.2.1 n).mp (om n hn)
  refine ⟨⟨j,hj,(ha n j).mpr ⟨hn,hj,vj⟩⟩,?_⟩
  intro l hl nl k hk
  have vl := ((ha n l).mp nl).2.2
  obtain ⟨u,vu⟩ := (diag.2.1.1.1 k).mp hk
  rw [diag.2.2.2 k l u n vu vl]
  constructor
  · intro un
    have hu := (naturalFacts H ho n hn).1 u un
    exact ⟨u,hu,un,(ha u k).mpr ⟨hu,hk,vu⟩⟩
  · rintro ⟨i,_,hin,hik⟩
    rwa [(diag.2.1.1.2 k hk).unique vu (((ha i k).mp hik).2.2)]

theorem namesOfNumerals (H : modelsZF E) (ho : leastInductive E o)
    (diag : Diagram E o d m e) (num : Numerals E o d a) : Names E o e a := by
  let Q := fun n => ∀ j, E j o → graphValue E a n j → graphValue E e j n
  have defn : Reflection.D E (fun s : Unit → M => Q (s ())) := by
    unfold Q
    apply Reflection.D.all
    apply Reflection.D.imp
    · exact (Reflection.D.mem E true false).sub (fun b => if b then .inl none else .inr o)
    exact (graphDef E a (some ()) none).imp (graphDef E e none (some ()))
  intro n hn
  refine ⟨(num n hn).1,?_⟩
  change Q n
  by_contra bad
  obtain ⟨S,hS⟩ := separate H o (fun i => ¬ Q i) defn.neg
  obtain ⟨i,hi,minimal⟩ := (Verify.omegaOrd H ho).2.1 S
    (fun k hk => ((hS k).mp hk).1) ⟨n,(hS n).mpr ⟨hn,bad⟩⟩
  obtain ⟨io,fail⟩ := (hS i).mp hi
  have prior (k) (ki : E k i) (ko : E k o) : Q k := by
    by_contra h
    exact minimal k ((hS k).mpr ⟨ko,h⟩) ki
  apply fail
  intro j jo ij
  obtain ⟨x,jx⟩ := (diag.2.1.1.1 j).mp jo
  have eq : x = i := by
    apply (extensionalitySemantics E).mp (H _ (by simp [memZF]))
    intro y
    constructor
    · intro yx
      have xm := (diag.2.2.1 x).mpr ⟨j,jo,jx⟩
      obtain ⟨k,ko,ky⟩ := (diag.2.2.1 y).mp (diag.1 x xm y yx)
      obtain ⟨z,zo,zi,zk⟩ := ((num i io).2 j jo ij k ko).mp
        ((diag.2.2.2 k j y x ky jx).mpr yx)
      rwa [(diag.2.1.1.2 k ko).unique ky (prior z zi zo k ko zk)]
    · intro yi
      have yo := (naturalFacts H ho i io).1 y yi
      obtain ⟨k,ko,yk⟩ := (num y yo).1
      exact (diag.2.2.2 k j y x (prior y yi yo k ko yk) jx).mp
        (((num i io).2 j jo ij k ko).mpr ⟨y,yo,yi,yk⟩)
  exact eq ▸ jx


def numeralCheck : Test :=
  allNat 0 (.conj (someNat 1 (.bit 5 1 0))
    (allNat 1 (implies (.bit 5 1 0)
      (allNat 2 (iffTest (.bit 2 0 1)
        (someNat 3 (.conj (.mem 0 3) (.bit 5 0 1))))))))

theorem numeralCheckIff (H : modelsZF E) (ho : leastInductive E o)
    (hd : V 2 = graphValue E d) (ha : V 5 = graphValue E a) :
    holds E o V (fun _ => o) numeralCheck ↔ Numerals E o d a := by
  rw [numeralCheck,holds_allNat H ho rfl]
  refine forall_congr' fun n => forall_congr' fun hn => ?_
  rw [holds,holds_someNat H ho (w := 1) rfl,holds_allNat H ho (w := 1) rfl]
  apply and_congr
  · refine exists_congr fun j => and_congr_right fun hj => ?_
    rw [holds]
    change E n o ∧ E j o ∧ V 5 n j ↔ _
    simp only [hn,hj,ha,true_and]
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  rw [holds_imp,holds,holds_allNat H ho (w := 2) rfl]
  apply imp_congr
  · change E n o ∧ E j o ∧ V 5 n j ↔ _
    simp only [hn,hj,ha,true_and]
  refine forall_congr' fun k => forall_congr' fun hk => ?_
  rw [holds_iff,holds,holds_someNat H ho (w := 3) rfl]
  apply iff_congr
  · change E k o ∧ E j o ∧ V 2 k j ↔ _
    simp only [hj,hk,hd,true_and]
  refine exists_congr fun i => and_congr_right fun hi => ?_
  rw [holds,holds,holds]
  change E i n ∧ E i o ∧ E k o ∧ V 5 i k ↔ _
  simp only [hi,hk,ha,true_and]

def matchesReal (slot : Fin 7) (w j : ℕ) : Test :=
  allNat w (iffTest (.bit 2 0 (j+1))
    (someNat (w+1) (.conj (.bit 5 0 1) (.bit slot 0 0))))

def MatchReal (E : M → M → Prop) (o d a j x : M) :=
  ∀ k, E k o → (graphValue E d k j ↔ ∃ i, E i o ∧ graphValue E a i k ∧ E i x)

theorem matchesRealIff (H : modelsZF E) (ho : leastInductive E o)
    {slot : Fin 7} {j : ℕ} {x : M} (sw : s w = o) (hj : E (s j) o)
    (hd : V 2 = graphValue E d) (ha : V 5 = graphValue E a)
    (hx : V slot = fun i _ => E i x) :
    holds E o V s (matchesReal slot w j) ↔ MatchReal E o d a (s j) x := by
  rw [matchesReal,holds_allNat H ho sw]
  refine forall_congr' fun k => forall_congr' fun hk => ?_
  rw [holds_iff,holds,holds_someNat H ho (w := w+1) (show push s k (w+1) = o from sw)]
  apply iff_congr
  · change E k o ∧ E (s j) o ∧ V 2 k (s j) ↔ _
    simp only [hj,hk,hd,true_and]
  refine exists_congr fun i => and_congr_right fun hi => ?_
  rw [holds,holds,holds]
  change (E i o ∧ E k o ∧ V 5 i k) ∧ (E i o ∧ E i o ∧ V slot i i) ↔ _
  simp only [hi,hk,ha,hx,true_and]

theorem matchSound (H : modelsZF E) (diag : Diagram E o d m e) (names : Names E o e a)
    {j x} (jo : E j o) (dx : setIncl E x o) (ok : MatchReal E o d a j x) :
    graphValue E e j x := by
  obtain ⟨z,jz⟩ := (diag.2.1.1.1 j).mp jo
  have zm := (diag.2.2.1 z).mpr ⟨j,jo,jz⟩
  have eq : z = x := by
    apply (extensionalitySemantics E).mp (H _ (by simp [memZF]))
    intro y
    constructor
    · intro yz
      obtain ⟨k,ko,ky⟩ := (diag.2.2.1 y).mp (diag.1 z zm y yz)
      obtain ⟨i,io,ik,ix⟩ := (ok k ko).mp ((diag.2.2.2 k j y z ky jz).mpr yz)
      rwa [(diag.2.1.1.2 k ko).unique ky ((names i io).2 k ko ik)]
    · intro yx
      have yo := dx y yx
      obtain ⟨k,ko,yk⟩ := (names y yo).1
      exact (diag.2.2.2 k j y z ((names y yo).2 k ko yk) jz).mp
        ((ok k ko).mpr ⟨y,yo,yk,yx⟩)
  exact eq ▸ jz

theorem matchComplete (H : modelsZF E) (diag : Diagram E o d m e)
    (full : ∀ i k, E i o → E k o → (graphValue E a i k ↔ graphValue E e k i))
    {j x} (jx : graphValue E e j x) (dx : setIncl E x o) : MatchReal E o d a j x := by
  intro k ko
  obtain ⟨y,ky⟩ := (diag.2.1.1.1 k).mp ko
  rw [diag.2.2.2 k j y x ky jx]
  constructor
  · exact fun yx => ⟨y,dx y yx,(full y k (dx y yx) ko).mpr ky,yx⟩
  · rintro ⟨i,io,ik,ix⟩
    rwa [(diag.2.1.1.2 k ko).unique ky ((full i k io ko).mp ik)]

end Test
namespace Test

def wrap (theory cover body : Test) : Test :=
  .conj diagramTest (.conj theory (.conj numeralCheck
    (someNat 0 (someNat 1 (.conj (matchesReal 0 2 1)
      (.conj (matchesReal 1 2 0) (.conj cover body)))))))

theorem wrapIff (H : modelsZF E) (ho : leastInductive E o)
    (theory cover body : Test) (r x d f g a : M) :
    Matrix E o (wrap theory cover body) r x d f g a ↔
    Matrix E o diagramTest r x d f g a ∧ Matrix E o theory r x d f g a ∧
    Numerals E o d a ∧ ∀ y, setIncl E y o →
      ∃ i, E i o ∧ ∃ j, E j o ∧ MatchReal E o d a i r ∧ MatchReal E o d a j x ∧
        holds E o (oracles E r x d f g a y) (init o i j) cover ∧
        holds E o (oracles E r x d f g a y) (init o i j) body := by
  let V := oracles E r x d f g a
  have eq (y) :
      holds E o (V y) (fun _ => o) (wrap theory cover body) ↔
      holds E o (V y) (fun _ => o) diagramTest ∧ holds E o (V y) (fun _ => o) theory ∧
      Numerals E o d a ∧ ∃ i, E i o ∧ ∃ j, E j o ∧
        MatchReal E o d a i r ∧ MatchReal E o d a j x ∧
        holds E o (V y) (init o i j) cover ∧ holds E o (V y) (init o i j) body := by
    rw [wrap,holds,holds,holds,numeralCheckIff H ho (d := d) (a := a) rfl rfl,
      holds_someNat H ho rfl]
    refine and_congr_right' (and_congr_right' (and_congr_right' ?_))
    refine exists_congr fun i => and_congr_right fun hi => ?_
    rw [holds_someNat H ho (w := 1) rfl]
    refine exists_congr fun j => and_congr_right fun hj => ?_
    rw [holds,holds,holds]
    refine and_congr (matchesRealIff H ho (w := 2) (j := 1) rfl hi rfl rfl rfl)
      (and_congr_left' (matchesRealIff H ho (w := 2) (j := 0) rfl hj rfl rfl rfl))
  constructor
  · intro z
    exact ⟨fun y hy => ((eq y).mp (z y hy)).1,fun y hy => ((eq y).mp (z y hy)).2.1,
      ((eq o).mp (z o (fun _ => id))).2.2.1,fun y hy => ((eq y).mp (z y hy)).2.2.2⟩
  · rintro ⟨diag,mt,num,rest⟩ y hy
    exact (eq y).mpr ⟨diag y hy,mt y hy,num,rest y hy⟩

def Frame (E : M → M → Prop) (o : M) (P : Programs) (r : M)
    (T : Finset L.Sentence) (theory cover : Test) :=
  ∀ (body : Test) x d f g, setIncl E x o →
    (∀ a, Matrix E o (wrap theory cover body) r x d f g a →
      ∃ m e i j, Diagram E o d m e ∧ Reflected E P T r m ∧
        graphValue E e i r ∧ graphValue E e j x ∧
        holds E o (oracles E r x d f g a o) (init o i j) body) ∧
    (∀ m e, Diagram E o d m e → Reflected E P T r m → E o m → E x m →
      (∀ i j, graphValue E e i r → graphValue E e j x →
        ∀ a y, holds E o (oracles E r x d f g a y) (init o i j) body) →
      ∃ a, Binary E o a ∧ Matrix E o (wrap theory cover body) r x d f g a)

theorem frameExists (P : Programs) (T : Finset L.Sentence) :
    ∃ theory cover, ∀ {U : Type u} [Nonempty U] {F : U → U → Prop} {w r : U}
      {B : Machine F w}, Context B P →
      (∀ (S : Set U) [Nonempty S], Down F S → Models (sub F S) T → Agreement F S P) →
      setIncl F r w → Frame F w P r T theory cover := by
  obtain ⟨theory,ht⟩ := compileTheory.{u} T
  obtain ⟨cover,hc⟩ := levelCheck.{u} P T 2 1
  refine ⟨theory,cover,?_⟩
  intro U _ F w r B ctx agree hr body x d f g dx
  have H := ctx.H
  have ho := ctx.ho
  constructor
  · intro a mat
    obtain ⟨dg,mt,num,rest⟩ := (wrapIff H ho theory cover body r x d f g a).mp mat
    obtain ⟨m,e,diag⟩ := (diagramIff H ho r x d f g a).mp dg
    obtain ⟨i,hi,j,hj,mi,mj,cov,ok⟩ := rest w (fun _ => id)
    have names := namesOfNumerals H ho diag num
    have ir := matchSound H diag names hi hr mi
    have jx := matchSound H diag names hj dx mj
    have rm := (diag.2.2.1 r).mpr ⟨i,hi,ir⟩
    letI : Nonempty (domain F m) := ⟨⟨r,rm⟩⟩
    let V := oracles F r x d f g a w
    have model := (ht H ho diag (V := V) rfl).mp (mt w (fun _ => id))
    have inside := (hc (s := init w i j) (V := V) ctx agree diag rfl rfl ir rm model).1.mp cov
    exact ⟨m,e,i,j,diag,⟨diag.1,rm,model,inside⟩,ir,jx,ok⟩
  · rintro m e diag ⟨tr,rm,mt,cov⟩ wm xm ok
    letI : Nonempty (domain F m) := ⟨⟨r,rm⟩⟩
    obtain ⟨a,ba,full,num⟩ := numeralTable H ho diag (tr w wm)
    obtain ⟨i,hi,ir⟩ := (diag.2.2.1 r).mp rm
    obtain ⟨j,hj,jx⟩ := (diag.2.2.1 x).mp xm
    let V := oracles F r x d f g a
    refine ⟨a,ba,(wrapIff H ho theory cover body r x d f g a).mpr
      ⟨(diagramIff H ho r x d f g a).mpr ⟨m,e,diag⟩,
        fun y _ => (ht H ho diag (V := V y) rfl).mpr mt,num,?_⟩⟩
    intro y _
    exact ⟨i,hi,j,hj,matchComplete H diag full ir hr,matchComplete H diag full jx dx,
      (hc (s := init w i j) (V := V y) ctx agree diag rfl rfl ir rm mt).1.mpr cov,
      ok i j ir jx a y⟩

end Test

/-- Only the residual history check runs inside the two parameter binders.
It can be specialized to levels satisfying a larger finite part of ZF. -/
def HistoryTest (E : M → M → Prop) (o : M) (P : Programs) (r : M)
    (T : Finset L.Sentence) (R : M → M → Prop) (body : Bool → Test) :=
  ∀ b x d f g m e i j, setIncl E x o → Binary E o d → Binary E o f → Binary E o g →
    Diagram E o d m e → Reflected E P T r m → graphValue E e i r → graphValue E e j x →
    ∀ a y, Test.holds E o (Test.oracles E r x d f g a y) (Test.init o i j) (body b) ↔
      LocalRecord E o P r R b x d f g

theorem checksFromFrame {T : Finset L.Sentence} {B : Machine E o}
    {theory cover : Test} {body : Bool → Test} (ctx : Context B P)
    (ac : Core.satisfies E Core.choiceAx default)
    (hT : (T : L.Theory) ⊆ Core.ZF)
    (agree : ∀ (S : Set M) [Nonempty S], Down E S → Models (sub E S) T → Agreement E S P)
    (hr : setIncl E r o) (cov : ∀ x, x ∈ relativeL E P r)
    (L : Laws E P true r ord c)
    (bounds : StageBounds E P o r) (stages : RealStages E P o r) (O : RealOrder E o r c)
    (frame : Test.Frame E o P r T theory cover)
    (hist : HistoryTest E o P r T (At E true r c) body) :
    Checks E o P r (At E true r c) (fun b => Test.wrap theory cover (body b)) := by
  obtain ⟨A,dom,W⟩ := realWell ctx.H ctx cov L O
  intro h run b x dx
  constructor
  · intro right
    obtain ⟨d,f,g,m,e,bd,bf,bg,diag,ref,om,xm,rec'⟩ :=
      reflectedRecord ctx ac hT agree hr cov L bounds stages run dx
    have loc := (localRecordIff ctx.H L dom W run dx bg b).mpr ⟨right,rec'⟩
    obtain ⟨a,ba,mat⟩ := (frame (body b) x d f g dx).2 m e diag ref om xm
      (fun i j ir jx a y => (hist b x d f g m e i j dx bd bf bg diag ref ir jx a y).mpr loc)
    exact ⟨d,f,g,a,bd,bf,bg,ba,mat⟩
  · intro d f g a bd bf bg _ mat
    obtain ⟨m,e,i,j,diag,ref,ir,jx,ok⟩ := (frame (body b) x d f g dx).1 a mat
    exact (localRecordIff ctx.H L dom W run dx bg b).mp
      ((hist b x d f g m e i j dx bd bf bg diag ref ir jx a o).mp ok)

def UniformHistory.{v} (P : Programs) (q c : Form (Fin 3))
    (T : Finset L.Sentence) (body : Bool → Test) : Prop :=
  ∀ {N : Type v} [Nonempty N] (F : N → N → Prop) (w r : N) (B : Machine F w),
    Context B P → B.codeSets → Core.satisfies F Core.choiceAx default →
    (∀ (U : Set N) [Nonempty U], Down F U → Models (sub F U) T → Agreement F U P) →
    setIncl F r w → (∀ x, x ∈ relativeL F P r) → Laws F P true r q c →
    StageBounds F P w r → RealStages F P w r → RealOrder F w r c →
    HistoryTest F w P r T (At F true r c) body

theorem ofUniformHistory {T : Finset L.Sentence} {body : Bool → Test}
    (hT : (T : L.Theory) ⊆ Core.ZF)
    (outer : ∀ {N : Type u} [Nonempty N] (F : N → N → Prop), modelsZF F →
      (∀ (U : Set N) [Nonempty U], Down F U → Models (sub F U) T → Agreement F U P) ∧
      ∀ w, leastInductive F w → ∀ a, setIncl F a w →
        let S := relativeL F P a
        Core.innerModel F Core.ZFC S ∧
        (∃ B : Machine F w, B.Laws ∧ B.represents P ∧ B.codeSets) ∧
        ∃ (_ : Nonempty S) (v r : S), v.val = w ∧ r.val = a ∧ InClass F P ord c S v r ∧
          (∃ B : Machine (sub F S) v, Context B P ∧ B.codeSets))
    (build : UniformHistory.{u} P ord c T body) : Expected.bernstein.{u} := by
  obtain ⟨theory,cover,wrap⟩ := Test.frameExists.{u} P T
  refine ⟨P,ord,c,fun b => Test.wrap theory cover (body b),?_⟩
  intro N _ F H w hw a ha
  obtain ⟨K,machine,ne,v,r,hv,hr,I,⟨B,ctx,codes⟩⟩ := (outer F H).2 w hw a ha
  refine ⟨K,machine,ne,v,r,hv,hr,I,?_⟩
  let S := relativeL F P a
  let J := sub F S
  have ac : Core.satisfies J Core.choiceAx default := K.2.2 _ ((memZFC _).mpr (.inl rfl))
  obtain ⟨_,dr,cov,L,bounds,stages,O⟩ := I
  have agree := (outer J ctx.H).1
  have hist := build J v r B ctx codes ac agree dr cov L bounds stages O
  obtain ⟨A,dom,W⟩ := realWell ctx.H ctx cov L O
  exact assemble ctx.H dom W (perfectTreeCodes ctx.H ctx.ho)
    (canonicalRun ctx.H ctx.ho dom W L bounds stages (freshPaths ctx.H ctx.ho ac dom))
    (checksFromFrame ctx ac hT agree dr cov L bounds stages O (wrap ctx agree dr) hist)


open private graphExt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

theorem diagramUnique (H : modelsZF E) {d m n e f}
    (p : Diagram E o d m e) (q : Diagram E o d n f) : m = n ∧ e = f := by
  have ext := (extensionalitySemantics E).mp (H _ (by simp [memZF]))
  have eq : e = f := by
    apply graphExt H p.2.1 q.2.1
    intro i
    by_contra bad
    let Q := fun j => ¬ ∀ x, graphValue E e j x ↔ graphValue E f j x
    obtain ⟨A,hA⟩ := separate H o Q (graphAgreement E e f).neg
    have io : E i o := by
      by_contra no
      exact bad fun x => iff_of_false (fun h => no ((p.2.1.1.1 i).mpr ⟨x,h⟩))
        (fun h => no ((q.2.1.1.1 i).mpr ⟨x,h⟩))
    obtain ⟨j,hj,minimal⟩ := enumerationFounded H p.2.1 p.2.2.2 A
      (fun k hk => ((hA k).mp hk).1) ⟨i,(hA i).mpr ⟨io,bad⟩⟩
    obtain ⟨jo,fail⟩ := (hA j).mp hj
    have prev (k) (ko : E k o) (kj : graphValue E d k j) :
        ∀ z, graphValue E e k z ↔ graphValue E f k z := by
      by_contra h
      exact minimal k ((hA k).mpr ⟨ko,h⟩) kj
    obtain ⟨x,jx⟩ := (p.2.1.1.1 j).mp jo
    obtain ⟨y,jy⟩ := (q.2.1.1.1 j).mp jo
    have eq : x = y := by
      apply ext
      intro z
      constructor
      · intro zx
        obtain ⟨k,ko,kz⟩ := (p.2.2.1 z).mp (p.1 x ((p.2.2.1 x).mpr ⟨j,jo,jx⟩) z zx)
        have kj := (p.2.2.2 k j z x kz jx).mpr zx
        exact (q.2.2.2 k j z y ((prev k ko kj z).mp kz) jy).mp kj
      · intro zy
        obtain ⟨k,ko,kz⟩ := (q.2.2.1 z).mp (q.1 y ((q.2.2.1 y).mpr ⟨j,jo,jy⟩) z zy)
        have kj := (q.2.2.2 k j z y kz jy).mpr zy
        exact (p.2.2.2 k j z x ((prev k ko kj z).mpr kz) jx).mp kj
    subst y
    exact fail fun z => ⟨fun hz => (p.2.1.1.2 j jo).unique jx hz ▸ jy,
      fun hz => (q.2.1.1.2 j jo).unique jy hz ▸ jx⟩
  subst f
  exact ⟨ext _ _ fun z => (p.2.2.1 z).trans (q.2.2.1 z).symm,rfl⟩

theorem readRowGraph (H : modelsZF E) {m e d} (diag : Diagram E o d m e) (t : M) :
    ∃ u, ∀ x y, graphValue E u x y ↔ ReadRow E e t x y := by
  have defn : Reflection.D E (fun s : Bool → M => ReadRow E e t (s true) (s false)) := by
    unfold ReadRow
    apply Reflection.D.ex
    apply Reflection.D.ex
    exact (graphDef E e (some none) (some (some true))).and
      ((graphDef E e none (some (some false))).and (graphDef E t (some none) none))
  obtain ⟨_,p,v,hp⟩ := Reflection.D.binary (R := ReadRow E e t) defn
  obtain ⟨u,_,hu⟩ := relationOf H m m _ p v hp
  refine ⟨u,fun x y => (hu x y).trans ⟨fun h => h.2.2,fun h => ?_⟩⟩
  obtain ⟨j,k,jx,ky,jk⟩ := h
  exact ⟨(diag.2.2.1 x).mpr ⟨j,(diag.2.1.1.1 j).mpr ⟨x,jx⟩,jx⟩,
    (diag.2.2.1 y).mpr ⟨k,(diag.2.1.1.1 k).mpr ⟨y,ky⟩,ky⟩,⟨j,k,jx,ky,jk⟩⟩

omit [Nonempty M] in
theorem stepTransport {t : M} (hp : Step D R good path p t)
    (here : ∀ b z, p b t z ↔ q b t z)
    (before : ∀ s, D s → R s t → ∀ b z, p b s z ↔ q b s z) :
    Step D R good path q t := by
  have eq (z) : Free D R p t z ↔ Free D R q t z :=
    and_congr_right' (and_congr_right' (forall_congr' fun i =>
      forall_congr' fun di => forall_congr' fun l => forall_congr' fun b =>
        not_congr (before i di l b z)))
  unfold Step at hp ⊢
  simp only [eq,here] at hp
  exact hp

theorem decodedIff {B : Machine E o} (ctx : Context B P) (L : Laws E P true r ord c)
    {i m A d e x f g} (oi : isOrdSet E i) (li : OrdinalRec.limitAt E i)
    (ci : injectsInto E i o) (lev : level E P false true r i m)
    (dom : ∀ z, E z A ↔ setIncl E z o) (W : Well E A (At E true r c))
    (diag : Diagram E o d m e) (dx : setIncl E x o) (xm : E x m) (b : Bool) :
    Decoded E o m e (At E true r c) b x f g ↔ LocalRecord E o P r (At E true r c) b x d f g := by
  let p := fun l : Bool => ReadRow E e (if l then g else f)
  constructor
  · rintro ⟨tab,run,bit⟩
    choose h hh using fun l : Bool => readRowGraph ctx.H diag (if l then g else f)
    have eq : (fun l => graphValue E (h l)) = p :=
      funext fun l => funext fun y => funext fun z => propext (hh l y z)
    refine ⟨h,i,m,e,oi,li,ci,lev,xm,diag.2.1,diag.2.2.1,?_,?_,bit⟩
    · intro j k u v ju kv
      exact ⟨diag.2.2.2 j k u v ju kv,fun l => (tab j k u v ju kv l).trans
        (and_congr_right' (and_congr_right' (hh l u v).symm))⟩
    · intro t dt lt
      have tm := lt.elim (levelDown ctx.H L oi lev xm) (fun l => l.symm ▸ xm)
      rw [eq]
      exact ⟨tm,run t tm dt lt⟩
  · rintro ⟨h,j,n,a,_,_,_,jn,_,ge,onto,tab,run,bit⟩
    have tr := ((hierarchyLaws ctx false true r).2.1 j n jn).2.1
    obtain ⟨rfl,rfl⟩ := diagramUnique ctx.H diag
      (show Diagram E o d n a from ⟨tr,ge,onto,fun i k u v iu kv => (tab i k u v iu kv).1⟩)
    have eq (u) (du : setIncl E u o) (lu : At E true r c u x ∨ u = x) (l : Bool) (v) :
        graphValue E (h l) u v ↔ p l u v := by
      constructor
      · intro uv
        have vm := (pickDomain (run u du lu).2 l v uv).2
        obtain ⟨s,_,su⟩ := (onto u).mp (run u du lu).1
        obtain ⟨k,_,kv⟩ := (onto v).mp vm
        exact ⟨s,k,su,kv,((tab s k u v su kv).2 l).mpr ⟨du,lu,uv⟩⟩
      · rintro ⟨s,k,su,kv,sk⟩
        exact (((tab s k u v su kv).2 l).mp sk).2.2
    refine ⟨?_,?_,bit⟩
    · intro s k u v su kv l
      exact ((tab s k u v su kv).2 l).trans
        (and_congr_right fun du => and_congr_right fun lu => eq u du lu l v)
    · intro t _ dt lt
      apply stepTransport (run t dt lt).2 (eq t dt lt)
      intro s ds st
      refine eq s ds.1 (.inl ?_)
      rcases lt with tx | rfl
      · exact W.2.2.2 s ((dom s).mpr ds.1) t ((dom t).mpr dt) x ((dom x).mpr dx) st tx
      · exact st

/-- The quantifiers used in the history test have the ambient model's
natural numbers as their range, even when these are nonstandard. -/
theorem historyQuantifiers : History.Quantifiers.{u} := by
  intro U _ F w V s k H hw sk p
  exact ⟨Test.holds_someNat H hw sk p, Test.holds_allNat H hw sk p⟩

/-- Compile the atomic formulas for the history in a diagram whose names
may repeat.  These are formulas with no initially bound variables. -/
theorem historyCompiler : History.Compiler.{u} := by
  intro n φ regs w
  obtain ⟨t,ht⟩ := Test.compileFormula.{u,u} φ regs Fin.elim0 w
  refine ⟨t,?_⟩
  intro U _ F o d m e _ V s H ho diag edge sw z names
  exact ht H ho sw (presentationOfDiagram H diag edge) z default names (fun i => Fin.elim0 i)

private theorem omegaEq (H : modelsZF E) {a b : M}
    (ha : leastInductive E a) (hb : leastInductive E b) : a = b :=
  (extensionalitySemantics E).mp (H _ (by simp [memZF])) a b fun x =>
    ⟨ha.2 b hb.1 x,hb.2 a ha.1 x⟩

/-- Reflect the union of the two finite fragments.  On its transitive
collapse the order and the tree formulas are simultaneously correct, so
the uniform history test is the local recursion check for this very level. -/
theorem bernstein : Expected.bernstein.{u} := by
  classical
  obtain ⟨P,T,q,c,hT,ordData⟩ := BernsteinOrder.bernsteinOrder.{u}
  obtain ⟨U,realF,goodF,pathF,hU,treeData⟩ := treeAgreement.{u}
  let forms : History.Forms := ⟨realF,goodF,pathF,c⟩
  obtain ⟨body,check⟩ := History.compileHistory.{u} historyQuantifiers historyCompiler forms
  have frag : (↑(T ∪ U) : L.Theory) ⊆ Core.ZF := by
    intro σ h
    exact (Finset.mem_union.mp h).elim (fun ht => hT ht) (fun hu => hU hu)
  refine ofUniformHistory (P := P) (ord := q) (c := c) (T := T ∪ U)
    (body := body) frag ?_ ?_
  · intro N _ F Z
    obtain ⟨agree,step⟩ := ordData F Z
    refine ⟨fun S _ down mt => agree S down (fun σ h => mt σ (Finset.mem_union_left _ h)),?_⟩
    intro w hw a ha
    obtain ⟨_,K,_,_,ne,v,r,hv,hr,I⟩ := step w hw a ha
    let S := relativeL F P a
    let J := sub F S
    have ZJ : modelsZF J := fun σ h => K.2.2 σ ((memZFC σ).mpr (.inr h))
    obtain ⟨m,hm,_,_,⟨B,l,rep,codes,L,syn,_⟩,_⟩ :=
      agree S K.1 (fun σ h => ZJ σ (hT h))
    obtain rfl := omegaEq ZJ hm I.1
    refine ⟨K,?_,ne,m,r,hv,hr,I,L,⟨ZJ,hm,syn.1,syn.2.1⟩,syn.2.2.1⟩
    rw [← hv]
    exact ⟨B,l,rep,codes⟩
  · intro N _ F w r B ctx _ _ agree dr cov L _ _ O
    have H := ctx.H
    have hw := ctx.ho
    have compare := ((ordData F H).2 w hw r dr).1
    obtain ⟨A,dom,W⟩ := realWell H ctx cov L O
    intro b x d f g m e i j dx bd bf bg diag ref ir jx a y
    obtain ⟨tr,rm,mt,inside⟩ := ref
    let S := domain F m
    letI : Nonempty S := ⟨⟨r,rm⟩⟩
    obtain ⟨v,hv,outer,_,_,st⟩ := agree S (fun s t h k => tr t k s h) mt
    have vw := omegaEq H outer hw
    have wm : F w m := vw ▸ v.property
    have inner : leastInductive (sub F S) ⟨w,wm⟩ :=
      (show v = (⟨w,wm⟩ : S) from Subtype.ext vw) ▸ hv
    have order := compare m tr rm wm (fun σ h => mt σ (Finset.mem_union_left _ h)) inside
    obtain ⟨real,goodTree,onPath⟩ := treeData F H w hw m tr wm
      (fun σ h => mt σ (Finset.mem_union_right _ h)) inner
    let world : History.World forms N := by
      refine ⟨F,w,d,m,e,f,g,r,x,i,j,At F true r c,H,hw,diag,bd,bf,bg,ir,jx,dr,dx,?_⟩
      intro _
      refine ⟨real,goodTree,onPath,?_⟩
      intro z t u zr _ _
      have eq : z = (⟨r,rm⟩ : S) := Subtype.ext zr
      subst z
      exact order t u
    obtain ⟨k,height,ok,lim,lev⟩ := identify ctx tr st ⟨r,rm⟩ inside
    have small := injectionTrans H (inclusionInjection H
      (show setIncl F k m from fun z hz => ((height z).mp hz).1)) (diagramSmall H hw diag)
    have xm := (diag.2.2.1 x).mpr ⟨j,(diag.2.1.1.1 j).mpr ⟨x,jx⟩,jx⟩
    exact (check world b a y).trans (decodedIff ctx L ok lim small lev dom W diag dx xm b)

end PC2D1.FND06.Bernstein
