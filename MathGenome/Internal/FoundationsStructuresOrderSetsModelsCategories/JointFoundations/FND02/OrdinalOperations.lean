import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.OrdinalOperations
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C02_02
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core Core.Omega Core.Arithmetic Core.OrdinalRec Core.ClassRec Core.Recursion
open private extSet two unionSet memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realEval voidEq nextEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private noSelf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder

namespace Iteration
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {a b c i j x y z : M}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "↑₁" x:max => some x
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))
local notation "↑₄" x:max => some (some (some (some x)))

def val (E : M → M → Prop) (q : Rel 1) (a b y : M) :=
  instanceRel E q (fun _ => a) b y

def app {α : Type} (q : Rel 1) (a b y : α) : Form α :=
  Core.relAt q (fun _ => a) y b

theorem appReal {α : Type} (q : Rel 1) (a b y : α) (s : α → M) :
    @Formula.Realize L M (Core.interpret E) α (app q a b y) s ↔ val E q (s a) (s b) (s y) := by
  let _ := Core.interpret E
  unfold app Core.relAt val instanceRel Core.satisfies
  rw [Formula.realize_relabel]
  apply iff_of_eq
  congr 1
  funext i
  rcases i with _|(_|i) <;> rfl

theorem ordReal {α : Type} (x : α) (s : α → M) :
    @Formula.Realize L M (Core.interpret E) α (Core.ordinal x) s ↔ isOrdSet E (s x) :=
  (ordinalRealize E s x).2.1

local macro "decode" : tactic => `(tactic|
  simp only [Core.satisfies, univClause, existClause, Formula.realize_inf, Formula.realize_sup,
    Formula.realize_iff, Formula.realize_imp, Formula.realize_not, realEval, appReal, ordReal,
    memReal, eqReal, Option.elim, Function.comp_def, Fin.cons_zero, Fin.cons_succ])

def lim : Rule 1 :=
  univ ((Core.mem v0 v1).iff (exist (exist (Core.eval v4 v1 v0 ⊓ Core.mem v2 v0))))

theorem limReal (a b g y : M) :
    ruleValue E lim (fun _ => a) b g y ↔
    ∀ t, E t y ↔ ∃ i z, graphValue E g i z ∧ E t z := by
  let _ := Core.interpret E
  unfold ruleValue lim
  decode

theorem limTotal (H : modelsZF E) (a b g : M) :
    ∃! y, ruleValue E lim (fun _ => a) b g y := by
  obtain ⟨r,hr,_⟩ := existsRange E H g
  obtain ⟨u,hu⟩ := unionSet H r
  have h : ∀ t, E t u ↔ ∃ i z, graphValue E g i z ∧ E t z := by
    intro t
    rw [hu]
    constructor
    · rintro ⟨z,hz,ht⟩
      obtain ⟨i,hi⟩ := (hr z).mp hz
      exact ⟨i,z,hi,ht⟩
    · rintro ⟨i,z,hi,ht⟩
      exact ⟨z,(hr z).mpr ⟨i,hi⟩,ht⟩
  exact ⟨u,(limReal ..).mpr h,fun y hy =>
    extSet H fun t => ((limReal ..).mp hy t).trans (h t).symm⟩

def stepRule (s : Rel 1) : Rule 1 := app s (↑₃ 0) v1 v0

theorem stepReal (s : Rel 1) (a b z y : M) :
    ruleValue E (stepRule s) (fun _ => a) b z y ↔ val E s a z y := by
  let _ := Core.interpret E
  unfold ruleValue stepRule
  decode

def pack (I : Rel 1) (q : Rel 2) : Rel 1 :=
  exist (app I (↑₃ 0) (↑₃ 0) v0 ⊓
    Core.relAt q (Fin.cons v0 (fun _ => ↑₃ 0)) v1 v2)

theorem packReal (I : Rel 1) (q : Rel 2) (a b y : M) :
    val E (pack I q) a b y ↔
      ∃ u, val E I a a u ∧ instanceRel E q (Fin.cons u (fun _ => a)) b y := by
  let _ := Core.interpret E
  unfold val instanceRel pack Core.satisfies
  rw [existClause]
  apply exists_congr
  intro u
  rw [Formula.realize_inf, appReal]
  refine and_congr_right fun _ => ?_
  unfold Core.relAt
  rw [Formula.realize_relabel]
  apply iff_of_eq
  congr 1
  funext i
  rcases i with _|(_|i)
  · rfl
  · rfl
  · refine Fin.cases ?_ (fun j => ?_) i <;> rfl

structure Run (E : M → M → Prop) (q s : Rel 1) (a u : M) (f : M → M) : Prop where
  code : ∀ b, isOrdSet E b → ∀ y, val E q a b y ↔ y = f b
  zero : ∀ b, isOrdSet E b → voidSet E b → f b = u
  succ : ∀ b, isOrdSet E b → ∀ i, nextSet E i b → val E s a (f i) (f b)
  cont : continuous E f

theorem iterate (I s : Rel 1) : ∃ q : Rel 1, ∀ {M : Type w} [Nonempty M]
    (E : M → M → Prop), modelsZF E → ∀ a u,
    (∀ y, val E I a a y ↔ y = u) → (∀ z, ∃! y, val E s a z y) →
    ∃ f, Run E q s a u f := by
  obtain ⟨p,hp⟩ := ordinalCaseRule.{w} (stepRule s) lim
  obtain ⟨r,hr⟩ := transfiniteRecursion.{w} p
  refine ⟨pack I r,?_⟩
  intro M _ E H a u hi hs
  let v : Fin 2 → M := Fin.cons u (fun _ => a)
  obtain ⟨real,tot⟩ := hp E H (fun _ => a) u
  have ht : total E p v := by
    apply tot
    · intro t _ z
      simp only [stepReal]
      exact hs z
    · exact fun b _ _ g _ => limTotal H a b g
  have sol := (hr E H v ht).1
  classical
  let f := fun b => if h : isOrdSet E b then (sol.2 b h).1.exists.choose else u
  have eqv (b) (hb : isOrdSet E b) (y) : instanceRel E r v b y ↔ y = f b := by
    have hf : instanceRel E r v b (f b) := by
      dsimp only [f]
      rw [dite_eq_left hb]
      exact (sol.2 b hb).1.exists.choose_spec
    exact ⟨fun h => (sol.2 b hb).1.unique h hf, fun h => h.symm ▸ hf⟩
  have recEq (b) (hb : isOrdSet E b) : ∃ g, graphOn E g b ∧
      (∀ i, E i b → ∀ y, graphValue E g i y ↔ y = f i) ∧
      byCasesRule E (fun _ => a) (stepRule s) lim u b g (f b) := by
    obtain ⟨g,hg,h,y,hy,step⟩ := (sol.2 b hb).2
    rw [(eqv b hb y).mp hy] at step
    exact ⟨g,hg,fun i e z => (h i e z).trans (eqv i (ordMember hb e) z),
      (real b g _).mp step⟩
  refine ⟨f,?_,?_,?_,?_⟩
  · intro b hb y
    rw [packReal]
    simp only [hi, exists_eq_left]
    exact eqv b hb y
  · intro b hb h
    obtain ⟨_,_,_,k⟩ := recEq b hb
    exact k.1 h
  · intro b hb i h
    obtain ⟨g,_,l,k⟩ := recEq b hb
    exact (stepReal ..).mp (k.2.1 i h _ ((l i ((h i).mpr (.inr rfl)) _).mpr rfl))
  · intro b hb h t
    obtain ⟨g,hg,l,k⟩ := recEq b hb
    rw [(limReal ..).mp (k.2.2 h) t]
    constructor
    · rintro ⟨i,z,hz,ht⟩
      have e := (hg.1.1 i).mpr ⟨z,hz⟩
      exact ⟨i,e,((l i e z).mp hz) ▸ ht⟩
    · rintro ⟨i,e,ht⟩
      exact ⟨i,_,(l i e _).mpr rfl,ht⟩

omit [Nonempty M] in
theorem prev (h : nextSet E i b) : E i b := (h i).mpr (.inr rfl)

theorem successorOf (H : modelsZF E) (a : M) : ∃! b, nextSet E a b := by
  obtain ⟨s,hs⟩ := two H a a
  obtain ⟨p,hp⟩ := two H a s
  obtain ⟨u,hu⟩ := unionSet H p
  have h : nextSet E a u := by
    intro t
    unfold twoSet at hp hs
    simp only [hu, hp, or_and_right, exists_or, exists_eq_left, hs, or_self]
  exact ⟨u,h,fun _ k => nextEq H k h⟩

theorem succOrd (H : modelsZF E) (ha : isOrdSet E a) (h : nextSet E a b) :
    isOrdSet E b := by
  have ho : ∀ t, E t b → isOrdSet E t := by
    intro t ht
    rcases (h t).mp ht with e|rfl
    · exact ordMember ha e
    · exact ha
  refine ⟨?_,ordinalsWellOrdered H ho⟩
  intro t ht u hu
  apply (h u).mpr
  left
  rcases (h t).mp ht with e|rfl
  · exact ha.1 _ e _ hu
  · exact hu

omit [Nonempty M] in
theorem casesOrd (b : M) : voidSet E b ∨ (∃ i, nextSet E i b) ∨ limitAt E b := by
  by_cases h : voidSet E b
  · exact .inl h
  by_cases k : ∃ i, nextSet E i b
  · exact .inr (.inl k)
  exact .inr (.inr ⟨h,k⟩)

omit [Nonempty M] in
theorem inhabitedOf (h : ¬ voidSet E b) : ∃ i, E i b :=
  Classical.byContradiction fun k => h fun i hi => k ⟨i,hi⟩

theorem later (H : modelsZF E) (hb : isOrdSet E b) (hl : limitAt E b) (hi : E i b) :
    ∃ j, E j b ∧ E i j := by
  obtain ⟨s,hs,_⟩ := successorOf H i
  have sub : setIncl E s b := by
    intro t ht
    exact ((hs t).mp ht).elim (hb.1 i hi t) (fun e => e.symm ▸ hi)
  exact ⟨s,(ordinalComparison E H s b (succOrd H (ordMember hb hi) hs) hb).2.2.2.2.mpr
    ⟨sub,fun e => hl.2 ⟨i,e ▸ hs⟩⟩,prev hs⟩

theorem ind (H : modelsZF E) (P : M → Prop) {n} (p : Dom n) (v : Fin n → M)
    (real : ∀ b, isOrdSet E b → (satisfies E p (fun i => i.elim b v) ↔ P b))
    (step : ∀ b, isOrdSet E b → (∀ i, E i b → P i) → P b) :
    ∀ b, isOrdSet E b → P b := by
  intro b hb
  apply (real b hb).mp
  apply transfiniteInduction E H ⟨n,p,v⟩ _ b hb
  exact fun x hx ih => (real x hx).mpr (step x hx fun i hi =>
    (real i (ordMember hx hi)).mp (ih i hi))

variable {q s : Rel 1} {u : M} {f : M → M}

theorem Run.ord (r : Run E q s a u f) (H : modelsZF E) (hu : isOrdSet E u)
    (hs : ∀ x, isOrdSet E x → ∀ y, val E s a x y → isOrdSet E y) :
    ∀ b, isOrdSet E b → isOrdSet E (f b) := by
  refine ind H (fun b => isOrdSet E (f b)) (exist (app q (↑₂ 0) v1 v0 ⊓ Core.ordinal v0)) (fun _ : Fin 1 => a) ?_ ?_
  · intro b hb
    let _ := Core.interpret E
    decode
    simp only [r.code b hb, exists_eq_left]
  intro b hb ih
  rcases casesOrd (E := E) b with h|⟨i,hi⟩|h
  · rwa [r.zero b hb h]
  · exact hs _ (ih i (prev hi)) _ (r.succ b hb i hi)
  · have sub : ∀ x, E x (f b) → isOrdSet E x := by
      intro x hx
      obtain ⟨i,e,k⟩ := (r.cont b hb h x).mp hx
      exact ordMember (ih i e) k
    refine ⟨?_,ordinalsWellOrdered H sub⟩
    intro x hx y hy
    obtain ⟨i,e,k⟩ := (r.cont b hb h x).mp hx
    exact (r.cont b hb h y).mpr ⟨i,e,(ih i e).1 x k y hy⟩

theorem Run.strict (r : Run E q s a u f) (H : modelsZF E)
    (ho : ∀ b, isOrdSet E b → isOrdSet E (f b))
    (hs : ∀ b, isOrdSet E b → ∀ i, nextSet E i b → E (f i) (f b)) :
    increasing E f := by
  intro b hb i hi
  suffices ∀ c, isOrdSet E c → E i c → E (f i) (f c) from this b hb hi
  refine ind H (fun c => E i c → E (f i) (f c)) ((Core.mem (↑₁ 1) v0).imp
    (exist (app q (↑₂ 0) v1 v0 ⊓ Core.mem (↑₂ 2) v0))) ![a,i,f i] ?_ ?_
  · intro c hc
    let _ := Core.interpret E
    decode
    change (_ → ∃ y, val E q a c y ∧ E (f i) y) ↔ _
    simp only [r.code c hc, exists_eq_left]
    rfl
  intro c hc ih e
  rcases casesOrd (E := E) c with h|⟨j,hj⟩|h
  · exact (h i e).elim
  · rcases (hj i).mp e with k|rfl
    · exact (ho c hc).1 _ (hs c hc j hj) _ (ih j (prev hj) k)
    · exact hs c hc _ hj
  · obtain ⟨j,hj,k⟩ := later H hc h e
    exact (r.cont c hc h _).mpr ⟨j,hj,ih j hj k⟩

-- Every member first appears at the initial stage or at some successor.
theorem Run.first (r : Run E q s a u f) (H : modelsZF E)
    (hb : isOrdSet E b) (hx : E x (f b)) (hn : ¬ E x u) :
    ∃ i, E i b ∧ ¬ E x (f i) ∧ ∃ j, nextSet E i j ∧ E x (f j) := by
  by_contra bad
  have aux : ∀ c, isOrdSet E c → (E c b ∨ c = b) → ¬ E x (f c) := by
    refine ind H (fun c => (E c b ∨ c = b) → ¬ E x (f c)) ((Core.mem v0 (↑₁ 1) ⊔ Core.eq v0 (↑₁ 1)).imp
      (exist (app q (↑₂ 0) v1 v0 ⊓ Core.mem (↑₂ 2) v0)).not) ![a,b,x] ?_ ?_
    · intro c hc
      let _ := Core.interpret E
      decode
      change (_ → ¬ ∃ y, val E q a c y ∧ E x y) ↔ _
      simp only [r.code c hc, exists_eq_left]
      rfl
    intro c hc ih le e
    have sub : setIncl E c b := (ordinalComparison E H c b hc hb).2.2.2.1.mpr le
    rcases casesOrd (E := E) c with h|⟨i,hi⟩|h
    · rw [r.zero c hc h] at e
      exact hn e
    · have k := sub i (prev hi)
      exact bad ⟨i,k,ih i (prev hi) (.inl k),c,hi,e⟩
    · obtain ⟨i,hi,k⟩ := (r.cont c hc h x).mp e
      exact ih i hi (.inl (sub i hi)) k
  exact aux b hb (.inr rfl) hx

def initial : Rel 1 := Core.eq v0 (↑₂ 0)
def advance : Rel 1 := Core.successor v1 v0
def startZero : Rel 1 := Core.empty v0
def startOne : Rel 1 := exist (Core.empty v0 ⊓ Core.successor v0 v1)
def rightStep (q : Rel 1) : Rel 1 :=
  (Core.ordinal v1 ⊓ app q v1 (↑₂ 0) v0) ⊔ ((Core.ordinal v1).not ⊓ Core.eq v0 v1)

theorem initialReal (a y : M) : val E initial a a y ↔ y = a := by
  let _ := Core.interpret E
  unfold val instanceRel initial
  decode

theorem advanceReal (a x y : M) : val E advance a x y ↔ nextSet E x y := by
  let _ := Core.interpret E
  unfold val instanceRel advance Core.successor nextSet
  decode

theorem zeroReal (a y : M) : val E startZero a a y ↔ voidSet E y := by
  let _ := Core.interpret E
  unfold val instanceRel startZero Core.empty voidSet
  decode

theorem oneReal (a y : M) : val E startOne a a y ↔ one E y := by
  let _ := Core.interpret E
  unfold val instanceRel startOne Core.empty Core.successor one voidSet nextSet
  decode

theorem rightReal (q : Rel 1) (a x y : M) : val E (rightStep q) a x y ↔
    isOrdSet E x ∧ val E q x a y ∨ ¬ isOrdSet E x ∧ y = x := by
  let _ := Core.interpret E
  unfold val instanceRel rightStep
  decode
  rfl

variable {A B C : Rel 1} {add mul pow : M → M → M}

def Closed (E : M → M → Prop) (A : Rel 1) (add : M → M → M) :=
  ∀ a, isOrdSet E a → coded E A add a

theorem rightEq (h : Closed E A add) (ha : isOrdSet E a) (hx : isOrdSet E x) (y : M) :
    val E (rightStep A) a x y ↔ y = add x a := by
  rw [rightReal]
  simp only [hx, true_and, not_true_eq_false, false_and, or_false]
  exact (h x hx a ha).2 y

theorem rightTotal (h : Closed E A add) (ha : isOrdSet E a) (x : M) :
    ∃! y, val E (rightStep A) a x y := by
  by_cases hx : isOrdSet E x
  · exact ⟨_,(rightEq h ha hx _).mpr rfl,fun _ hy => (rightEq h ha hx _).mp hy⟩
  · simp only [rightReal,hx,false_and,not_false_eq_true,true_and,false_or]
    exact ⟨x,rfl,fun _ hy => hy⟩

theorem rightOrd (h : Closed E A add) (ha : isOrdSet E a)
    (r : Run E q (rightStep A) a u f) (H : modelsZF E) (hu : isOrdSet E u) :
    ∀ b, isOrdSet E b → isOrdSet E (f b) := by
  apply r.ord H hu
  intro x hx y hy
  rw [(rightEq h ha hx y).mp hy]
  exact (h x hx a ha).1

omit [Nonempty M] in
theorem chooseOp (P : M → Prop) (R : M → (M → M) → Prop)
    (h : ∀ a, P a → ∃ f, R a f) : ∃ op : M → M → M, ∀ a, P a → R a (op a) := by
  classical
  exact ⟨fun a => if e : P a then (h a e).choose else id,fun a ha => by
    simp only [dite_eq_left ha]
    exact (h a ha).choose_spec⟩

structure SumLaws (E : M → M → Prop) [Nonempty M] (A : Rel 1) (add : M → M → M) : Prop where
  closed : Closed E A add
  run : ∀ a, isOrdSet E a → Run E A advance a a (add a)

theorem sums : ∃ A : Rel 1, ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
    modelsZF E → ∃ add, SumLaws E A add := by
  obtain ⟨A,h⟩ := iterate.{w} initial advance
  refine ⟨A,?_⟩
  intro M _ E H
  obtain ⟨add,r⟩ := chooseOp (isOrdSet E) (fun a f => Run E A advance a a f) (by
    intro a _
    apply h E H a a (initialReal a)
    intro z
    simp only [advanceReal]
    exact successorOf H z)
  refine ⟨add,?_,r⟩
  intro a ha b hb
  refine ⟨(r a ha).ord H ha ?_ b hb,(r a ha).code b hb⟩
  exact fun _ hx _ hy => succOrd H hx ((advanceReal ..).mp hy)

namespace SumLaws
variable (d : SumLaws E A add)
include d

theorem ord (ha : isOrdSet E a) (hb : isOrdSet E b) : isOrdSet E (add a b) :=
  (d.closed a ha b hb).1

theorem succ (ha : isOrdSet E a) (hb : isOrdSet E b) (h : nextSet E i b) :
    nextSet E (add a i) (add a b) :=
  (advanceReal ..).mp ((d.run a ha).succ b hb i h)

theorem strict (H : modelsZF E) (ha : isOrdSet E a) : increasing E (add a) :=
  (d.run a ha).strict H (fun _ hb => d.ord ha hb) fun _ hb _ h => prev (d.succ ha hb h)

theorem left (H : modelsZF E) (ha : isOrdSet E a) (hb : isOrdSet E b) :
    setIncl E a (add a b) := by
  obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists E H
  obtain ⟨z,hz,h⟩ := ho.1.1
  have oz : isOrdSet E z := ⟨fun t e => (h t e).elim,
    ordinalsWellOrdered H fun t e => (h t e).elim⟩
  rcases (ordinalComparison E H z b oz hb).1 with e|e|e
  · have k := d.strict H ha b hb z e
    rw [(d.run a ha).zero z oz h] at k
    exact (d.ord ha hb).1 _ k
  · subst b
    rw [(d.run a ha).zero z oz h]
    exact fun _ => id
  · exact (h _ e).elim

theorem range (H : modelsZF E) (ha : isOrdSet E a) (hb : isOrdSet E b) (x : M) :
    E x (add a b) ↔ E x a ∨ ∃ i, E i b ∧ x = add a i := by
  constructor
  · intro hx
    by_cases e : E x a
    · exact .inl e
    obtain ⟨i,hi,k,j,hj,l⟩ := (d.run a ha).first H hb hx e
    exact .inr ⟨i,hi,((d.succ ha (succOrd H (ordMember hb hi) hj) hj x).mp l).resolve_left k⟩
  · rintro (e|⟨i,hi,rfl⟩)
    · exact d.left H ha hb x e
    · exact d.strict H ha b hb i hi

theorem weak (H : modelsZF E) (ha : isOrdSet E a) (hb : isOrdSet E b) (h : setIncl E a b) :
    ∀ c, isOrdSet E c → setIncl E (add a c) (add b c) := by
  refine ind H (fun c => setIncl E (add a c) (add b c))
    (exist (app A (↑₂ 0) v1 v0 ⊓ exist (app A (↑₃ 1) v2 v0 ⊓
      univ ((Core.mem v0 v2).imp (Core.mem v0 v1))))) ![a,b] ?_ ?_
  · intro c hc
    let _ := Core.interpret E
    decode
    change (∃ y, instanceRel E A (fun _ => a) c y ∧ ∃ z,
      instanceRel E A (fun _ => b) c z ∧ setIncl E y z) ↔ _
    simp only [(d.closed a ha c hc).2,(d.closed b hb c hc).2,exists_eq_left]
  intro c hc ih x hx
  rcases (d.range H ha hc x).mp hx with e|⟨i,hi,rfl⟩
  · exact d.left H hb hc _ (h _ e)
  have oi := ordMember hc hi
  rcases (ordinalComparison E H _ _ (d.ord ha oi) (d.ord hb oi)).2.2.2.1.mp (ih i hi) with e|e
  · exact (d.ord hb hc).1 _ (d.strict H hb c hc i hi) _ e
  · rw [e]
    exact d.strict H hb c hc i hi

theorem assoc (H : modelsZF E) (ha : isOrdSet E a) (hb : isOrdSet E b) :
    ∀ c, isOrdSet E c → add (add a b) c = add a (add b c) := by
  have ab := d.ord ha hb
  refine ind H (fun c => add (add a b) c = add a (add b c))
    (exist (app A (↑₂ 0) v1 v0 ⊓ exist (app A (↑₃ 1) v2 v0 ⊓
      app A (↑₃ 2) v0 v1))) ![add a b,b,a] ?_ ?_
  · intro c hc
    let _ := Core.interpret E
    decode
    change (∃ y, instanceRel E A (fun _ => add a b) c y ∧ ∃ z,
      instanceRel E A (fun _ => b) c z ∧ instanceRel E A (fun _ => a) z y) ↔ _
    simp only [(d.closed _ ab c hc).2,(d.closed b hb c hc).2,exists_eq_left,
      (d.closed a ha _ (d.ord hb hc)).2]
  intro c hc ih
  apply extSet H
  intro x
  rw [d.range H ab hc, d.range H ha hb, d.range H ha (d.ord hb hc)]
  constructor
  · rintro ((e|⟨i,hi,rfl⟩)|⟨i,hi,rfl⟩)
    · exact .inl e
    · exact .inr ⟨i,d.left H hb hc i hi,rfl⟩
    · exact .inr ⟨_,d.strict H hb c hc i hi,ih i hi⟩
  · rintro (e|⟨i,hi,rfl⟩)
    · exact .inl (.inl e)
    rcases (d.range H hb hc i).mp hi with e|⟨j,hj,rfl⟩
    · exact .inl (.inr ⟨i,e,rfl⟩)
    · exact .inr ⟨j,hj,(ih j hj).symm⟩
end SumLaws

theorem lower (H : modelsZF E) (ha : isOrdSet E a) (hb : isOrdSet E b)
    (h : setIncl E a b) (e : E b c) (hc : isOrdSet E c) : E a c := by
  rcases (ordinalComparison E H _ _ ha hb).2.2.2.1.mp h with k|k
  · exact hc.1 _ e _ k
  · exact k.symm ▸ e

theorem Run.inflate (r : Run E q s a u f) (H : modelsZF E)
    (ho : ∀ b, isOrdSet E b → isOrdSet E (f b)) (h : increasing E f) :
    ∀ b, isOrdSet E b → setIncl E b (f b) := by
  refine ind H (fun b => setIncl E b (f b))
    (exist (app q (↑₂ 0) v1 v0 ⊓ univ ((Core.mem v0 v2).imp (Core.mem v0 v1))))
      (fun _ : Fin 1 => a) ?_ ?_
  · intro b hb
    let _ := Core.interpret E
    decode
    simp only [r.code b hb,exists_eq_left]
    rfl
  intro b hb ih i hi
  exact lower H (ordMember hb hi) (ho i (ordMember hb hi)) (ih i hi) (h b hb i hi) (ho b hb)

theorem emptyOrd (H : modelsZF E) (h : voidSet E z) : isOrdSet E z :=
  ⟨fun t e => (h t e).elim,ordinalsWellOrdered H fun t e => (h t e).elim⟩

theorem emptyExists (H : modelsZF E) : ∃ z, voidSet E z := by
  obtain ⟨_,⟨ho,_⟩,_⟩ := omegaExists E H
  obtain ⟨z,_,h⟩ := ho.1.1
  exact ⟨z,h⟩

structure ProdLaws (E : M → M → Prop) [Nonempty M] (A B : Rel 1)
    (add mul : M → M → M) (z : M) : Prop where
  sum : SumLaws E A add
  empty : voidSet E z
  closed : Closed E B mul
  run : ∀ a, isOrdSet E a → Run E B (rightStep A) a z (mul a)

theorem products (A : Rel 1) : ∃ B : Rel 1, ∀ {M : Type w} [Nonempty M]
    (E : M → M → Prop), modelsZF E → ∀ add, SumLaws E A add →
    ∃ mul z, ProdLaws E A B add mul z := by
  obtain ⟨B,h⟩ := iterate.{w} startZero (rightStep A)
  refine ⟨B,?_⟩
  intro M _ E H add d
  obtain ⟨z,hz⟩ := emptyExists H
  obtain ⟨mul,r⟩ := chooseOp (isOrdSet E) (fun a f => Run E B (rightStep A) a z f) (by
    intro a ha
    apply h E H a z _ (rightTotal d.closed ha)
    intro y
    rw [zeroReal]
    exact ⟨fun k => voidEq H k hz,fun e => e.symm ▸ hz⟩)
  refine ⟨mul,z,d,hz,?_,r⟩
  intro a ha b hb
  exact ⟨rightOrd d.closed ha (r a ha) H (emptyOrd H hz) b hb,(r a ha).code b hb⟩

namespace ProdLaws
variable (d : ProdLaws E A B add mul z)
include d

theorem ord (ha : isOrdSet E a) (hb : isOrdSet E b) : isOrdSet E (mul a b) :=
  (d.closed a ha b hb).1

theorem succ (ha : isOrdSet E a) (hb : isOrdSet E b) (h : nextSet E i b) :
    mul a b = add (mul a i) a :=
  (rightEq d.sum.closed ha (d.ord ha (ordMember hb (prev h))) _).mp ((d.run a ha).succ b hb i h)

theorem strict (H : modelsZF E) (ha : isOrdSet E a) (ne : ¬ voidSet E a) :
    increasing E (mul a) := by
  apply (d.run a ha).strict H (fun _ hb => d.ord ha hb)
  intro b hb i h
  rw [d.succ ha hb h]
  obtain ⟨j,hj⟩ := inhabitedOf ne
  have m := d.ord ha (ordMember hb (prev h))
  exact lower H m (d.sum.ord m (ordMember ha hj)) (d.sum.left H m (ordMember ha hj))
    (d.sum.strict H m a ha j hj) (d.sum.ord m ha)

theorem block (H : modelsZF E) (ha : isOrdSet E a) (hb : isOrdSet E b)
    (ne : ¬ voidSet E a) (hi : E i b) : setIncl E (add (mul a i) a) (mul a b) := by
  obtain ⟨j,hj,_⟩ := successorOf H i
  have oj := succOrd H (ordMember hb hi) hj
  rw [← d.succ ha oj hj]
  have sub : setIncl E j b := fun t ht =>
    ((hj t).mp ht).elim (hb.1 i hi t) (fun e => e.symm ▸ hi)
  rcases (ordinalComparison E H j b oj hb).2.2.2.1.mp sub with e|rfl
  · exact (d.ord ha hb).1 _ (d.strict H ha ne b hb j e)
  · exact fun _ => id

theorem point (H : modelsZF E) (ha : isOrdSet E a) (hb : isOrdSet E b)
    (hi : E i b) (hj : E j a) : E (add (mul a i) j) (mul a b) :=
  d.block H ha hb (fun h => h j hj) hi _
    (d.sum.strict H (d.ord ha (ordMember hb hi)) a ha j hj)

theorem enumeration (H : modelsZF E) (ha : isOrdSet E a) (hb : isOrdSet E b) :
    copies E add mul a b := by
  constructor
  · intro x
    constructor
    · intro hx
      obtain ⟨i,hi,k,t,ht,e⟩ := (d.run a ha).first H hb hx (d.empty x)
      have oi := ordMember hb hi
      rw [d.succ ha (succOrd H oi ht) ht] at e
      exact ⟨i,hi,((d.sum.range H (d.ord ha oi) ha x).mp e).resolve_left k⟩
    · rintro ⟨i,hi,j,hj,rfl⟩
      exact d.point H ha hb hi hj
  · intro i hi j hj k hk l hl
    have step : ∀ i, E i b → ∀ j, E j a → ∀ k, E k b → ∀ l, E l a →
        E i k ∨ i = k ∧ E j l → E (add (mul a i) j) (add (mul a k) l) := by
      intro p _ t ht q hq u hu e
      have oq := ordMember hb hq
      have ou := ordMember ha hu
      rcases e with e|⟨rfl,e⟩
      · exact d.sum.left H (d.ord ha oq) ou _ (d.point H ha oq e ht)
      · exact d.sum.strict H (d.ord ha oq) u ou t e
    refine ⟨?_,step i hi j hj k hk l hl⟩
    intro e
    have asym := ((ordinalComparison E H _ _
      (d.sum.ord (d.ord ha (ordMember hb hi)) (ordMember ha hj))
      (d.sum.ord (d.ord ha (ordMember hb hk)) (ordMember ha hl))).2.1 e).2
    rcases (ordinalComparison E H i k (ordMember hb hi) (ordMember hb hk)).1 with h|rfl|h
    · exact .inl h
    · rcases (ordinalComparison E H j l (ordMember ha hj) (ordMember ha hl)).1 with h|rfl|h
      · exact .inr ⟨rfl,h⟩
      · exact (noSelf H _ e).elim
      · exact (asym (step _ hk _ hl _ hi _ hj (.inr ⟨rfl,h⟩))).elim
    · exact (asym (step _ hk _ hl _ hi _ hj (.inl h))).elim

theorem grows (H : modelsZF E) (ha : isOrdSet E a) (ne : ¬ voidSet E a)
    (hb : isOrdSet E b) (two : atLeastTwo E b) : E a (mul a b) := by
  obtain ⟨i,j,hi,hj⟩ := two
  have oj := ordMember hb hj
  have m := d.ord ha (ordMember oj hi)
  have sub := (d.sum.run _ m).inflate H (fun _ h => d.sum.ord m h) (d.sum.strict H m) a ha
  exact lower H ha (d.ord ha oj) (fun t ht => d.block H ha oj ne hi t (sub t ht))
    (d.strict H ha ne b hb j hj) (d.ord ha hb)
end ProdLaws

structure PowerLaws (E : M → M → Prop) [Nonempty M] (B C : Rel 1)
    (mul pow : M → M → M) (u : M) : Prop where
  init : one E u
  run : ∀ a, isOrdSet E a → atLeastTwo E a → Run E C (rightStep B) a u (pow a)
  closed : ∀ a, isOrdSet E a → atLeastTwo E a → coded E C pow a
  succ : ∀ a, isOrdSet E a → atLeastTwo E a →
    ∀ b, isOrdSet E b → ∀ i, nextSet E i b → pow a b = mul (pow a i) a
  positive : ∀ a, isOrdSet E a → atLeastTwo E a →
    ∀ b, isOrdSet E b → ¬ voidSet E (pow a b)
  strict : ∀ a, isOrdSet E a → atLeastTwo E a → increasing E (pow a)

theorem powers (B : Rel 1) : ∃ C : Rel 1, ∀ {M : Type w} [Nonempty M]
    (E : M → M → Prop), modelsZF E → ∀ A add mul z, ProdLaws E A B add mul z →
    ∃ pow u, PowerLaws E B C mul pow u := by
  obtain ⟨C,h⟩ := iterate.{w} startOne (rightStep B)
  refine ⟨C,?_⟩
  intro M _ E H A add mul z d
  obtain ⟨u,hu,_⟩ := successorOf H z
  have ou := succOrd H (emptyOrd H d.empty) hu
  have init : one E u := ⟨z,d.empty,hu⟩
  obtain ⟨pow,r⟩ := chooseOp (isOrdSet E) (fun a f => Run E C (rightStep B) a u f) (by
    intro a ha
    apply h E H a u _ (rightTotal d.closed ha)
    intro y
    rw [oneReal]
    refine ⟨?_,fun e => e.symm ▸ init⟩
    rintro ⟨t,ht,k⟩
    rw [voidEq H ht d.empty] at k
    exact nextEq H k hu)
  have ord (a) (ha : isOrdSet E a) := rightOrd d.closed ha (r a ha) H ou
  have step (a) (ha : isOrdSet E a) (b) (hb : isOrdSet E b) (i) (e : nextSet E i b) :
      pow a b = mul (pow a i) a :=
    (rightEq d.closed ha (ord a ha i (ordMember hb (prev e))) _).mp ((r a ha).succ b hb i e)
  have growth (a) (ha : isOrdSet E a) (two : atLeastTwo E a)
      (b) (hb : isOrdSet E b) (i) (e : nextSet E i b) (ne : ¬ voidSet E (pow a i)) :
      E (pow a i) (pow a b) := by
    rw [step a ha b hb i e]
    exact d.grows H (ord a ha i (ordMember hb (prev e))) ne ha two
  have pos (a) (ha : isOrdSet E a) (two : atLeastTwo E a) :
      ∀ b, isOrdSet E b → ¬ voidSet E (pow a b) := by
    refine ind H (fun b => ¬ voidSet E (pow a b))
      (exist (app C (↑₂ 0) v1 v0 ⊓ (Core.empty v0).not)) (fun _ : Fin 1 => a) ?_ ?_
    · intro b hb
      let _ := Core.interpret E
      unfold Core.empty voidSet
      decode
      simp only [(r a ha).code b hb,exists_eq_left]
    intro b hb ih bad
    rcases casesOrd (E := E) b with e|⟨i,e⟩|e
    · rw [(r a ha).zero b hb e] at bad
      exact bad z (prev hu)
    · exact bad _ (growth a ha two b hb i e (ih i (prev e)))
    · obtain ⟨i,hi⟩ := inhabitedOf e.1
      obtain ⟨x,hx⟩ := inhabitedOf (ih i hi)
      exact bad x (((r a ha).cont b hb e x).mpr ⟨i,hi,hx⟩)
  refine ⟨pow,u,init,fun a ha _ => r a ha,fun a ha _ b hb =>
    ⟨ord a ha b hb,(r a ha).code b hb⟩,fun a ha _ => step a ha,pos,?_⟩
  exact fun a ha two => (r a ha).strict H (ord a ha) fun b hb i e =>
    growth a ha two b hb i e (pos a ha two i (ordMember hb (prev e)))

theorem combine (H : modelsZF E) (d : ProdLaws E A B add mul z)
    (p : PowerLaws E B C mul pow u) : laws E A B C add mul pow := by
  have s := d.sum
  constructor
  · intro a ha
    refine ⟨s.closed a ha,d.closed a ha,s.strict H ha,(s.run a ha).cont,
      d.strict H ha,(d.run a ha).cont,?_,?_⟩
    · intro b hb
      refine ⟨⟨s.range H ha hb,fun x hx i hi => s.left H ha (ordMember hb hi) x hx⟩,
        d.enumeration H ha hb,?_,?_,fun c hc =>
          ⟨fun h => s.weak H ha hb h c hc,s.assoc H ha hb c hc⟩⟩
      · intro e
        exact ⟨(s.run a ha).zero b hb e,by rw [(d.run a ha).zero b hb e]; exact d.empty⟩
      · intro t ht
        have ot := succOrd H hb ht
        exact ⟨s.succ ha ot ht,d.succ ha ot ht⟩
    · intro two
      refine ⟨p.closed a ha two,p.strict a ha two,(p.run a ha two).cont,?_⟩
      intro b hb
      refine ⟨p.positive a ha two b hb,?_,fun t ht => p.succ a ha two t (succOrd H hb ht) b ht⟩
      intro e
      rw [(p.run a ha two).zero b hb e]
      exact p.init
  · intro o ho
    obtain ⟨tr,mem⟩ := omegaOrder E H o ho
    have oo := ordOfTransitiveMembers H (a := o) tr (fun i hi => (mem i hi).1)
    obtain ⟨i,hi,_⟩ := ho.1.1
    obtain ⟨j,hj,e⟩ := ho.1.2 i hi
    have two : atLeastTwo E o := ⟨i,j,prev e,hj⟩
    exact ⟨oo,two,(p.run o oo two).inflate H (fun b hb => (p.closed o oo two b hb).1)
      (p.strict o oo two)⟩

end Iteration

theorem ordinalOperations : Specs.JointFoundations.FND02.ordinalOperations_type.{w} := by
  obtain ⟨A,ha⟩ := Iteration.sums.{w}
  obtain ⟨B,hb⟩ := Iteration.products.{w} A
  obtain ⟨C,hc⟩ := Iteration.powers.{w} B
  refine ⟨A,B,C,?_⟩
  intro M _ E H
  obtain ⟨add,s⟩ := ha E H
  obtain ⟨mul,z,d⟩ := hb E H add s
  obtain ⟨pow,u,p⟩ := hc E H A add mul z d
  exact ⟨add,mul,pow,Iteration.combine H d p⟩

end JointFoundations.FND02
