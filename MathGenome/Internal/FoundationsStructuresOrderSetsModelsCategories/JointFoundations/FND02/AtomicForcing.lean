import Mathlib.Tactic.FinCases
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.AtomicForcing
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core Core.ClassRec Core.Recursion Core.Forcing Core.Names Core.Atomic
open private extSet two unionSet memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open HierarchyProof NameProof
open private app appReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
open private leastRank coords pairReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names

namespace AtomicProof
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {α : Type}
  {P R i j a b x y p q : M}

local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "↑₁" x:max => some x
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))
local notation "↑₄" x:max => some (some (some (some x)))

private def child (a x : α) : Form α := exist (Core.eval (↑₁ x) (↑₁ a) v0)
private theorem childReal (a x : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (child a x) s ↔ subname E (s a) (s x) := by
  let _ := interpret E
  simp only [child, existClause, realEval, Option.elim, subname]

private def dep (i j : α) : Form α :=
  exist (exist (exist (exist (Core.pair v3 v2 (↑₄ i) ⊓ (Core.pair v1 v0 (↑₄ j) ⊓
    ((child v3 v1 ⊓ child v2 v0) ⊔ (child v3 v0 ⊓ child v2 v1)))))))

private theorem depReal (i j : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (dep i j) s ↔ lowerPair E (s i) (s j) := by
  let _ := interpret E
  simp only [dep, existClause, Formula.realize_inf, Formula.realize_sup, pairReal,
    childReal, Option.elim, lowerPair]

private def D : Rel 2 := dep v1 v0

private theorem pt (v : Fin 2 → M) (i : M) : point E ⊤ v i := by
  let _ := interpret E
  simp [point, Core.satisfies]

private theorem ed (v : Fin 2 → M) (i j : M) :
    edge E ⊤ D v i j ↔ lowerPair E i j :=
  (and_iff_right (pt v i)).trans (depReal _ _ _)

private theorem small (H : modelsZF E) (v : Fin 2 → M) : setLikeRel E ⊤ D v := by
  intro j _
  obtain ⟨_,W,_,_,tr,hj,_⟩ := singletonClosure E H j
  obtain ⟨A,hA,_⟩ := existsProduct E H W W
  obtain ⟨b,hb⟩ := cut H A (fun i => lowerPair E i j)
    (dep none (some (0 : Fin 1))) (fun _ => j) (fun _ => depReal _ _ _)
  refine ⟨b,fun i => ?_⟩
  rw [ed,hb]
  apply and_iff_right_of_imp
  rintro ⟨a,b,x,y,hi,hxy,h⟩
  have l {t u : M} (hu : E u W) (ht : subname E t u) : E t W := by
    obtain ⟨_,z,hz,hp⟩ := ht
    exact (coords tr (tr u hu z hz) hp).1
  obtain ⟨hx,hy⟩ := coords tr hj hxy
  apply (hA i).mpr
  rcases h with h | h
  · exact ⟨a,l hx h.1,b,l hy h.2,hi⟩
  · exact ⟨a,l hy h.1,b,l hx h.2,hi⟩

private theorem uniqueCoords (H : modelsZF E) (h : kuratowski E a b i)
    (k : kuratowski E x y i) : a = x ∧ b = y :=
  (pairEquality E H _ _ _ _ _ _ h k).mp rfl

-- After expanding both inclusions each call lowers both ranks up to a swap.
-- Thus even the smaller sorted rank strictly decreases. Choose its witness
-- by minimizing over all coordinates in the given set of pairs.
private theorem founded (H : modelsZF E) (v : Fin 2 → M) :
    wellFoundedSets E ⊤ D v := by
  intro A _ hA
  by_cases h : ∃ j, E j A ∧ ∃ x y, kuratowski E x y j
  · obtain ⟨U,hu,_⟩ := existsDomain E H A
    obtain ⟨V,hv,_⟩ := existsRange E H A
    obtain ⟨c,hc⟩ := two H U V
    unfold twoSet at hc
    obtain ⟨B,hb⟩ := unionSet H c
    have memB (a : M) : E a B ↔ (∃ b, graphValue E A a b) ∨ ∃ b, graphValue E A b a := by
      rw [hb,← hu,← hv]
      simp only [hc]
      constructor
      · rintro ⟨_,rfl|rfl,ha⟩
        · exact .inl ha
        · exact .inr ha
      · rintro (ha|ha)
        · exact ⟨U,.inl rfl,ha⟩
        · exact ⟨V,.inr rfl,ha⟩
    obtain ⟨j,hj,x,y,hxy⟩ := h
    obtain ⟨t,ht,m⟩ := leastRank H B ⟨x,(memB x).mpr (.inl ⟨y,j,hj,hxy⟩)⟩
    have ht' : ∃ j, E j A ∧ ∃ x y, kuratowski E x y j ∧ (t = x ∨ t = y) := by
      rcases (memB t).mp ht with ⟨b,i,hi,k⟩ | ⟨a,i,hi,k⟩
      · exact ⟨i,hi,t,b,k,.inl rfl⟩
      · exact ⟨i,hi,a,t,k,.inr rfl⟩
    obtain ⟨k,hk,x,y,hk',htk⟩ := ht'
    refine ⟨k,hk,fun i hi he => ?_⟩
    obtain ⟨a,b,x',y',hab,h',l⟩ := (ed v i k).mp he
    obtain ⟨rfl,rfl⟩ := uniqueCoords H h' hk'
    have na := fun ha => m a ((memB a).mpr (.inl ⟨b,i,hi,hab⟩)) (.inr ha)
    have nb := fun hb => m b ((memB b).mpr (.inr ⟨a,i,hi,hab⟩)) (.inr hb)
    rcases htk with rfl|rfl <;> rcases l with l|l
    · exact na l.1
    · exact nb l.2
    · exact nb l.2
    · exact na l.1
  obtain ⟨j,hj⟩ := hA
  refine ⟨j,hj,fun i _ he => ?_⟩
  obtain ⟨_,_,x,y,_,k,_⟩ := (ed v i j).mp he
  exact h ⟨j,hj,x,y,k⟩

-- A missing formula parameter means that the step reads the predecessor
-- graph. Once recursion has been solved, use the uniform class formula.
private def sourceRel (E : M → M → Prop) (T : Option (Rel 2)) (P R g : M) :=
  T.elim (graphValue E g) (fun u => instanceRel E u ![P,R])

private def readF (T : Option (Rel 2)) (P R g i d : α) : Form α :=
  T.elim (Core.eval g i d) (fun u => app u ![P,R] i d)

private theorem readReal (T : Option (Rel 2)) (P R g i d : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (readF T P R g i d) s ↔
      sourceRel E T (s P) (s R) (s g) (s i) (s d) := by
  cases T with
  | none => exact realEval _ _ _ _
  | some u =>
    have h : s ∘ ![P,R] = ![s P,s R] := by funext j; fin_cases j <;> rfl
    unfold readF sourceRel
    simp only [Option.elim, appReal, h]

private def eqF (T : Option (Rel 2)) (P R g x y p : α) : Form α :=
  exist (exist (Core.pair (↑₂ x) (↑₂ y) v1 ⊓
    (readF T (↑₂ P) (↑₂ R) (↑₂ g) v1 v0 ⊓ mem (↑₂ p) v0)))

private theorem eqSpec (T : Option (Rel 2)) (P R g x y p : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (eqF T P R g x y p) s ↔
      lookup E (sourceRel E T (s P) (s R) (s g)) (s x) (s y) (s p) := by
  let _ := interpret E
  simp only [eqF, existClause, Formula.realize_inf, pairReal, readReal, memReal,
    Option.elim, lookup]

private def memF (T : Option (Rel 2)) (P R g x y p : α) : Form α :=
  ball P ((Core.eval (↑₁ R) v0 (↑₁ p)).imp
    (bex (↑₁ P) (Core.eval (↑₂ R) v0 v1 ⊓
      exist (exist (Core.eval (↑₄ y) v1 v0 ⊓ (Core.eval (↑₄ R) v2 v0 ⊓
        eqF T (↑₄ P) (↑₄ R) (↑₄ g) (↑₄ x) v1 v2))))))

private theorem memSpec (T : Option (Rel 2)) (P R g x y p : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (memF T P R g x y p) s ↔
      memberStep E (s P) (s R) (lookup E (sourceRel E T (s P) (s R) (s g)))
        (s x) (s y) (s p) := by
  let _ := interpret E
  simp only [memF, Core.ball, Core.bex, univClause, existClause, Formula.realize_imp,
    Formula.realize_inf, eqSpec, realEval, memReal, Option.elim, memberStep, denseAt, stronger]

private def subF (T : Option (Rel 2)) (P R g x y p : α) : Form α :=
  univ (univ ((Core.eval (↑₂ x) v1 v0).imp
    (ball (↑₂ P) ((Core.eval (↑₃ R) v0 (↑₃ p)).imp ((Core.eval (↑₃ R) v0 v1).imp
      (memF T (↑₃ P) (↑₃ R) (↑₃ g) v2 (↑₃ y) v0))))))

private theorem subSpec (T : Option (Rel 2)) (P R g x y p : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (subF T P R g x y p) s ↔
      subStep E (s P) (s R) (memberStep E (s P) (s R)
        (lookup E (sourceRel E T (s P) (s R) (s g)))) (s x) (s y) (s p) := by
  let _ := interpret E
  simp only [subF, Core.ball, univClause, Formula.realize_imp,
    memSpec, realEval, memReal, Option.elim, subStep, stronger]

private def stepF (P R j g p : α) : Form α :=
  exist (exist (Core.pair v1 v0 (↑₂ j) ⊓
    (subF none (↑₂ P) (↑₂ R) (↑₂ g) v1 v0 (↑₂ p) ⊓
     subF none (↑₂ P) (↑₂ R) (↑₂ g) v0 v1 (↑₂ p))))

private theorem stepSpec (P R j g p : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (stepF P R j g p) s ↔
      entry E (s P) (s R) (s j) (s g) (s p) := by
  let _ := interpret E
  simp only [stepF, existClause, Formula.realize_inf, pairReal, subSpec, Option.elim,
    entry, both, sourceRel]

private def B : Rule 2 :=
  exactSet (mem v0 (↑₄ 0) ⊓ stepF (↑₄ 0) (↑₄ 1) v3 v2 v0) v0

private theorem ruleSpec (P R j g d : M) :
    ruleValue E B ![P,R] j g d ↔ ∀ p, E p d ↔ E p P ∧ entry E P R j g p := by
  let _ := interpret E
  simp only [ruleValue, Core.satisfies, B, exactSet, univClause, Formula.realize_iff,
    Formula.realize_inf, memReal, stepSpec, Option.elim]
  rfl

private theorem totalB (H : modelsZF E) (P R : M) : classTotal E ⊤ D ![P,R] B := by
  intro j _ _ _ g _
  obtain ⟨d,hd⟩ := cut H P (entry E P R j g)
    (stepF (some 0) (some 1) (some 2) (some 3) none) ![P,R,j,g]
    (fun _ => stepSpec _ _ _ _ _ _)
  exact ⟨d,(ruleSpec P R j g d).mpr hd,fun e he =>
    extSet H fun p => ((ruleSpec P R j g e).mp he p).trans (hd p).symm⟩

private def codes (T : Rel 2) : Atomic.Codes where
  equal := eqF (some T) 0 1 0 2 3 4
  member := memF (some T) 0 1 0 2 3 4
  inclusion := subF (some T) 0 1 0 2 3 4

private theorem equalReal (T : Rel 2) (P R : M) :
    test E (codes T).equal P R = lookup E (instanceRel E T ![P,R]) := by
  funext x y p
  exact propext (eqSpec (some T) 0 1 0 2 3 4 ![P,R,x,y,p])

private theorem memberReal (T : Rel 2) (P R : M) :
    test E (codes T).member P R = memberStep E P R (lookup E (instanceRel E T ![P,R])) := by
  funext x y p
  exact propext (memSpec (some T) 0 1 0 2 3 4 ![P,R,x,y,p])

private theorem inclusionReal (T : Rel 2) (P R : M) :
    test E (codes T).inclusion P R =
      subStep E P R (memberStep E P R (lookup E (instanceRel E T ![P,R]))) := by
  funext x y p
  exact propext (subSpec (some T) 0 1 0 2 3 4 ![P,R,x,y,p])

omit [Nonempty M] in
private theorem subCongr {F G : Pred M}
    (h : ∀ a b, subname E a x → subname E b y → ∀ r, F a b r ↔ G a b r) :
    subStep E P R (memberStep E P R F) x y p ↔
      subStep E P R (memberStep E P R G) x y p := by
  unfold subStep memberStep denseAt
  apply forall_congr'
  intro a
  apply forall_congr'
  intro s
  apply forall_congr'
  intro ha
  refine forall_congr' fun q => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun t => forall_congr' fun _ =>
    forall_congr' fun _ => exists_congr fun r => and_congr_right' (and_congr_right'
      (exists_congr fun b => exists_congr fun u => and_congr_right fun hb =>
        and_congr_right' (h a b ⟨s,ha⟩ ⟨u,hb⟩ r)))

private theorem entryIff (H : modelsZF E) {F : M → M → Prop} {g : M}
    (hj : kuratowski E x y j)
    (agree : ∀ i, lowerPair E i j → ∀ d, graphValue E g i d ↔ F i d) :
    entry E P R j g p ↔ both (subStep E P R (memberStep E P R (lookup E F))) x y p := by
  have l (a b : M) (h : (subname E a x ∧ subname E b y) ∨
      (subname E a y ∧ subname E b x)) (r : M) :
      lookup E (graphValue E g) a b r ↔ lookup E F a b r := by
    exact exists_congr fun i => exists_congr fun d => and_congr_right fun hi =>
      and_congr_left' (agree i ⟨a,b,x,y,hi,hj,h⟩ d)
  have c : both (subStep E P R (memberStep E P R (lookup E (graphValue E g)))) x y p ↔
      both (subStep E P R (memberStep E P R (lookup E F))) x y p :=
    and_congr (subCongr fun a b ha hb => l a b (.inl ⟨ha,hb⟩))
      (subCongr fun a b ha hb => l a b (.inr ⟨ha,hb⟩))
  constructor
  · rintro ⟨u,v,h,k⟩
    obtain ⟨rfl,rfl⟩ := uniqueCoords H h hj
    exact c.mp k
  · exact fun h => ⟨x,y,hj,c.mpr h⟩

private theorem lookupIff (H : modelsZF E) {F : M → M → Prop} {d : M}
    (h : ∃! z, F j z) (hj : kuratowski E x y j) (hd : F j d) (p : M) :
    lookup E F x y p ↔ E p d := by
  constructor
  · rintro ⟨i,e,hi,he,hp⟩
    obtain rfl := (pairExists E H x y).unique hi hj
    obtain rfl := h.unique he hd
    exact hp
  · exact fun hp => ⟨j,d,hj,hd,hp⟩

private theorem equations (H : modelsZF E) (T : Rel 2)
    (sol : solves E ⊤ D ![P,R] B (instanceRel E T ![P,R])) :
    clauses E (codes T) P R := by
  unfold clauses
  rw [equalReal,memberReal,inclusionReal]
  refine ⟨fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl,?_⟩
  intro x y p hp
  obtain ⟨j,hj,_⟩ := pairExists E H x y
  obtain ⟨un,b,hb,g,_,hg,d,hd,hr⟩ := sol.2 j (pt _ _)
  rw [lookupIff H un hj hd, (ruleSpec P R j g d).mp hr p, and_iff_right hp]
  exact entryIff H hj fun i hi => hg i ((hb i).mpr ((ed _ _ _).mpr hi))

private theorem conditionSet (H : modelsZF E) (T : Test) (P R x y : M) :
    ∃ d, ∀ p, E p d ↔ E p P ∧ test E T P R x y p := by
  let u : Fin 5 → Option (Fin 4) := ![some 0,some 1,some 2,some 3,none]
  apply cut H P _ (Formula.relabel u T) ![P,R,x,y]
  intro p
  let _ := interpret E
  simp only [test, Core.satisfies]
  rw [Formula.realize_relabel]
  apply iff_of_eq
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem regularOf (H : modelsZF E) (h : isPreorder E P R) (T : Test)
    (mono : ∀ x y p q, E p P → E q P → stronger E R q p →
      test E T P R x y p → test E T P R x y q)
    (reg : ∀ x y p, E p P → denseAt E P R (test E T P R x y) p → test E T P R x y p) :
    regular E P R (test E T P R) := by
  intro x y
  refine ⟨conditionSet H T P R x y,mono x y,fun p hp => ⟨reg x y p hp,?_⟩⟩
  intro hF q hq hqp
  exact ⟨q,hq,h.2.2.1 q hq,mono x y p q hp hq hqp hF⟩

private theorem regularity (H : modelsZF E) (h : isPreorder E P R)
    (C : Atomic.Codes) (c : clauses E C P R) :
    regular E P R (test E C.member P R) ∧ regular E P R (test E C.inclusion P R) ∧
      regular E P R (test E C.equal P R) := by
  obtain ⟨cm,cs,ce⟩ := c
  have tr := h.2.2.2
  have rm : regular E P R (test E C.member P R) := by
    apply regularOf H h
    · intro x y p q hp hq hqp m
      apply (cm x y q).mpr
      intro r hr hrq
      exact (cm x y p).mp m r hr (tr r q p hr hq hp hrq hqp)
    intro x y p _ d
    apply (cm x y p).mpr
    intro q hq hqp
    obtain ⟨r,hr,hrq,m⟩ := d q hq hqp
    obtain ⟨t,ht,htr,k⟩ := (cm x y r).mp m r hr (h.2.2.1 r hr)
    exact ⟨t,ht,tr t r q ht hr hq htr hrq,k⟩
  have rs : regular E P R (test E C.inclusion P R) := by
    apply regularOf H h
    · intro x y p q hp hq hqp m
      apply (cs x y q).mpr
      intro t s ht r hr hrq hrs
      exact (cs x y p).mp m t s ht r hr (tr r q p hr hq hp hrq hqp) hrs
    intro x y p hp d
    apply (cs x y p).mpr
    intro t s ht q hq hqp hqs
    have hs : E s P := by
      obtain ⟨z,hz,k⟩ := hqs
      obtain ⟨a,_,b,hb,k'⟩ := h.2.1 z hz
      exact (uniqueCoords H k' k).2 ▸ hb
    apply ((rm t y).2.2 q hq).mp
    intro r hr hrq
    obtain ⟨u,hu,hur,m⟩ := d r hr (tr r q p hr hq hp hrq hqp)
    have huq := tr u r q hu hr hq hur hrq
    exact ⟨u,hu,hur,(cs x y u).mp m t s ht u hu (h.2.2.1 u hu)
      (tr u q s hu hq hs huq hqs)⟩
  refine ⟨rm,rs,regularOf H h _ ?_ ?_⟩
  · intro x y p q hp hq hqp e
    obtain ⟨l,r⟩ := (ce x y p hp).mp e
    exact (ce x y q hq).mpr ⟨(rs x y).2.1 p q hp hq hqp l,(rs y x).2.1 p q hp hq hqp r⟩
  intro x y p hp d
  apply (ce x y p hp).mpr
  constructor
  · apply ((rs x y).2.2 p hp).mp
    intro q hq hqp
    obtain ⟨r,hr,hrq,e⟩ := d q hq hqp
    exact ⟨r,hr,hrq,((ce x y r hr).mp e).1⟩
  · apply ((rs y x).2.2 p hp).mp
    intro q hq hqp
    obtain ⟨r,hr,hrq,e⟩ := d q hq hqp
    exact ⟨r,hr,hrq,((ce x y r hr).mp e).2⟩

end AtomicProof
open AtomicProof

theorem atomicForcing : Specs.JointFoundations.FND02.atomicForcing_type.{w} := by
  obtain ⟨T,hT⟩ := classRecursion.{w} ⊤ D B
  refine ⟨codes T,D,B,?_⟩
  intro M _ E H P R
  have sl := small H ![P,R]
  have wf := founded H ![P,R]
  have tot := totalB H P R
  obtain ⟨sol,loc,agree,_⟩ := hT E H ![P,R] sl wf tot
  have c := equations H T sol
  refine ⟨?_,c,fun h => regularity H h _ c⟩
  refine ⟨ed _,sl,wf,tot,ruleSpec P R,loc,?_,?_,?_⟩
  · intro a f b g hf hg i ha hb d
    exact (agree a f hf i ha d).trans (agree b g hg i hb d).symm
  · intro i
    obtain ⟨o,ho,_⟩ := (omegaExists E H).exists
    obtain ⟨_,a,_,ha,hi,_⟩ := predecessorLayers E H ⊤ D ![P,R] sl o ho i (pt _ _)
    exact ⟨a,ha,hi⟩
  · intro a f hf i hi x y hxy d hd p
    rw [equalReal]
    exact (lookupIff H (sol.2 i (pt _ _)).1 hxy ((agree a f hf i hi d).mp hd) p).symm

end JointFoundations.FND02
