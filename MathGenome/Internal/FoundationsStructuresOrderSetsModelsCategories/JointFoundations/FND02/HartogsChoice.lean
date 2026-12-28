import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.HartogsChoice
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C02_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ChoicePrinciples
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core Core.Recursion Core.OrdinalRec
open private extSet power memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut restrOn realEval realGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private noSelf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder
open private Hartogs.rwOrder Hartogs.rp from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_01
namespace Enumeration
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {α : Type}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))
local notation "↑₄" x:max => some (some (some (some x)))

private def selector (E : M → M → Prop) (A c : M) :=
  ∀ S, setIncl E S A → (∃ x, E x S) →
    (∃! y, graphValue E c S y) ∧ ∀ y, graphValue E c S y → E y S

private theorem subsets (H : modelsZF E) (A : M) :
    ∃ D, ∀ S, E S D ↔ setIncl E S A ∧ ∃ x, E x S := by
  obtain ⟨P,hP⟩ := power H A
  obtain ⟨D,hD⟩ := cut H P (fun S => ∃ x, E x S) (k := 1)
    (exist (mem v0 v1)) (fun _ => A) (by
      intro S
      let _ := interpret E
      simp only [Core.satisfies,existClause,memReal,Option.elim])
  exact ⟨D,fun S => (hD S).trans (and_congr_left' (hP S))⟩

private theorem fromChoice (H : modelsZF E) (A : M)
    (ac : Core.satisfies E Core.choiceAx default) : ∃ c, selector E A c := by
  let _ := interpret E
  simp only [Core.satisfies,Core.choiceAx,Core.ball,Core.bex,Core.empty,univClause,
    existClause,Formula.realize_imp,Formula.realize_inf,Formula.realize_not,
    realGraph,realEval,memReal,Option.elim,not_forall,Classical.not_not] at ac
  obtain ⟨D,hD⟩ := subsets H A
  let φ : Form (Option (Option (Fin 1))) := Core.eq v0 v1
  let v : Fin 1 → M := fun _ => A
  have idv (x y : M) : instanceRel E φ v x y ↔ y = x :=
    eqReal v0 v1 (fun i => i.elim y (fun j => j.elim x v))
  obtain ⟨f,⟨hf,val⟩,_⟩ := exactGraph E H φ v D (fun x _ =>
    ⟨x,(idv x x).mpr rfl,fun y hy => (idv x y).mp hy⟩)
  obtain ⟨c,hc,h⟩ := ac D f ⟨hf,by
    intro S hs y hy
    obtain rfl := (idv S y).mp ((val S y).mp hy).2
    exact ((hD y).mp hs).2⟩
  refine ⟨c,?_⟩
  intro S sub ne
  have hs := (hD S).mpr ⟨sub,ne⟩
  obtain ⟨y,hy,k⟩ := h S hs S ((val S S).mpr ⟨hs,(idv S S).mpr rfl⟩)
  exact ⟨hc.1.2 S hs,fun z hz => (hc.1.2 S hs).unique k hz ▸ hy⟩

private theorem fromOrder (H : modelsZF E) {A r : M} (wo : wellOrdersSet E A r) :
    ∃ c, selector E A c := by
  obtain ⟨D,hD⟩ := subsets H A
  let φ : Form (Option (Option (Fin 1))) :=
    mem v0 v1 ⊓ ball v1 (Core.eval (↑₃ 0) v0 v1).not
  let v : Fin 1 → M := fun _ => r
  have spec (S y : M) : instanceRel E φ v S y ↔
      E y S ∧ ∀ z, E z S → ¬ graphValue E r z y := by
    let _ := interpret E
    simp only [φ,instanceRel,Core.satisfies,Core.ball,univClause,Formula.realize_imp,
      Formula.realize_inf,Formula.realize_not,memReal,realEval,Option.elim,v]
  have single (S : M) (hs : E S D) : ∃! y, instanceRel E φ v S y := by
    obtain ⟨sub,ne⟩ := (hD S).mp hs
    obtain ⟨y,hy,m⟩ := wo.2.1 S sub ne
    refine ⟨y,(spec S y).mpr ⟨hy,m⟩,?_⟩
    intro z hz
    obtain ⟨k,l⟩ := (spec S z).mp hz
    exact (wo.2.2.2.1 z (sub z k) y (sub y hy)).resolve_right
      (fun h => h.elim (m z k) (l y hy))
  obtain ⟨c,⟨hc,val⟩,_⟩ := exactGraph E H φ v D single
  exact ⟨c,fun S sub ne => ⟨hc.1.2 S ((hD S).mpr ⟨sub,ne⟩),
    fun y hy => ((spec S y).mp ((val S y).mp hy).2).1⟩⟩


private def eligible (E : M → M → Prop) (A r g y : M) :=
  ∀ i x, graphValue E g i x → E x A ∧ x ≠ y ∧ graphValue E r x y

private def eligibleF (A r g y : α) : Form α :=
  univ (univ ((Core.eval (↑₂ g) v1 v0).imp
    (mem v0 (↑₂ A) ⊓ ((Core.eq v0 (↑₂ y)).not ⊓ Core.eval (↑₂ r) v0 (↑₂ y)))))

private theorem realEligible (A r g y : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (eligibleF A r g y) s ↔
      eligible E (s A) (s r) (s g) (s y) := by
  let _ := interpret E
  simp only [eligibleF,eligible,univClause,Formula.realize_imp,Formula.realize_inf,
    Formula.realize_not,memReal,eqReal,realEval,Option.elim,ne_eq]

private def stepF (A r c g y : α) : Form α :=
  exist (univ ((mem v0 v1).iff
    (mem v0 (↑₂ A) ⊓ eligibleF (↑₂ A) (↑₂ r) (↑₂ g) v0)) ⊓
    ((Core.empty v0).imp (Core.eq (some y) (some A)) ⊓
     (Core.empty v0).not.imp (Core.eval (some c) v0 (some y))))

private def code : Rule 3 := stepF (↑₃ 0) (↑₃ 1) (↑₃ 2) v1 v0
private def args (A r c : M) (i : Fin 3) := if i = 0 then A else if i = 1 then r else c

private def pool (E : M → M → Prop) (A r g S : M) :=
  ∀ y, E y S ↔ E y A ∧ eligible E A r g y

private theorem ruleIff (H : modelsZF E) (A r c t g y S : M) (hS : pool E A r g S) :
    ruleValue E code (args A r c) t g y ↔
    ((∀ x, ¬ E x S) → y = A) ∧ ((¬ ∀ x, ¬ E x S) → graphValue E c S y) := by
  let _ := interpret E
  have h : ruleValue E code (args A r c) t g y ↔ ∃ B, pool E A r g B ∧
      ((∀ x, ¬ E x B) → y = A) ∧ ((¬ ∀ x, ¬ E x B) → graphValue E c B y) := by
    simp only [ruleValue,code,stepF,Core.satisfies,Core.empty,existClause,univClause,
      Formula.realize_iff,Formula.realize_inf,Formula.realize_imp,Formula.realize_not,
      realEligible,realEval,memReal,eqReal,Option.elim,pool]
    exact Iff.rfl
  rw [h]
  constructor
  · rintro ⟨B,hB,h⟩
    have e : B = S := extSet H fun x => (hB x).trans (hS x).symm
    rwa [e] at h
  · exact fun k => ⟨S,hS,k⟩

private theorem makePool (H : modelsZF E) (A r g : M) : ∃ S, pool E A r g S := by
  apply cut H A (eligible E A r g) (k := 3)
    (eligibleF (some 0) (some 1) (some 2) v0) (args A r g)
  intro y
  exact realEligible (E := E) (some 0) (some 1) (some 2) v0 (fun i : Option (Fin 3) => i.elim y (args A r g))

private theorem totalStep (H : modelsZF E) {A c : M} (sel : selector E A c) (r : M) :
    total E code (args A r c) := by
  intro t _ g _
  obtain ⟨S,hS⟩ := makePool H A r g
  simp only [ruleIff H A r c t g _ S hS]
  by_cases h : ∀ x, ¬ E x S
  · exact ⟨A,⟨fun _ => rfl,fun k => (k h).elim⟩,fun y hy => hy.1 h⟩
  obtain ⟨y,hy,u⟩ := (sel S (fun x hx => ((hS x).mp hx).1)
    (by simpa only [not_forall,Classical.not_not] using h)).1
  exact ⟨y,⟨fun k => (h k).elim,fun _ => hy⟩,fun z hz => u z (hz.2 h)⟩



private theorem restrictVal (H : modelsZF E) {f t g : M} (hg : isRestriction E f t g)
    (i x : M) : graphValue E g i x ↔ E i t ∧ graphValue E f i x := by
  constructor
  · rintro ⟨p,hp,k⟩
    obtain ⟨u,j,hj,y,l⟩ := (hg p).mp hp
    obtain ⟨rfl,rfl⟩ := (pairEquality E H i x j y p p k l).mp rfl
    exact ⟨hj,p,u,k⟩
  · rintro ⟨hi,p,hp,k⟩
    exact ⟨p,(hg p).mpr ⟨hp,i,hi,x,k⟩,k⟩

private theorem enumerate (H : modelsZF E) {A c : M} (sel : selector E A c) (r : M) :
    ∃ t g, isOrdSet E t ∧ graphOn E g t ∧
      (∀ i x, graphValue E g i x → E x A) ∧
      (∀ i j x y, E i j → graphValue E g i x → graphValue E g j y →
        x ≠ y ∧ graphValue E r x y) ∧
      ∀ y, E y A → ¬ eligible E A r g y := by
  obtain ⟨h,oh,ni,_⟩ := hartogs E H A
  obtain ⟨_,tr⟩ := transfiniteRecursion.{w} code
  obtain ⟨f,⟨hf,step⟩,_⟩ := (tr E H (args A r c) (totalStep H sel r)).2.1 h oh
  have atStage (j y : M) (hy : graphValue E f j y) (ny : y ≠ A) :
      E y A ∧ ∀ i x, E i j → graphValue E f i x → x ≠ y ∧ graphValue E r x y := by
    obtain ⟨g,hg,z,hz,q⟩ := step j ((hf.1.1 j).mpr ⟨y,hy⟩)
    obtain rfl := (hf.1.2 j ((hf.1.1 j).mpr ⟨y,hy⟩)).unique hy hz
    obtain ⟨S,hS⟩ := makePool H A r g
    obtain ⟨m,k⟩ := (ruleIff H A r c j g y S hS).mp q
    have ne := mt m ny
    have sy := (sel S (fun x hx => ((hS x).mp hx).1)
      (by simpa only [not_forall,Classical.not_not] using ne)).2 y (k ne)
    obtain ⟨a,b⟩ := (hS y).mp sy
    exact ⟨a,fun i x l v => (b i x ((restrictVal H hg i x).mpr ⟨l,v⟩)).2⟩
  obtain ⟨B,hB⟩ := cut H h (fun i => graphValue E f i A) (k := 2)
    (Core.eval (some 0) v0 (some 1)) (fun i => if i = 0 then f else A) (by
      intro i
      let _ := interpret E
      simp only [Core.satisfies,realEval,Option.elim]
      exact Iff.rfl)
  have ne : ∃ i, E i B := by
    by_contra n
    have good (i x : M) (v : graphValue E f i x) : x ≠ A := by
      rintro rfl
      exact n ⟨i,(hB i).mpr ⟨(hf.1.1 i).mpr ⟨_,v⟩,v⟩⟩
    refine ni ⟨f,hf,fun i x v => (atStage i x v (good i x v)).1,?_⟩
    intro i j x u v
    rcases oh.2.2.2.1 i ((hf.1.1 i).mpr ⟨x,u⟩) j ((hf.1.1 j).mpr ⟨x,v⟩) with e|l|l
    · exact e
    · exact (((atStage j x v (good j x v)).2 i x l u).1 rfl).elim
    · exact (((atStage i x u (good i x u)).2 j x l v).1 rfl).elim
  obtain ⟨t,ht,m⟩ := oh.2.1 B (fun i hi => ((hB i).mp hi).1) ne
  obtain ⟨th,mark⟩ := (hB t).mp ht
  obtain ⟨g,hg,z,hz,q⟩ := step t th
  have e := (hf.1.2 t th).unique hz mark
  subst z
  have prev (i x : M) (u : graphValue E g i x) : graphValue E f i x ∧ x ≠ A := by
    obtain ⟨l,k⟩ := (restrictVal H hg i x).mp u
    refine ⟨k,?_⟩
    intro eqx
    subst x
    exact m i ((hB i).mpr ⟨oh.1 t th i l,k⟩) l
  refine ⟨t,g,ordMember oh th,restrOn H hf (oh.1 t th) hg,
    fun i x u => (atStage i x (prev i x u).1 (prev i x u).2).1,
    fun i j x y l u v => (atStage j y (prev j y v).1 (prev j y v).2).2 i x l (prev i x u).1,?_⟩
  intro y hy b
  obtain ⟨S,hS⟩ := makePool H A r g
  have sy := (hS y).mpr ⟨hy,b⟩
  have v := ((ruleIff H A r c t g A S hS).mp q).2 (fun n => n y sy)
  have sa := (sel S (fun x hx => ((hS x).mp hx).1) ⟨y,sy⟩).2 A v
  exact noSelf H A ((hS A).mp sa).1


private theorem transport (H : modelsZF E) {A t g : M} (ot : isOrdSet E t)
    (hg : graphOn E g t) (ran : isRange E g A)
    (inj : ∀ i j x, graphValue E g i x → graphValue E g j x → i = j) :
    ∃ r, wellOrdersSet E A r := by
  obtain ⟨D,hD,_⟩ := existsProduct E H A A
  obtain ⟨r,hr⟩ := cut H D (fun p => ∃ i j x y, E i j ∧ graphValue E g i x ∧
      graphValue E g j y ∧ kuratowski E x y p) (k := 1)
    (exist (exist (exist (exist (mem v3 v2 ⊓ Core.eval (↑₄ (some 0)) v3 v1 ⊓
      Core.eval (↑₄ (some 0)) v2 v0 ⊓ Core.pair v1 v0 (↑₄ v0))))))
    (fun _ => g) (by
      intro p
      let _ := interpret E
      simp only [Core.satisfies,existClause,Formula.realize_inf,memReal,realEval,
        Hartogs.rp,Option.elim,and_assoc])
  have dom {i x : M} (v : graphValue E g i x) := (hg.1.1 i).mpr ⟨x,v⟩
  have lt {i j x y : M} (u : graphValue E g i x) (v : graphValue E g j y) :
      graphValue E r x y ↔ E i j := by
    constructor
    · rintro ⟨p,hp,k⟩
      obtain ⟨a,b,z,w,l,s,d,q⟩ := ((hr p).mp hp).2
      obtain ⟨rfl,rfl⟩ := (pairEquality E H x y z w p p k q).mp rfl
      rwa [inj i a x u s,inj j b y v d]
    · intro l
      obtain ⟨p,k,_⟩ := pairExists E H x y
      have pd := (hD p).mpr ⟨x,(ran x).mpr ⟨i,u⟩,y,(ran y).mpr ⟨j,v⟩,k⟩
      exact ⟨p,(hr p).mpr ⟨pd,i,j,x,y,l,u,v,k⟩,k⟩
  refine ⟨r,fun p hp => (hD p).mp ((hr p).mp hp).1,?_,?_,?_,?_⟩
  · rintro S sub ⟨x,hx⟩
    obtain ⟨T,hT⟩ := cut H t (fun i => ∃ z, E z S ∧ graphValue E g i z) (k := 2)
      (exist (mem v0 (↑₂ 0) ⊓ Core.eval (↑₂ 1) v1 v0))
      (fun i => if i = 0 then S else g) (by
        intro i
        let _ := interpret E
        simp only [Core.satisfies,existClause,Formula.realize_inf,memReal,realEval,Option.elim]
        exact Iff.rfl)
    obtain ⟨i,u⟩ := (ran x).mp (sub x hx)
    obtain ⟨j,hj,m⟩ := ot.2.1 T (fun a ha => ((hT a).mp ha).1)
      ⟨i,(hT i).mpr ⟨dom u,x,hx,u⟩⟩
    obtain ⟨y,hy,v⟩ := ((hT j).mp hj).2
    refine ⟨y,hy,?_⟩
    intro z hz l
    obtain ⟨a,w⟩ := (ran z).mp (sub z hz)
    exact m a ((hT a).mpr ⟨dom w,z,hz,w⟩) ((lt w v).mp l)
  · intro x hx l
    obtain ⟨i,u⟩ := (ran x).mp hx
    exact noSelf H i ((lt u u).mp l)
  · intro x hx y hy
    obtain ⟨i,u⟩ := (ran x).mp hx
    obtain ⟨j,v⟩ := (ran y).mp hy
    rw [lt u v,lt v u]
    rcases ot.2.2.2.1 i (dom u) j (dom v) with e|l
    · subst j
      exact Or.inl ((hg.1.2 i (dom u)).unique u v)
    · exact Or.inr l
  · intro x hx y hy z hz a b
    obtain ⟨i,u⟩ := (ran x).mp hx
    obtain ⟨j,v⟩ := (ran y).mp hy
    obtain ⟨k,w⟩ := (ran z).mp hz
    exact (lt u w).mpr (ot.2.2.2.2 i (dom u) j (dom v) k (dom w)
      ⟨(lt u v).mp a,(lt v w).mp b⟩)

private theorem wellIff :
    Core.satisfies E Core.wellOrderingAx default ↔ ∀ A, ∃ r, wellOrdersSet E A r := by
  let _ := interpret E
  simp only [Core.satisfies,Core.wellOrderingAx,univClause,existClause,Hartogs.rwOrder,Option.elim]

end Enumeration
open Enumeration

theorem choiceWellOrdering : Specs.JointFoundations.FND02.choiceWellOrdering_type.{w} := by
  intro M _ E H ac
  apply wellIff.mpr
  intro A
  obtain ⟨c,sel⟩ := fromChoice H A ac
  obtain ⟨r,hr,_⟩ := existsProduct E H A A
  obtain ⟨t,g,ot,hg,into,inc,stop⟩ := enumerate H sel r
  refine transport H ot hg ?_ ?_
  · intro y
    refine ⟨?_,fun ⟨i,v⟩ => into i y v⟩
    intro hy
    by_contra n
    apply stop y hy
    intro i x v
    obtain ⟨p,k,_⟩ := pairExists E H x y
    exact ⟨into i x v,fun e => n ⟨i,e ▸ v⟩,p,(hr p).mpr ⟨x,into i x v,y,hy,k⟩,k⟩
  · intro i j x u v
    rcases ot.2.2.2.1 i ((hg.1.1 i).mpr ⟨x,u⟩) j ((hg.1.1 j).mpr ⟨x,v⟩) with e|l|l
    · exact e
    · exact ((inc i j x x l u v).1 rfl).elim
    · exact ((inc j i x x l v u).1 rfl).elim

theorem wellOrderingZorn : Specs.JointFoundations.FND02.wellOrderingZorn_type.{w} := by
  intro M _ E H wo
  let _ := interpret E
  simp only [Core.satisfies,Core.zornAx,Choice.partialOrder,Choice.chain,Choice.boundedChains,
    Choice.hasMaximal,Core.subset,Core.bex,Core.ball,univClause,existClause,
    Formula.realize_imp,Formula.realize_inf,Formula.realize_sup,memReal,eqReal,
    realEval,Option.elim]
  intro A r hyp
  obtain ⟨⟨_,⟨⟨⟨_,refl⟩,anti⟩,trans⟩⟩,bound⟩ := hyp
  obtain ⟨w,hw⟩ := wellIff.mp wo A
  obtain ⟨c,sel⟩ := fromOrder H hw
  obtain ⟨t,g,ot,hg,into,inc,stop⟩ := enumerate H sel r
  obtain ⟨C,hC,_⟩ := existsRange E H g
  have sub (x : M) (hx : E x C) : E x A := by
    obtain ⟨i,v⟩ := (hC x).mp hx
    exact into i x v
  have chain (x : M) (hx : E x C) (y : M) (hy : E y C) :
      graphValue E r x y ∨ graphValue E r y x := by
    obtain ⟨i,u⟩ := (hC x).mp hx
    obtain ⟨j,v⟩ := (hC y).mp hy
    have hi := (hg.1.1 i).mpr ⟨x,u⟩
    rcases ot.2.2.2.1 i hi j ((hg.1.1 j).mpr ⟨y,v⟩) with e|l|l
    · subst j
      have eqxy := (hg.1.2 i hi).unique u v
      subst y
      exact Or.inl (refl x (sub x hx))
    · exact Or.inl (inc i j x y l u v).2
    · exact Or.inr (inc j i y x l v u).2
  obtain ⟨p,hp,ub⟩ := bound C ⟨sub,chain⟩
  refine ⟨p,hp,?_⟩
  intro q hq pq
  by_contra ne
  apply stop q hq
  intro i x u
  have xp := ub x ((hC x).mpr ⟨i,u⟩)
  refine ⟨into i x u,?_,trans x (into i x u) p hp q hq ⟨xp,pq⟩⟩
  intro e
  subst x
  exact ne (anti p hp q hq ⟨pq,xp⟩)

end JointFoundations.FND02
