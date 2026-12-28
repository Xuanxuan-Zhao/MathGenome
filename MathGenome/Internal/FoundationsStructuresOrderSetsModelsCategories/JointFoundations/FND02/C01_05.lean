import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C01_05
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Rank
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C02_02
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core Core.ClassRec Core.Recursion Core.OrdinalRec
open private extSet two unionSet power memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

namespace HierarchyProof
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {α : Type} {k : ℕ}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))

private def below (g x : α) : Form α :=
  exist (exist (Core.eval (some (some g)) v1 v0 ⊓ Core.subset (some (some x)) v0))

private def fits (E : M → M → Prop) (g x : M) :=
  ∃ i z, graphValue E g i z ∧ setIncl E x z

private theorem belowReal (g x : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (below g x) s ↔ fits E (s g) (s x) := by
  let _ := interpret E
  simp only [below, Core.subset, Core.ball, existClause, univClause, Formula.realize_inf,
    Formula.realize_imp, realEval, memReal, Option.elim, fits, setIncl]

private def stage : Rule 0 := univ ((mem v0 v1).iff (below v2 v0))

private theorem stageReal (v : Fin 0 → M) (a g A : M) :
    ruleValue E stage v a g A ↔ ∀ x, E x A ↔ fits E g x := by
  let _ := interpret E
  simp only [ruleValue, Core.satisfies, stage, univClause, Formula.realize_iff,
    memReal, belowReal, Option.elim]

private theorem stageTotal (H : modelsZF E) (v : Fin 0 → M) : total E stage v := by
  intro a _ g _
  obtain ⟨r,hr⟩ := (existsRange E H g).exists
  obtain ⟨u,hu⟩ := unionSet H r
  obtain ⟨p,hp⟩ := power H u
  obtain ⟨A,hA⟩ := cut H p (fits E g) (below (some (0 : Fin 1)) none)
    (fun _ => g) (fun x => belowReal _ _ _)
  have ha : ∀ x, E x A ↔ fits E g x := by
    intro x
    rw [hA]
    refine and_iff_right_of_imp ?_
    rintro ⟨i,z,hz,sub⟩
    exact (hp x).mpr fun t ht => (hu t).mpr ⟨z,(hr z).mpr ⟨i,hz⟩,sub t ht⟩
  refine ⟨A,(stageReal v a g A).mpr ha,fun B hb => ?_⟩
  exact extSet H fun t => ((stageReal v a g B).mp hb t).trans (ha t).symm

private def app (p : Rel k) (u : Fin k → α) (x y : α) : Form α :=
  Formula.relabel (fun i => i.elim y (fun j => j.elim x u)) p

private theorem appReal (p : Rel k) (u : Fin k → α) (x y : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (app p u x y) s ↔ instanceRel E p (s ∘ u) (s x) (s y) := by
  let _ := interpret E
  unfold app instanceRel Core.satisfies
  rw [Formula.realize_relabel]
  apply iff_of_eq
  congr 1
  funext i
  rcases i with (_ | _ | j) <;> rfl

private def closedApp (p : Rel 0) (x y : α) := app p Fin.elim0 x y

private theorem closedReal (p : Rel 0) (x y : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (closedApp p x y) s ↔
      instanceRel E p Fin.elim0 (s x) (s y) := by
  rw [closedApp, appReal, show s ∘ (Fin.elim0 : Fin 0 → α) = Fin.elim0 from Subsingleton.elim _ _]

private def test (r q : Rel 0) : Dom 0 :=
  univ (univ (univ ((closedApp q v3 v2 ⊓ closedApp r v1 v0).imp
    ((mem v1 v2).iff (mem v0 v3)))))

private abbrev rel (E : M → M → Prop) (p : Rel 0) := instanceRel E p Fin.elim0

private theorem testReal (r q : Rel 0) (a : M) :
    a ∈ classSet E ⟨0,test r q,Fin.elim0⟩ ↔
    ∀ A x z, rel E q a A ∧ rel E r x z → (E x A ↔ E z a) := by
  let _ := interpret E
  simp only [Core.classSet, Set.mem_ofPred_eq, Core.satisfies, test, univClause, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_iff, closedReal, memReal, Option.elim, rel]

private theorem characterize (H : modelsZF E) {r q : Rel 0}
    (hr : Rank.ranks E (rel E r)) (hv : onOrd E stage Fin.elim0 (rel E q))
    (a A : M) (hA : rel E q a A) (x z : M) (hz : rel E r x z) : E x A ↔ E z a := by
  suffices h : ∀ b, isOrdSet E b → b ∈ classSet E ⟨0,test r q,Fin.elim0⟩ from
    (testReal r q a).mp (h a (hv.1 a A hA)) A x z ⟨hA,hz⟩
  apply transfiniteInduction E H
  intro b hb ih
  apply (testReal r q b).mpr
  rintro B t u ⟨hB,hu⟩
  obtain ⟨uniq,g,hg,ag,C,hC,hstep⟩ := hv.2 b hb
  obtain rfl := uniq.unique hC hB
  rw [(stageReal _ _ _ _).mp hstep]
  obtain ⟨ou,_,_,bound⟩ := hr.2 t u hu
  have sub (i : M) (hi : E i b) (D : M) (hd : rel E q i D) :
      setIncl E t D ↔ setIncl E u i := by
    rw [bound i (ordMember hb hi)]
    have eqn := (testReal r q i).mp (ih i hi)
    constructor
    · exact fun h j hj z hz => (eqn D j z ⟨hd,hz⟩).mp (h j hj)
    · intro h j hj
      obtain ⟨z,hz⟩ := (hr.1 j).exists
      exact (eqn D j z ⟨hd,hz⟩).mpr (h j hj z hz)
  constructor
  · rintro ⟨i,D,he,hs⟩
    have hi := (hg.1.1 i).mpr ⟨D,he⟩
    have incl := (sub i hi D ((ag i hi D).mp he)).mp hs
    rcases (ordinalComparison E H u i ou (ordMember hb hi)).2.2.2.1.mp incl with h | rfl
    · exact hb.1 i hi u h
    · exact hi
  · intro h
    obtain ⟨D,hd⟩ := (hv.2 u ou).1.exists
    exact ⟨u,D,(ag u h D).mpr hd,(sub u h D hd).mpr fun _ => id⟩

private theorem successorOrd (H : modelsZF E) {a : M} (ha : isOrdSet E a) :
    ∃ b, isOrdSet E b ∧ Omega.nextSet E a b := by
  obtain ⟨s,hs⟩ := two H a a
  obtain ⟨p,hp⟩ := two H a s
  obtain ⟨b,hb⟩ := unionSet H p
  have hn : Omega.nextSet E a b := by
    intro t
    rw [hb]
    constructor
    · rintro ⟨z,hz,ht⟩
      rcases (hp z).mp hz with rfl | rfl
      · exact .inl ht
      · exact .inr (((hs t).mp ht).elim id id)
    · rintro (h | rfl)
      · exact ⟨a,(hp a).mpr (.inl rfl),h⟩
      · exact ⟨s,(hp s).mpr (.inr rfl),(hs _).mpr (.inl rfl)⟩
  refine ⟨b,⟨?_,ordinalsWellOrdered H ?_⟩,hn⟩
  · intro x hx t ht
    apply (hn t).mpr
    rcases (hn x).mp hx with h | rfl
    · exact .inl (ha.1 x h t ht)
    · exact .inl ht
  · intro x hx
    rcases (hn x).mp hx with h | rfl
    · exact ordMember ha h
    · exact ha

private theorem finishHierarchy (H : modelsZF E) {r q : Rel 0}
    (hr : Rank.ranks E (rel E r)) (hv : onOrd E stage Fin.elim0 (rel E q)) :
    hierarchy E (rel E r) (rel E q) := by
  have eqn := characterize H hr hv
  refine ⟨hr,hv.1,fun a ha => (hv.2 a ha).1,?_,?_⟩
  · intro a A hA
    have oa := hv.1 a A hA
    refine ⟨?_,?_,?_,?_,?_,eqn a A hA⟩
    · intro x hx y hy
      obtain ⟨z,hz⟩ := (hr.1 x).exists
      obtain ⟨t,ht⟩ := (hr.1 y).exists
      exact (eqn a A hA y t ht).mpr (oa.1 z ((eqn a A hA x z hz).mp hx) t
        (((hr.2 x z hz).2.1 t).mpr ⟨y,hy,t,ht,.inr rfl⟩))
    · intro empty x hx
      obtain ⟨z,hz⟩ := (hr.1 x).exists
      exact empty z ((eqn a A hA x z hz).mp hx)
    · intro b B hB hn x
      obtain ⟨z,hz⟩ := (hr.1 x).exists
      obtain ⟨oz,_,_,bound⟩ := hr.2 x z hz
      rw [eqn b B hB x z hz, hn z, ← (ordinalComparison E H z a oz oa).2.2.2.1, bound a oa]
      constructor
      · intro h y hy
        obtain ⟨t,ht⟩ := (hr.1 y).exists
        exact (eqn a A hA y t ht).mpr (h y hy t ht)
      · exact fun h y hy t ht => (eqn a A hA y t ht).mp (h y hy)
    · intro lim x
      obtain ⟨z,hz⟩ := (hr.1 x).exists
      rw [eqn a A hA x z hz]
      constructor
      · intro h
        obtain ⟨b,ob,hn⟩ := successorOrd H (ordMember oa h)
        obtain ⟨B,hB⟩ := (hv.2 b ob).1.exists
        refine ⟨b,?_,B,hB,(eqn b B hB x z hz).mpr ((hn z).mpr (.inr rfl))⟩
        apply (ordinalComparison E H b a ob oa).2.2.2.2.mpr
        refine ⟨?_,fun e => lim.2 ⟨z,e ▸ hn⟩⟩
        intro t ht
        rcases (hn t).mp ht with ht | rfl
        · exact oa.1 z h t ht
        · exact h
      · rintro ⟨b,hb,B,hB,h⟩
        exact oa.1 b hb z ((eqn b B hB x z hz).mp h)
    · intro b B hB hab x hx
      obtain ⟨z,hz⟩ := (hr.1 x).exists
      exact (eqn b B hB x z hz).mpr ((hv.1 b B hB).1 a hab z ((eqn a A hA x z hz).mp hx))
  · intro x
    obtain ⟨z,hz⟩ := (hr.1 x).exists
    obtain ⟨a,oa,hn⟩ := successorOrd H (hr.2 x z hz).1
    obtain ⟨A,hA⟩ := (hv.2 a oa).1.exists
    exact ⟨a,A,hA,(eqn a A hA x z hz).mpr ((hn z).mpr (.inr rfl))⟩

end HierarchyProof
open HierarchyProof

theorem cumulativeHierarchy : Specs.JointFoundations.FND02.cumulativeHierarchy_type.{w} := by
  obtain ⟨_,r,hr⟩ := rankRecursion.{w}
  obtain ⟨q,hq⟩ := transfiniteRecursion.{w} stage
  refine ⟨r,q,?_⟩
  intro M _ E H v
  rw [show v = Fin.elim0 from Subsingleton.elim _ _]
  exact finishHierarchy H (hr E H Fin.elim0).2.2.1
    (hq E H Fin.elim0 (stageTotal H Fin.elim0)).1


namespace HierarchyProof
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {k : ℕ}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "up3" i:max => some (some (some i))

private def witnessRank (r : Rel 0) (p : Rel k) : Rel k :=
  exist (app p (fun i => up3 i) v2 v0 ⊓ closedApp r v0 v1)

private theorem witnessReal (r : Rel 0) (p : Rel k) (v : Fin k → M) (x z : M) :
    instanceRel E (witnessRank r p) v x z ↔ ∃ y, instanceRel E p v x y ∧ rel E r y z := by
  let _ := interpret E
  unfold instanceRel
  simp only [Core.satisfies, witnessRank, existClause, Formula.realize_inf, appReal,
    closedReal, Function.comp_def, Option.elim]
  rfl

private def leastCode (p : Rel k) : Rel k :=
  p ⊓ univ ((mem v0 v1).imp (app p (fun i => up3 i) v2 v0).not)

private theorem leastReal (p : Rel k) (v : Fin k → M) (x z : M) :
    instanceRel E (leastCode p) v x z ↔ instanceRel E p v x z ∧
      ∀ t, E t z → ¬ instanceRel E p v x t := by
  let _ := interpret E
  unfold instanceRel
  simp only [Core.satisfies, leastCode, Formula.realize_inf, univClause, Formula.realize_imp,
    Formula.realize_not, memReal, appReal, Function.comp_def, Option.elim]
  rfl

private theorem leastUnique (H : modelsZF E) (p : Rel k) (v : Fin k → M) (x : M)
    (ord : ∀ z, instanceRel E p v x z → isOrdSet E z)
    (ex : ∃ z, instanceRel E p v x z) : ∃! z, instanceRel E (leastCode p) v x z := by
  obtain ⟨z,hz⟩ := ex
  obtain ⟨a,oa,hn⟩ := successorOrd H (ord z hz)
  have sep : ∃ b, ∀ t, E t b ↔ E t a ∧ instanceRel E p v x t := by
    apply cut H a (instanceRel E p v x)
      (app p (fun i => some i.succ) (some (0 : Fin (k+1))) none) (Fin.cons x v)
    intro t
    let _ := interpret E
    unfold JointFoundations.FND02.satisfies Core.satisfies
    rw [appReal]
    simp only [Function.comp_def, Option.elim, Fin.cons_zero, Fin.cons_succ]
  obtain ⟨b,hb⟩ := sep
  obtain ⟨u,hu,minimal⟩ := oa.2.1 b (fun i hi => ((hb i).mp hi).1)
    ⟨z,(hb z).mpr ⟨(hn z).mpr (.inr rfl),hz⟩⟩
  obtain ⟨ua,pu⟩ := (hb u).mp hu
  have m : ∀ t, E t u → ¬ instanceRel E p v x t :=
    fun t ht pt => minimal t ((hb t).mpr ⟨oa.1 u ua t ht,pt⟩) ht
  refine ⟨u,(leastReal p v x u).mpr ⟨pu,m⟩,?_⟩
  intro t ht
  obtain ⟨pt,mt⟩ := (leastReal p v x t).mp ht
  rcases (ordinalComparison E H t u (ord t pt) (ord u pu)).1 with h | h | h
  · exact (m t h pt).elim
  · exact h
  · exact (mt u h pu).elim

end HierarchyProof

theorem collectionScheme : Specs.JointFoundations.FND02.collectionScheme_type.{w} := by
  intro M _ E H k p v a h
  obtain ⟨r,q,allH⟩ := cumulativeHierarchy.{w}
  obtain ⟨hr,_,stages,laws,_⟩ := allH E H Fin.elim0
  let P := witnessRank r p
  have ord (x z : M) (hz : instanceRel E P v x z) : isOrdSet E z := by
    obtain ⟨y,_,hy⟩ := (witnessReal r p v x z).mp hz
    exact (hr.2 y z hy).1
  have unique (x : M) (hx : E x a) : ∃! z, instanceRel E (leastCode P) v x z := by
    obtain ⟨y,hy⟩ := h x hx
    obtain ⟨z,hz⟩ := (hr.1 y).exists
    exact leastUnique H P v x (ord x) ⟨z,(witnessReal r p v x z).mpr ⟨y,hy,hz⟩⟩
  obtain ⟨b,hb⟩ := (exactImage E H (leastCode P) v a unique).exists
  have ob (z : M) (hz : E z b) : isOrdSet E z := by
    obtain ⟨x,_,hx⟩ := (hb z).mp hz
    exact ord x z ((leastReal P v x z).mp hx).1
  obtain ⟨_,u,_,ou,bound,_⟩ := ordinalFamily E H b ob
  obtain ⟨s,os,hn⟩ := successorOrd H ou
  obtain ⟨S,hS⟩ := (stages s os).exists
  refine ⟨S,?_⟩
  intro x hx
  obtain ⟨z,hz⟩ := (unique x hx).exists
  obtain ⟨y,hy,ry⟩ := (witnessReal r p v x z).mp ((leastReal P v x z).mp hz).1
  exact ⟨y,((laws s S hS).2.2.2.2.2 y z ry).mpr
    ((hn z).mpr (bound z ((hb z).mpr ⟨x,hx,hz⟩))),hy⟩

end JointFoundations.FND02
