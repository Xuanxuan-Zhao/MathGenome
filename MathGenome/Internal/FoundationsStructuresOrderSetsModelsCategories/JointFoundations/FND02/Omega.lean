import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Omega
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core Core.Omega
open private extSet two unionSet power exactUnique memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

variable {M : Type w} [Nonempty M] {E : M → M → Prop} {o : M}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))

private theorem voidEq (H : modelsZF E) {x y : M} (h : voidSet E x) (k : voidSet E y) : x = y :=
  extSet H fun t => iff_of_false (h t) (k t)

private theorem nextEq (H : modelsZF E) {x y z : M} (h : nextSet E x y) (k : nextSet E x z) : y = z :=
  extSet H fun t => (h t).trans (k t).symm

private theorem closeNext (H : modelsZF E) {a x y : M} (h : inductiveSet E a) (hx : E x a)
    (k : nextSet E x y) : E y a := by
  obtain ⟨z,hz,l⟩ := h.2 x hx
  rwa [nextEq H k l]

private theorem closeZero (H : modelsZF E) {a x : M} (h : inductiveSet E a)
    (k : voidSet E x) : E x a := by
  obtain ⟨z,hz,l⟩ := h.1
  rwa [voidEq H k l]

private theorem cut (H : modelsZF E) (a : M) (P : M → Prop)
    {k : ℕ} (p : Form (Option (Fin k))) (v : Fin k → M)
    (hs : ∀ x, satisfies E p (fun i => i.elim x v) ↔ P x) :
    ∃ b, ∀ x, E x b ↔ E x a ∧ P x := by
  obtain ⟨b,hb,_⟩ := exactSubset E H p v a
  exact ⟨b,fun x => (hb x).trans (and_congr_right' (hs x))⟩

private theorem indBy (H : modelsZF E) (ho : leastInductive E o) (P : M → Prop)
    {k : ℕ} (p : Form (Option (Fin k))) (v : Fin k → M)
    (hs : ∀ x, satisfies E p (fun i => i.elim x v) ↔ P x)
    (base : ∀ z, voidSet E z → P z)
    (step : ∀ x y, E x o → nextSet E x y → P x → P y) :
    ∀ x, E x o → P x := by
  obtain ⟨b,hb⟩ := cut H o P p v hs
  have hi : inductiveSet E b := by
    obtain ⟨z,hz,k⟩ := ho.1.1
    refine ⟨⟨z,(hb z).mpr ⟨hz,base z k⟩,k⟩,?_⟩
    intro x hx
    obtain ⟨h,l⟩ := (hb x).mp hx
    obtain ⟨y,hy,m⟩ := ho.1.2 x h
    exact ⟨y,(hb y).mpr ⟨hy,step x y h m l⟩,m⟩
  exact fun x hx => ((hb x).mp (ho.2 b hi x hx)).2

theorem omegaInduction : Specs.JointFoundations.FND02.omegaInduction_type.{w} := by
  intro M _ E H o ho c
  exact indBy H ho (fun x => x ∈ classSet E c) c.predicate c.params (fun _ => Iff.rfl)

private def indFormula {α : Type} (a : α) : Form α :=
  bex a (empty v0) ⊓ ball a (bex (some a) (successor v1 v0))

private theorem intersection (H : modelsZF E) {a b : M} (ha : inductiveSet E a)
    (hb : inductiveSet E b) : ∃ c, incl E c a ∧ incl E c b ∧ inductiveSet E c := by
  obtain ⟨c,hc⟩ := cut H a (fun x => E x b) (k := 1) (mem none (some 0)) (fun _ => b)
    (fun _ => Iff.rfl)
  obtain ⟨z,hz,k⟩ := ha.1
  refine ⟨c,fun t h => ((hc t).mp h).1,fun t h => ((hc t).mp h).2,
    ⟨z,(hc z).mpr ⟨hz,closeZero H hb k⟩,k⟩,?_⟩
  intro x hx
  obtain ⟨l,m⟩ := (hc x).mp hx
  obtain ⟨y,hy,n⟩ := ha.2 x l
  exact ⟨y,(hc y).mpr ⟨hy,closeNext H hb m n⟩,n⟩

theorem omegaExists : Specs.JointFoundations.FND02.omegaExists_type.{w} := by
  intro M _ E H
  obtain ⟨I,hI⟩ := (infinitySemantics E).mp (H _ (by simp [memZF]))
  change inductiveSet E I at hI
  have spec (x : M) : satisfies E (univ ((indFormula v0).imp (mem v1 v0)) :
      Form (Option (Fin 0))) (fun i => i.elim x (Fin.elim0)) ↔
      ∀ a, inductiveSet E a → E x a := by
    let _ := interpret E
    simp only [Core.satisfies, indFormula, Core.bex, Core.ball, Core.empty, Core.successor, univClause, existClause,
      Formula.realize_imp, Formula.realize_inf, Formula.realize_not, Formula.realize_iff,
      Formula.realize_sup, memReal, eqReal, Option.elim, inductiveSet, voidSet, nextSet]
  obtain ⟨o,ho⟩ := cut H I _ _ _ spec
  have l : leastInductive E o := by
    obtain ⟨z,hz,k⟩ := hI.1
    refine ⟨⟨⟨z,(ho z).mpr ⟨hz,fun _ h => closeZero H h k⟩,k⟩,?_⟩,
      fun a h x hx => ((ho x).mp hx).2 a h⟩
    intro x hx
    obtain ⟨u,v⟩ := (ho x).mp hx
    obtain ⟨y,hy,m⟩ := hI.2 x u
    exact ⟨y,(ho y).mpr ⟨hy,fun a h => closeNext H h (v a h) m⟩,m⟩
  refine ⟨o,⟨l,?_⟩,fun b h => extSet H fun t => ⟨h.1.2 o l.1 t,l.2 b h.1.1 t⟩⟩
  intro J hJ x
  refine ⟨fun hx b _ hb => l.2 b hb x hx,?_⟩
  intro h
  obtain ⟨c,hc,k,m⟩ := intersection H hJ l.1
  exact k x (h c hc m)


private theorem noLoop (H : modelsZF E) (x : M) : ¬ E x x := by
  obtain ⟨a,ha⟩ := two H x x
  have h := (ha x).mpr (.inl rfl)
  obtain ⟨t,ht,k⟩ := (foundationSemantics E).mp (H _ (by simp [memZF])) a ⟨x,h⟩
  rw [or_self_iff.mp ((ha t).mp ht)] at k
  exact fun l => k x l h

private theorem naturalFacts (H : modelsZF E) (ho : leastInductive E o) :
    ∀ n, E n o → incl E n o ∧ transSet E n ∧ (voidSet E n ∨ ∃ i, E i o ∧ nextSet E i n) := by
  refine indBy H ho _ (k := 1) (subset v0 (some 0) ⊓ (ball v0 (subset v0 v1) ⊓
    (empty v0 ⊔ bex (some 0) (successor v0 v1)))) (fun _ => o) ?_ ?_ ?_
  · intro x
    let _ := interpret E
    simp only [Core.satisfies, Core.subset, Core.ball, Core.bex, Core.empty, Core.successor,
      univClause, existClause, Formula.realize_inf, Formula.realize_imp, Formula.realize_sup,
      Formula.realize_not, Formula.realize_iff, memReal, eqReal, Option.elim,
      incl, transSet, voidSet, nextSet]
  · exact fun z hz => ⟨fun t h => (hz t h).elim,fun t h => (hz t h).elim,.inl hz⟩
  · rintro n s hn hs ⟨l,k,_⟩
    refine ⟨?_,?_,.inr ⟨n,hn,hs⟩⟩
    · intro i hi
      rcases (hs i).mp hi with h | rfl
      · exact l i h
      · exact hn
    · intro i hi j hj
      apply (hs j).mpr
      left
      rcases (hs i).mp hi with h | rfl
      · exact k i h j hj
      · exact hj

private theorem gap (H : modelsZF E) (ho : leastInductive E o) {n s : M}
    (hs : nextSet E n s) : ∀ m, E m o → E n m → s = m ∨ E s m := by
  refine indBy H ho (fun m => E n m → s = m ∨ E s m) (k := 2)
    ((mem (some 0) v0).imp (Core.eq (some 1) v0 ⊔ mem (some 1) v0))
    (fun j => if j = 0 then n else s) ?_ (fun z hz h => (hz n h).elim) ?_
  · intro x
    let _ := interpret E
    simp only [Core.satisfies, Formula.realize_imp, Formula.realize_sup, eqReal, memReal]
    exact Iff.rfl
  · intro x y _ hy ih h
    rcases (hy n).mp h with k | rfl
    · exact .inr ((hy s).mpr (ih k).symm)
    · exact .inl (nextEq H hs hy)

private theorem comparable (H : modelsZF E) (ho : leastInductive E o) :
    ∀ n, E n o → ∀ m, E m o → E m n ∨ m = n ∨ E n m := by
  refine indBy H ho _ (k := 1)
    (ball (some 0) (mem v0 v1 ⊔ (Core.eq v0 v1 ⊔ mem v1 v0))) (fun _ => o) ?_ ?_ ?_
  · intro x
    let _ := interpret E
    simp only [Core.satisfies, Core.ball, univClause, Formula.realize_imp,
      Formula.realize_sup, memReal, eqReal, Option.elim]
  · intro z hz
    refine indBy H ho _ (k := 1) (mem v0 (some 0) ⊔
      (Core.eq v0 (some 0) ⊔ mem (some 0) v0)) (fun _ => z) ?_ ?_ ?_
    · intro x
      let _ := interpret E
      simp only [Core.satisfies, Formula.realize_sup, memReal, eqReal, Option.elim]
    · exact fun x hx => .inr (.inl (voidEq H hx hz))
    · intro x y _ hy ih
      rcases ih with h | h | h
      · exact (hz x h).elim
      · exact .inr (.inr ((hy z).mpr (.inr h.symm)))
      · exact .inr (.inr ((hy z).mpr (.inl h)))
  · intro n s _ hs ih m hm
    rcases ih m hm with h | h | h
    · exact .inl ((hs m).mpr (.inl h))
    · exact .inl ((hs m).mpr (.inr h))
    · exact .inr ((gap H ho hs m hm h).imp_left Eq.symm)

theorem omegaOrder : Specs.JointFoundations.FND02.omegaOrder_type.{w} := by
  intro M _ E H o ho
  refine ⟨fun n hn => (naturalFacts H ho n hn).1,?_⟩
  intro n hn
  obtain ⟨s,h,hs⟩ := ho.1.2 n hn
  exact ⟨(naturalFacts H ho n hn).2.1,noLoop H n,(naturalFacts H ho n hn).2.2,
    comparable H ho n hn,s,h,hs,fun m hm => ⟨gap H ho hs m hm,by
      have k := (hs n).mpr (.inr rfl)
      rintro (rfl | l)
      · exact k
      · exact (naturalFacts H ho m hm).2.1 s l n k⟩⟩


omit [Nonempty M] in
private theorem valSub {f g : M} (h : incl E f g) {i y : M} (k : graphValue E f i y) :
    graphValue E g i y := by
  obtain ⟨z,hz,p⟩ := k
  exact ⟨z,h z hz,p⟩

private theorem restrOn (H : modelsZF E) {f d m r : M} (hf : graphOn E f d)
    (l : incl E m d) (hr : isRestriction E f m r) : graphOn E r m := by
  have val (x y : M) : graphValue E r x y ↔ E x m ∧ graphValue E f x y := by
    constructor
    · rintro ⟨z,hz,p⟩
      obtain ⟨k,u,hu,v,q⟩ := (hr z).mp hz
      obtain ⟨rfl,rfl⟩ := (pairEquality E H x y u v z z p q).mp rfl
      exact ⟨hu,z,k,p⟩
    · rintro ⟨hx,z,hz,p⟩
      exact ⟨z,(hr z).mpr ⟨hz,x,hx,y,p⟩,p⟩
  have total (x : M) (h : E x m) : ∃! y, graphValue E r x y := by
    obtain ⟨y,hy,u⟩ := hf.1.2 x (l x h)
    exact ⟨y,(val x y).mpr ⟨h,hy⟩,fun t k => u t ((val x t).mp k).2⟩
  exact ⟨⟨fun x => ⟨fun h => (total x h).exists,fun ⟨y,k⟩ => ((val x y).mp k).1⟩,total⟩,
    fun z h => ((hr z).mp h).2⟩

private theorem restrOfSub (H : modelsZF E) {f d m r : M} (hf : graphOn E f d)
    (hr : graphOn E r m) (l : incl E r f) : isRestriction E f m r := by
  intro z
  refine ⟨fun h => ⟨l z h,hr.2 z h⟩,?_⟩
  rintro ⟨hz,x,hx,y,p⟩
  obtain ⟨t,⟨w,hw,q⟩,_⟩ := hr.1.2 x hx
  have h : E x d := (hf.1.1 x).mpr ⟨y,z,hz,p⟩
  have e := (hf.1.2 x h).unique (y₁ := y) (y₂ := t) ⟨z,hz,p⟩ ⟨w,l w hw,q⟩
  rw [(pairEquality E H x y x t z w p q).mpr ⟨rfl,e⟩]
  exact hw

private theorem extendGraph (H : modelsZF E) {f n s : M} (hf : graphOn E f n)
    (hs : nextSet E n s) (y : M) : ∃ g, appended E f n y g ∧ graphOn E g s := by
  obtain ⟨p,hp,_⟩ := pairExists E H n y
  obtain ⟨q,hq⟩ := two H p p
  obtain ⟨u,hu⟩ := two H f q
  obtain ⟨g,hg⟩ := unionSet H u
  have app : appended E f n y g := by
    intro z
    rw [hg]
    constructor
    · rintro ⟨t,ht,h⟩
      rcases (hu t).mp ht with rfl | rfl
      · exact .inl h
      · exact .inr (or_self_iff.mp ((hq z).mp h) ▸ hp)
    · rintro (h | h)
      · exact ⟨f,(hu f).mpr (.inl rfl),h⟩
      · exact ⟨q,(hu q).mpr (.inr rfl),(hq z).mpr (.inl ((pairExists E H n y).unique h hp))⟩
  have val (x t : M) : graphValue E g x t ↔ graphValue E f x t ∨ (x = n ∧ t = y) := by
    constructor
    · rintro ⟨z,hz,k⟩
      rcases (app z).mp hz with h | h
      · exact .inl ⟨z,h,k⟩
      · exact .inr ((pairEquality E H x t n y z z k h).mp rfl)
    · rintro (⟨z,hz,k⟩ | ⟨rfl,rfl⟩)
      · exact ⟨z,(app z).mpr (.inl hz),k⟩
      · exact ⟨p,(app p).mpr (.inr hp),hp⟩
  have dom (x t : M) (h : graphValue E f x t) := (hf.1.1 x).mpr ⟨t,h⟩
  have total (x : M) (h : E x s) : ∃! t, graphValue E g x t := by
    rcases (hs x).mp h with k | rfl
    · obtain ⟨t,ht,u⟩ := hf.1.2 x k
      refine ⟨t,(val x t).mpr (.inl ht),?_⟩
      intro w hw
      rcases (val x w).mp hw with l | ⟨rfl,_⟩
      · exact u w l
      · exact (noLoop H _ k).elim
    · refine ⟨y,(val x y).mpr (.inr ⟨rfl,rfl⟩),?_⟩
      intro t ht
      exact ((val x t).mp ht).elim (fun l => (noLoop H x (dom x t l)).elim) And.right
  refine ⟨g,app,⟨fun x => ⟨fun h => (total x h).exists,?_⟩,total⟩,?_⟩
  · rintro ⟨t,ht⟩
    exact (hs x).mpr (((val x t).mp ht).imp (dom x t) And.left)
  · intro z hz
    rcases (app z).mp hz with h | h
    · obtain ⟨x,hx,k⟩ := hf.2 z h
      exact ⟨x,(hs x).mpr (.inl hx),k⟩
    · exact ⟨n,(hs n).mpr (.inr rfl),y,h⟩


private theorem seqIff (H : modelsZF E) (a n f : M) : finiteSeq E a n f ↔
    graphOn E f n ∧ ∀ z, E z f → ∃ x, E x n ∧ ∃ y, E y a ∧ kuratowski E x y z := by
  constructor
  · rintro ⟨h,k⟩
    refine ⟨h,?_⟩
    intro z hz
    obtain ⟨x,hx,y,p⟩ := h.2 z hz
    exact ⟨x,hx,y,k x y ⟨z,hz,p⟩,p⟩
  · rintro ⟨h,k⟩
    refine ⟨h,?_⟩
    rintro i y ⟨z,hz,p⟩
    obtain ⟨x,_,t,ht,q⟩ := k z hz
    obtain ⟨rfl,rfl⟩ := (pairEquality E H i y x t z z p q).mp rfl
    exact ht

theorem finiteSequences : Specs.JointFoundations.FND02.finiteSequences_type.{w} := by
  intro M _ E H o ho a
  constructor
  · obtain ⟨u,hu,_⟩ := existsProduct E H o a
    obtain ⟨b,hb⟩ := power H u
    let p : Form (Option (Fin 2)) := bex (some 0) (mapEntry v0 (some (some 1)) v1)
    let v : Fin 2 → M := fun j => if j = 0 then o else a
    have spec (f : M) : satisfies E p (fun i => i.elim f v) ↔
        ∃ n, E n o ∧ finiteSeq E a n f := by
      let _ := interpret E
      unfold p bex satisfies Core.satisfies Core.bex
      rw [existClause]
      apply exists_congr
      intro n
      rw [Formula.realize_inf]
      apply and_congr_right'
      let s : Option (Option (Fin 2)) → M := fun i => i.elim n (fun j => j.elim f v)
      exact (graphFormulas E s v0 (some (some 1)) v1).2.2.2.2.2.2.2.2 |>.trans (seqIff H a n f).symm
    obtain ⟨S,hS⟩ := cut H b _ p v spec
    apply exactUnique H
    refine ⟨S,fun f => (hS f).trans ⟨And.right,fun h => ⟨?_,h⟩⟩⟩
    obtain ⟨n,hn,k⟩ := h
    apply (hb f).mpr
    intro z hz
    obtain ⟨x,hx,y,hy,l⟩ := ((seqIff H a n f).mp k).2 z hz
    exact (hu z).mpr ⟨x,(naturalFacts H ho n hn).1 x hx,y,hy,l⟩
  intro n hn
  constructor
  · obtain ⟨P,hP,_⟩ := existsMaps E H n a
    exact exactUnique H _ ⟨P,fun f => (hP f).trans (seqIff H a n f).symm⟩
  intro f hf
  refine ⟨fun m hm => extSet H fun t => (hm.1.1 t).trans (hf.1.1.1 t).symm,?_,?_⟩
  · intro m l _
    obtain ⟨r,hr,u⟩ := existsRestriction E H f m
    exact ⟨r,⟨hr,restrOn H hf.1 l hr,fun i y h => hf.2 i y
      (valSub (fun z k => ((hr z).mp k).1) h)⟩,fun t k => u t k.1⟩
  · intro y hy s hs
    obtain ⟨g,hg,k⟩ := extendGraph H hf.1 hs y
    refine ⟨g,⟨hg,k,?_⟩,fun t ht => extSet H fun z => (ht.1 z).trans (hg z).symm⟩
    rintro i t ⟨z,hz,p⟩
    rcases (hg z).mp hz with h | h
    · exact hf.2 i t ⟨z,h,p⟩
    · obtain ⟨rfl,rfl⟩ := (pairEquality E H i t n y z z p h).mp rfl
      exact hy


variable {k : ℕ} {p : Form (Option (Option (Fin k)))} {v : Fin k → M} {a : M}

private theorem realEval {α : Type} (x y z : α) (s : α → M) :
    @Formula.Realize L M (Core.interpret E) α (Core.eval x y z) s ↔
    graphValue E (s x) (s y) (s z) :=
  (graphFormulas E s x y z).2.1

private theorem realGraph {α : Type} (x y : α) (s : α → M) :
    @Formula.Realize L M (Core.interpret E) α (Core.functionGraph x y) s ↔
    graphOn E (s x) (s y) :=
  (graphFormulas E s x y x).2.2.1

private theorem realRestr {α : Type} (x y z : α) (s : α → M) :
    @Formula.Realize L M (Core.interpret E) α (Core.restriction x y z) s ↔
    isRestriction E (s x) (s y) (s z) := by
  let _ := Core.interpret E
  change Formula.Realize (exactSet (restrictedEntry (some x) (some y) v0) z) s ↔ _
  unfold exactSet
  rw [univClause]
  apply forall_congr'
  intro t
  rw [Formula.realize_iff]
  exact iff_congr Iff.rfl (graphFormulas E (fun i : Option α => i.elim t s)
    (some x) (some y) v0).2.2.2.2.2.2.2.1

private def recFormula (p : Form (Option (Option (Fin k)))) :
    Form (Option (Option (Fin (k+1)))) :=
  functionGraph v0 v1 ⊓ ball v1 (exist (eval v2 v1 v0 ⊓
    exist (restriction v3 v2 v0 ⊓
      ((empty v2 ⊓ Core.eq v1 (some (some (some (some (some 0)))))) ⊔
       ((empty v2).not ⊓ Core.applyReplacement p v0 v1
         (fun j => some (some (some (some (some j.succ))))))))))

private theorem recSpec (p : Form (Option (Option (Fin k)))) (v : Fin k → M) (a d f : M) :
    instanceRel E (recFormula p) (Fin.cons a v) d f ↔ historyRec E p v a d f := by
  let _ := Core.interpret E
  simp only [instanceRel, Core.satisfies, recFormula, historyRec, Core.applyReplacement,
    Core.ball, Core.empty, univClause, existClause, Formula.realize_inf, Formula.realize_imp,
    Formula.realize_sup, Formula.realize_not, Formula.realize_relabel, realGraph, realEval,
    realRestr, memReal, eqReal, Option.elim, voidSet, Fin.cons_zero]
  apply and_congr_right'
  apply forall_congr'
  intro i
  apply imp_congr_right
  intro _
  apply exists_congr
  intro y
  apply and_congr_right'
  apply exists_congr
  intro r
  apply and_congr_right'
  apply or_congr_right'
  intro _
  apply and_congr_right'
  apply iff_of_eq
  congr 1
  funext j
  rcases j with (_ | _ | j)
  · rfl
  · rfl
  · exact Fin.cons_succ _ _ _


private def totalStep (E : M → M → Prop) (o : M) (p : Form (Option (Option (Fin k))))
    (v : Fin k → M) := ∀ i, E i o → ¬ voidSet E i → ∀ r, graphOn E r i →
      ∃! y, instanceRel E p v r y

private theorem compatible (H : modelsZF E) (step : totalStep E o p v)
    {d e f g : M} (td : transSet E d) (ld : incl E d o) (le : incl E d e)
    (hf : historyRec E p v a d f) (hg : historyRec E p v a e g) : incl E f g := by
  let bad := fun x => ∃ y, graphValue E f x y ∧ ¬ graphValue E g x y
  obtain ⟨b,hb⟩ := cut H d bad (k := 2)
    (exist (eval (some (some 0)) v1 v0 ⊓ (eval (some (some 1)) v1 v0).not))
    (fun j => if j = 0 then f else g) (by
      intro x
      let _ := interpret E
      simp only [Core.satisfies, existClause, Formula.realize_inf, realEval, Formula.realize_not]
      exact Iff.rfl)
  have good (i : M) (hi : E i d) (h : ∀ x, E x i → ¬ E x b) : ¬ bad i := by
    obtain ⟨y,hy,r,hr,kf⟩ := hf.2 i hi
    obtain ⟨t,ht,s,hs,kg⟩ := hg.2 i (le i hi)
    have gr := restrOn H hf.1 (td i hi) hr
    have l : incl E r g := by
      intro z hz
      obtain ⟨w,x,hx,u,q⟩ := (hr z).mp hz
      have k : graphValue E g x u := by
        by_contra hn
        exact h x hx ((hb x).mpr ⟨td i hi x hx,u,⟨z,w,q⟩,hn⟩)
      obtain ⟨z',hz',q'⟩ := k
      rwa [(pairExists E H x u).unique q q']
    have rs := (existsRestriction E H g i).unique (restrOfSub H hg.1 gr l) hs
    subst s
    have yt : y = t := by
      rcases kf with ⟨h0,rfl⟩ | ⟨h0,k⟩ <;> rcases kg with ⟨h1,rfl⟩ | ⟨h1,j⟩
      · rfl
      · exact (h1 h0).elim
      · exact (h0 h1).elim
      · exact (step i (ld i hi) h0 r gr).unique k j
    rintro ⟨u,hu,hn⟩
    rw [(hf.1.1.2 i hi).unique hu hy,yt] at hn
    exact hn ht
  have emptyB : voidSet E b := by
    intro x hx
    obtain ⟨i,hi,h⟩ := (foundationSemantics E).mp (H _ (by simp [memZF])) b ⟨x,hx⟩
    exact good i ((hb i).mp hi).1 h ((hb i).mp hi).2
  intro z hz
  obtain ⟨i,hi,y,q⟩ := hf.1.2 z hz
  have k : graphValue E g i y := by
    by_contra hn
    exact emptyB i ((hb i).mpr ⟨hi,y,⟨z,hz,q⟩,hn⟩)
  obtain ⟨w,hw,l⟩ := k
  rwa [(pairExists E H i y).unique q l]

private theorem inheritEntry (H : modelsZF E) {d e f g i : M}
    (hf : historyRec E p v a d f) (hg : graphOn E g e) (l : incl E f g)
    (hi : E i d) (h : incl E i d) :
    ∃ y, graphValue E g i y ∧ ∃ r, isRestriction E g i r ∧
      ((voidSet E i ∧ y = a) ∨ (¬ voidSet E i ∧ instanceRel E p v r y)) := by
  obtain ⟨y,hy,r,hr,k⟩ := hf.2 i hi
  exact ⟨y,valSub l hy,r,restrOfSub H hg (restrOn H hf.1 h hr)
    (fun z hz => l z ((hr z).mp hz).1),k⟩

private theorem extendRec (H : modelsZF E) (ho : leastInductive E o) (step : totalStep E o p v)
    {n s f : M} (hn : E n o) (hs : nextSet E n s) (hf : historyRec E p v a n f) :
    ∃ g, historyRec E p v a s g := by
  have val : ∃ y, (voidSet E n ∧ y = a) ∨ (¬ voidSet E n ∧ instanceRel E p v f y) := by
    by_cases h : voidSet E n
    · exact ⟨a,.inl ⟨h,rfl⟩⟩
    obtain ⟨y,hy,_⟩ := step n hn h f hf.1
    exact ⟨y,.inr ⟨h,hy⟩⟩
  obtain ⟨y,hy⟩ := val
  obtain ⟨g,app,hg⟩ := extendGraph H hf.1 hs y
  have l : incl E f g := fun z h => (app z).mpr (.inl h)
  refine ⟨g,hg,?_⟩
  intro i hi
  rcases (hs i).mp hi with h | rfl
  · exact inheritEntry H hf hg l h ((naturalFacts H ho n hn).2.1 i h)
  · obtain ⟨z,hz,_⟩ := pairExists E H i y
    exact ⟨y,⟨z,(app z).mpr (.inr hz),hz⟩,f,restrOfSub H hg hf.1 l,hy⟩


private theorem recUnique (H : modelsZF E) (step : totalStep E o p v)
    {d f g : M} (td : transSet E d) (l : incl E d o)
    (hf : historyRec E p v a d f) (hg : historyRec E p v a d g) : f = g :=
  extSet H fun z => ⟨compatible H step td l (fun _ h => h) hf hg z,
    compatible H step td l (fun _ h => h) hg hf z⟩

private theorem approximations (H : modelsZF E) (ho : leastInductive E o)
    (step : totalStep E o p v) (a : M) : ∀ n, E n o → ∃! f, historyRec E p v a n f := by
  have ex : ∀ n, E n o → ∃ f, historyRec E p v a n f := by
    refine indBy H ho _ (exist (recFormula p)) (Fin.cons a v) ?_ ?_ ?_
    · intro x
      let _ := interpret E
      unfold satisfies Core.satisfies exist
      rw [existClause]
      exact exists_congr fun f => recSpec p v a x f
    · intro z hz
      refine ⟨z,⟨⟨?_,fun i hi => (hz i hi).elim⟩,fun t ht => (hz t ht).elim⟩,
        fun i hi => (hz i hi).elim⟩
      intro x
      refine ⟨fun h => (hz x h).elim,?_⟩
      rintro ⟨y,t,ht,_⟩
      exact (hz t ht).elim
    · rintro n s hn hs ⟨f,hf⟩
      exact extendRec H ho step hn hs hf
  intro n hn
  obtain ⟨f,hf⟩ := ex n hn
  obtain ⟨l,t,_⟩ := naturalFacts H ho n hn
  exact ⟨f,hf,fun _ h => recUnique H step t l h hf⟩

private theorem unionGraph (H : modelsZF E) (ho : leastInductive E o)
    (step : totalStep E o p v) {A F : M}
    (hA : ∀ f, E f A ↔ ∃ n, E n o ∧ historyRec E p v a n f)
    (hF : ∀ z, E z F ↔ ∃ f, E f A ∧ E z f) :
    historyRec E p v a o F := by
  have sub (f : M) (hf : E f A) : incl E f F :=
    fun z hz => (hF z).mpr ⟨f,hf,hz⟩
  have cover (i : M) (hi : E i o) : ∃ n, E n o ∧ E i n ∧ ∃ f, E f A ∧ historyRec E p v a n f := by
    obtain ⟨n,hn,h⟩ := ho.1.2 i hi
    obtain ⟨f,hf,_⟩ := approximations H ho step a n hn
    exact ⟨n,hn,(h i).mpr (.inr rfl),f,(hA f).mpr ⟨n,hn,hf⟩,hf⟩
  have directed (f g : M) (hf : E f A) (hg : E g A) : incl E f g ∨ incl E g f := by
    obtain ⟨n,hn,u⟩ := (hA f).mp hf
    obtain ⟨m,hm,w⟩ := (hA g).mp hg
    obtain ⟨ln,tn,_⟩ := naturalFacts H ho n hn
    obtain ⟨lm,tm,_⟩ := naturalFacts H ho m hm
    rcases comparable H ho n hn m hm with k | rfl | k
    · exact .inr (compatible H step tm lm (tn m k) w u)
    · exact .inl (compatible H step tn ln (fun _ h => h) u w)
    · exact .inl (compatible H step tn ln (tm n k) u w)
  have single {f i y t : M} (hf : E f A) (hy : graphValue E f i y)
      (ht : graphValue E f i t) : y = t := by
    obtain ⟨n,_,h⟩ := (hA f).mp hf
    exact (h.1.1.2 i ((h.1.1.1 i).mpr ⟨y,hy⟩)).unique hy ht
  have total (i : M) (hi : E i o) : ∃! y, graphValue E F i y := by
    obtain ⟨n,_,k,f,hf,u⟩ := cover i hi
    obtain ⟨y,hy,_⟩ := u.1.1.2 i k
    refine ⟨y,valSub (sub f hf) hy,?_⟩
    rintro t ⟨z,hz,q⟩
    obtain ⟨g,hg,l⟩ := (hF z).mp hz
    have ht : graphValue E g i t := ⟨z,l,q⟩
    rcases directed f g hf hg with h | h
    · exact single hg ht (valSub h hy)
    · exact single hf (valSub h ht) hy
  have gr : graphOn E F o := by
    refine ⟨⟨fun i => ⟨fun h => (total i h).exists,?_⟩,total⟩,?_⟩
    · rintro ⟨y,z,hz,q⟩
      obtain ⟨g,hg,h⟩ := (hF z).mp hz
      obtain ⟨n,hn,u⟩ := (hA g).mp hg
      exact (naturalFacts H ho n hn).1 i ((u.1.1.1 i).mpr ⟨y,z,h,q⟩)
    · intro z hz
      obtain ⟨g,hg,h⟩ := (hF z).mp hz
      obtain ⟨n,hn,u⟩ := (hA g).mp hg
      obtain ⟨i,hi,q⟩ := u.1.2 z h
      exact ⟨i,(naturalFacts H ho n hn).1 i hi,q⟩
  refine ⟨gr,?_⟩
  intro i hi
  obtain ⟨n,hn,k,f,hf,u⟩ := cover i hi
  exact inheritEntry H u gr (sub f hf) k ((naturalFacts H ho n hn).2.1 i k)

theorem omegaRecursion : Specs.JointFoundations.FND02.omegaRecursion_type.{w} := by
  intro M _ E H o ho k p v a step
  have finite := approximations H ho step a
  have total (n : M) (hn : E n o) : ∃! f, instanceRel E (recFormula p) (Fin.cons a v) n f := by
    simp only [recSpec]
    exact finite n hn
  obtain ⟨A,hA,_⟩ := exactImage E H (recFormula p) (Fin.cons a v) o total
  simp only [recSpec] at hA
  obtain ⟨F,hF⟩ := unionSet H A
  have recF := unionGraph H ho step hA hF
  have tr : transSet E o := fun n hn => (naturalFacts H ho n hn).1
  refine ⟨finite,⟨F,recF,fun _ h => recUnique H step tr (fun _ l => l) h recF⟩,
    A,F,hA,hF,recF,?_⟩
  intro n f hn hf
  exact restrOfSub H recF.1 hf.1 fun z hz => (hF z).mpr ⟨f,(hA f).mpr ⟨n,hn,hf⟩,hz⟩

end JointFoundations.FND02

