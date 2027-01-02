import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalBranchCodes
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.BranchLimit
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalStages
open FirstOrder FirstOrder.Language JointFoundations.FND02 JointFoundations.FND02.Core
universe u
namespace PC2D1.FND06.InternalBranchCodes
open InternalIteration BranchLimit
open private realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
variable {M : Type u} [Nonempty M] {E : M → M → Prop} {W : Clock E}

private theorem code (H : modelsZF E) {f : W.I → M} {n} (p : BinaryForm (Fin n))
    (v : Fin n → M) (e : ∀ i y, instanceRel E p v (W.num i) y ↔ y = f i) :
    W.Coded f := by
  have tot (t) (ht : E t W.o) : ∃! y, instanceRel E p v t y := by
    obtain ⟨i,rfl⟩ := W.cover ht
    exact ⟨_,(e i _).mpr rfl,fun _ => (e i _).mp⟩
  obtain ⟨g,hg,h⟩ := (exactGraph E H _ _ _ tot).exists
  exact ⟨g,hg,fun i => (h _ _).mpr ⟨(W.val i).property,(e i _).mpr rfl⟩⟩

private theorem pairReal {α : Type} (x y z : α) (s : α → M) :
    @Formula.Realize L M (Core.interpret E) α (Core.pair x y z) s ↔
      kuratowski E (s x) (s y) (s z) := (graphFormulas E s x y z).1

local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "u4" x:max => some (some (some (some x)))
local notation "u5" x:max => some (some (some (some (some x))))

/-- Decode a single graph of ordered pairs into position and value graphs. -/
private theorem splitTags (H : modelsZF E) {n : W.I → M} (hn : W.Coded n)
    (inj : Function.Injective n) {s : W.I → W.I} {a : W.I → M} {F : M}
    (hg : graphOn E F W.o) (h : ∀ i, Tag E F (W.num i) (n (s i)) (a i)) :
    W.Coded (W.num ∘ s) ∧ W.Coded a := by
  obtain ⟨g,gg,eg⟩ := hn
  have uniq (i : W.I) {x y z} (v : graphValue E F (W.num i) z) (p : kuratowski E x y z) :
      x = n (s i) ∧ y = a i := by
    obtain ⟨w,hw,q⟩ := h i
    exact (pairEquality E H _ _ _ _ _ _ p q).mp ((hg.1.2 _ (W.val i).property).unique v hw)
  let _ := Core.interpret E
  constructor
  · let p : BinaryForm (Fin 3) := Core.exist (Core.exist (Core.exist
      (Core.mem v3 (u5 0) ⊓ Core.eval (u5 1) v3 v2 ⊓
       Core.eval (u5 2) (some v3) v0 ⊓ Core.pair v2 v1 v0)))
    apply code H p ![W.o,g,F]
    intro i y
    have memReal {α : Type} (x z : α) (v : α → M) :
        (Core.mem x z).Realize v ↔ E (v x) (v z) := Iff.rfl
    simp only [instanceRel, Core.satisfies,p,existClause,Formula.realize_inf,realEval,
      pairReal,memReal,Option.elim,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Function.comp_apply,and_assoc]
    constructor
    · rintro ⟨x,b,z,hy,hx,hz,q⟩
      obtain ⟨j,rfl⟩ := W.cover hy
      have eq := (gg.1.2 _ hy).unique (eg j) hx
      exact congrArg W.num (inj (eq.trans (uniq i hz q).1))
    · rintro rfl
      obtain ⟨z,hz,q⟩ := h i
      exact ⟨_,_,_,(W.val (s i)).property,eg _,hz,q⟩
  · let p : BinaryForm (Fin 1) := Core.exist (Core.exist
      (Core.eval (u4 0) v3 v0 ⊓ Core.pair v1 v2 v0))
    apply code H p ![F]
    intro i y
    simp only [instanceRel,Core.satisfies,p,existClause,Formula.realize_inf,realEval,
      pairReal,Option.elim,Matrix.cons_val_zero]
    constructor
    · rintro ⟨x,z,hz,q⟩
      exact (uniq i hz q).2
    · rintro rfl
      obtain ⟨z,hz,q⟩ := h i
      exact ⟨_,_,hz,q⟩

private theorem composeCode (H : modelsZF E) {n : W.I → M} (hn : W.Coded n)
    {s : W.I → W.I} (hs : W.Coded (W.num ∘ s)) : W.Coded (n ∘ s) := by
  obtain ⟨g,gg,eg⟩ := hn
  obtain ⟨f,gf,ef⟩ := hs
  let p : BinaryForm (Fin 2) := Core.exist
    (Core.eval (some (some (some 0))) v2 v0 ⊓ Core.eval (some (some (some 1))) v0 v1)
  apply code H p ![f,g]
  intro i y
  let _ := Core.interpret E
  simp only [instanceRel,Core.satisfies,p,existClause,Formula.realize_inf,realEval,
    Option.elim,Matrix.cons_val_zero,Matrix.cons_val_one,Function.comp_apply]
  refine ⟨?_,fun e => e.symm ▸ ⟨_,ef i,eg (s i)⟩⟩
  rintro ⟨z,hz,b⟩
  have eq : z = W.num (s i) := (gf.1.2 _ (W.val i).property).unique hz (ef i)
  subst z
  exact (gg.1.2 _ (W.val (s i)).property).unique b (eg _)

private theorem joinTags (H : modelsZF E) {x y : W.I → M} (hx : W.Coded x) (hy : W.Coded y) :
    ∃ F, graphOn E F W.o ∧ ∀ i, Tag E F (W.num i) (x i) (y i) := by
  obtain ⟨f,gf,ef⟩ := hx
  obtain ⟨g,gg,eg⟩ := hy
  choose z hz using fun i => (pairExists E H (x i) (y i)).exists
  let p : BinaryForm (Fin 2) := Core.exist (Core.exist
    (Core.eval (u4 0) v3 v1 ⊓ Core.eval (u4 1) v3 v0 ⊓ Core.pair v1 v0 v2))
  suffices W.Coded z by
    obtain ⟨F,hF,e⟩ := this
    exact ⟨F,hF,fun i => ⟨_,e i,hz i⟩⟩
  apply code H p ![f,g]
  intro i w
  let _ := Core.interpret E
  simp only [instanceRel,Core.satisfies,p,existClause,Formula.realize_inf,realEval,pairReal,
    Option.elim,Matrix.cons_val_zero,Matrix.cons_val_one,and_assoc]
  constructor
  · rintro ⟨a,b,ha,hb,q⟩
    rw [(gf.1.2 _ (W.val i).property).unique ha (ef i),
        (gg.1.2 _ (W.val i).property).unique hb (eg i)] at q
    exact (pairExists E H _ _).unique q (hz i)
  · rintro rfl
    exact ⟨_,_,ef i,eg i,hz i⟩

private theorem tagUnique (H : modelsZF E) {F o i a b x y : M}
    (g : graphOn E F o) (h : Tag E F i a b) (k : Tag E F i x y) :
    E i o ∧ a = x ∧ b = y := by
  obtain ⟨z,hz,p⟩ := h
  obtain ⟨w,hw,q⟩ := k
  have hi := (g.1.1 i).mpr ⟨_,hz⟩
  exact ⟨hi,(pairEquality E H _ _ _ _ _ _ p q).mp ((g.1.2 _ hi).unique hz hw)⟩

structure Enumeration (t B : M) (W : Clock E) (n : W.I → M) (C : BranchLimit.Branch W) : Prop where
  coded : W.Coded n
  order : ∀ i j, i < j ↔ E (n i) (n j)
  range : ∀ x, E x B ↔ ∃ i, n i = x
  domain : ∀ i x, x ∈ C.S i ↔ Domain E W.o t (n i) x
  maps : ∀ {i j} (h : i ≤ j) (x : C.M i) y,
    Map E W.o t (n i) (n j) x.val y ↔ y = (C.j h x).val

namespace Enumeration
variable {t B : M} {n : W.I → M} {C : BranchLimit.Branch W} (P : Enumeration t B W n C)
include P

theorem injective : Function.Injective n := by
  intro i j e
  apply le_antisymm <;> apply le_of_not_gt
  · intro h
    exact lt_irrefl i ((P.order i i).mpr (by simpa only [e] using (P.order j i).mp h))
  · intro h
    exact lt_irrefl j ((P.order j j).mpr (by simpa only [e] using (P.order i j).mp h))

theorem common (R : M → M → Prop) (i j) (x : C.M i) (y : C.M j) :
    C.later (fun _ a b => R a.val b.val) ⟨i,x⟩ ⟨j,y⟩ ↔
    Common E W.o t B (n i) (n j) x.val y.val R := by
  constructor
  · rintro ⟨k,h,g,r⟩
    exact ⟨_,_,_,(P.range _).mpr ⟨k,rfl⟩,(P.maps h x _).mpr rfl,(P.maps g y _).mpr rfl,r⟩
  · rintro ⟨l,a,b,hl,ha,hb,r⟩
    obtain ⟨k,rfl⟩ := (P.range _).mp hl
    have le (i) (h : Le E (n i) (n k)) : i ≤ k :=
      h.elim (fun e => ((P.order _ _).mpr e).le) (fun e => (P.injective e).le)
    have h := le i ha.1.2.2.1
    have g := le j hb.1.2.2.1
    rw [(P.maps h x _).mp ha,(P.maps g y _).mp hb] at r
    exact ⟨k,h,g,r⟩

theorem tests (i j) (x : C.M i) (y : C.M j) :
    (C.ι i x = C.ι j y ↔ Common E W.o t B (n i) (n j) x.val y.val Eq) ∧
    (C.edge (C.ι i x) (C.ι j y) ↔ Common E W.o t B (n i) (n j) x.val y.val E) := by
  refine ⟨(C.tag_eq ⟨i,x⟩ ⟨j,y⟩).trans (Iff.trans ?_ (P.common Eq i j x y)),
    (C.edge_tag ⟨i,x⟩ ⟨j,y⟩).trans (P.common E i j x y)⟩
  constructor
  · rintro ⟨k,h,g,e⟩
    exact ⟨k,h,g,congrArg Subtype.val e⟩
  · rintro ⟨k,h,g,e⟩
    exact ⟨k,h,g,Subtype.ext e⟩

theorem bad (H : modelsZF E) : Bad E W.o t B ↔ C.Bad := by
  constructor
  · rintro ⟨F,g,v,d⟩
    have rep (i : W.I) : ∃ j, ∃ x : C.M j, Tag E F (W.num i) (n j) x.val := by
      obtain ⟨k,a,h,hk,ha⟩ := v _ (W.val i).property
      obtain ⟨j,rfl⟩ := (P.range _).mp hk
      exact ⟨j,⟨a,(P.domain _ _).mpr ha⟩,h⟩
    choose s x h using rep
    obtain ⟨hs,hx⟩ := splitTags H P.coded P.injective (s := s)
      (a := fun i => (x i).val) g h
    refine ⟨s,x,hs,hx,fun i j e => (P.tests _ _ _ _).2.mpr ?_⟩
    obtain ⟨l,a,b,hl,ha,hb,r⟩ := d _ _ _ _ _ _ e (h i) (h j)
    exact ⟨l,b,a,hl,hb,ha,r⟩
  · rintro ⟨s,x,hs,hx,d⟩
    obtain ⟨F,g,h⟩ := joinTags H (composeCode H P.coded hs) hx
    refine ⟨F,g,?_,?_⟩
    · intro k hk
      obtain ⟨i,rfl⟩ := W.cover hk
      exact ⟨_,_,h i,(P.range _).mpr ⟨s i,rfl⟩,(P.domain _ _).mp (x i).property⟩
    intro k l a b y z e u v
    obtain ⟨i,rfl⟩ := W.cover (tagUnique H g u u).1
    obtain ⟨j,rfl⟩ := W.cover (tagUnique H g v v).1
    obtain ⟨_,rfl,rfl⟩ := tagUnique H g (h i) u
    obtain ⟨_,rfl,rfl⟩ := tagUnique H g (h j) v
    obtain ⟨m,c,f,hm,hc,hf,r⟩ := (P.tests _ _ _ _).2.mp (d i j e)
    exact ⟨m,f,c,hm,hf,hc,r⟩

theorem presents (H : modelsZF E) (Z : ∀ i, modelsZF (C.E i)) :
    Presents E W.o t B W n C :=
  ⟨rfl,P.coded,P.order,P.range,P.domain,P.maps,P.tests,P.bad H,branchDescent H C Z⟩

end Enumeration

private theorem ordinalUp (H : modelsZF E) (C : BranchLimit.Branch W) (i)
    (a : C.M i) (h : isOrdSet (C.E i) a) : isOrdSet E a.val := by
  let lift (x) (hx : E x a.val) : C.M i := ⟨x,C.trans i _ a.property _ hx⟩
  refine ⟨?_,?_,fun x hx => h.2.2.1 (lift x hx) hx,?_,?_⟩
  · intro x hx y hy
    exact h.1 (lift x hx) hx ⟨y,C.trans i _ (lift x hx).property _ hy⟩ hy
  · intro b _ ne
    obtain ⟨x,hx,mn⟩ := (foundationSemantics E).mp (H _ ((memZF _).mpr (by simp))) b ne
    exact ⟨x,hx,fun y hy e => mn y e hy⟩
  · intro x hx y hy
    exact (h.2.2.2.1 (lift x hx) hx (lift y hy) hy).imp_left (congrArg Subtype.val)
  · intro x hx y hy z hz
    exact h.2.2.2.2 (lift x hx) hx (lift y hy) hy (lift z hz) hz

private theorem lookup {f : M} {a : W.I → M} (g : graphOn E f W.o)
    (v : ∀ i, graphValue E f (W.num i) (a i)) {k y} (e : graphValue E f k y) :
    ∃ i, W.num i = k ∧ a i = y := by
  obtain ⟨i,rfl⟩ := W.cover ((g.1.1 k).mpr ⟨_,e⟩)
  exact ⟨i,rfl,(g.1.2 _ (W.val i).property).unique (v i) e⟩

theorem Enumeration.toLabels {t B : M} {n : W.I → M} {C : BranchLimit.Branch W}
    (P : Enumeration t B W n C) (H : modelsZF E) (ub : Unbounded E W.o B)
    (L : C.Labels) : Labels E W.o t B := by
  obtain ⟨m,mono,a,cof,hm,⟨A,gA,vA⟩,ord,d⟩ := L
  obtain ⟨f,gf,vf⟩ := composeCode H P.coded hm
  refine ⟨f,A,⟨gf,?_⟩,?_,gA,?_,?_,?_⟩
  · intro k x e
    obtain ⟨i,rfl,rfl⟩ := lookup gf vf e
    exact (P.range _).mpr ⟨_,rfl⟩
  · intro k l x y h u v
    obtain ⟨i,rfl,rfl⟩ := lookup gf vf u
    obtain ⟨j,rfl,rfl⟩ := lookup gf vf v
    exact (P.order _ _).mp (mono ((W.lt i j).mpr h))
  · intro k hk
    obtain ⟨x,hx,e⟩ := ub k hk
    obtain ⟨j,rfl⟩ := (P.range _).mp hx
    obtain ⟨i,h⟩ := cof j
    refine ⟨_,_,vf i,?_⟩
    rcases h.eq_or_lt with rfl|lt
    · exact e
    · have sub := (P.domain (m i) _).mp (a i).property
      exact ((omegaOrder E H W.o W.omega).2 _ sub.1.1).1 _ ((P.order _ _).mp lt) _ e
  · intro k x y u v
    obtain ⟨i,rfl,rfl⟩ := lookup gf vf u
    rw [(gA.1.2 _ (W.val i).property).unique v (vA i)]
    exact ⟨(P.domain _ _).mp (a i).property,ordinalUp H C _ _ (ord i)⟩
  · intro k l x y b c e u v s r
    obtain ⟨i,rfl,rfl⟩ := lookup gf vf u
    obtain ⟨j,rfl,rfl⟩ := lookup gf vf v
    rw [(gA.1.2 _ (W.val i).property).unique s (vA i),
        (gA.1.2 _ (W.val j).property).unique r (vA j)]
    have h := (mono ((W.lt i j).mpr ((e _).mpr (.inr rfl)))).le
    exact ⟨_,(P.maps h (a i) _).mpr rfl,d i j e h⟩

theorem badOfLabels (H : modelsZF E) {o t B : M} (ho : Omega.leastInductive E o)
    (S : InternalStages.Result E o t o)
    (L : Labels E o t B) : Bad E o t B := by
  obtain ⟨W,rfl⟩ := clockExists E H o ho
  obtain ⟨f,a,⟨gf,hf⟩,_,ga,_,dom,d⟩ := L
  choose x ex using fun i => (gf.1.1 _).mp (W.val i).property
  choose y ey using fun i => (ga.1.1 _).mp (W.val i).property
  obtain ⟨F,g,h⟩ := joinTags H (W := W) (x := x) (y := y) ⟨f,gf,ex⟩ ⟨a,ga,ey⟩
  refine ⟨F,g,?_,?_⟩
  · intro k hk
    obtain ⟨i,rfl⟩ := W.cover hk
    exact ⟨_,_,h i,hf _ _ (ex i),(dom _ _ _ (ex i) (ey i)).1⟩
  intro k l b c u v e s r
  obtain ⟨i,rfl⟩ := W.cover (tagUnique H g s s).1
  obtain ⟨j,rfl⟩ := W.cover (tagUnique H g r r).1
  obtain ⟨_,rfl,rfl⟩ := tagUnique H g (h i) s
  obtain ⟨_,rfl,rfl⟩ := tagUnique H g (h j) r
  obtain ⟨z,hz,lt⟩ := d _ _ _ _ _ _ e (ex i) (ex j) (ey i) (ey j)
  refine ⟨_,_,_,hf _ _ (ex j),hz,?_,lt⟩
  have hd := (dom _ _ _ (ex j) (ey j)).1
  exact ((S.evaluated _ hd.1).identity _ (.inr rfl) _ _).mpr ⟨hd,rfl⟩

open private memReal extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private liftCode from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.BranchLimit

private def eligible {α : Type} (o g A i j : α) : Form α :=
  Core.mem j o ⊓ Core.mem i j ⊓ Core.exist (Core.eval (some g) (some j) v0 ⊓ Core.mem v0 (some A))

private def Eligible (E : M → M → Prop) (o g A i j : M) :=
  E j o ∧ E i j ∧ ∃ x, graphValue E g j x ∧ E x A

private theorem eligibleReal {α : Type} (o g A i j : α) (v : α → M) :
    @Formula.Realize L M (Core.interpret E) α (eligible o g A i j) v ↔
    Eligible E (v o) (v g) (v A) (v i) (v j) := by
  let _ := Core.interpret E
  simp only [eligible,Eligible,Formula.realize_inf,existClause,realEval,memReal,Option.elim,and_assoc]

private theorem forward (H : modelsZF E) {n : W.I → M} (hn : W.Coded n) (A : M)
    (cof : ∀ i, ∃ j, i < j ∧ E (n j) A) :
    ∃ m : W.I → W.I, W.Coded (W.num ∘ m) ∧ ∀ i, i < m i ∧ E (n (m i)) A := by
  obtain ⟨g,gg,eg⟩ := hn
  have step (i : W.I) : ∃ j, Eligible E W.o g A (W.num i) (W.num j) ∧
      ∀ z, Eligible E W.o g A (W.num i) z → ¬ E z (W.num j) := by
    let p : Form (Option (Fin 4)) := eligible (some 0) (some 1) (some 2) (some 3) v0
    obtain ⟨D,hD,_⟩ := exactSubset E H p ![W.o,g,A,W.num i] W.o
    have spec (z) : E z D ↔ Eligible E W.o g A (W.num i) z := by
      rw [hD]
      have r : Core.satisfies E p (fun j => j.elim z ![W.o,g,A,W.num i]) ↔
          Eligible E W.o g A (W.num i) z :=
        eligibleReal (some (0 : Fin 4)) (some 1) (some 2) (some 3) none _
      exact ⟨fun h => r.mp h.2,fun h => ⟨h.1,r.mpr h⟩⟩
    obtain ⟨j,hj,e⟩ := cof i
    obtain ⟨y,hy,hmin⟩ := (foundationSemantics E).mp (H _ ((memZF _).mpr (by simp))) D
      ⟨_,(spec _).mpr ⟨(W.val j).property,(W.lt _ _).mp hj,_,eg j,e⟩⟩
    obtain ⟨k,rfl⟩ := W.cover ((spec _).mp hy).1
    exact ⟨k,(spec _).mp hy,fun z hz l => hmin z l ((spec _).mpr hz)⟩
  choose m hm minm using step
  refine ⟨m,?_,?_⟩
  · let p : BinaryForm (Fin 3) :=
      eligible (some (some 0)) (some (some 1)) (some (some 2)) v1 v0 ⊓
      Core.univ ((eligible (some (some (some 0))) (some (some (some 1)))
        (some (some (some 2))) v2 v0).imp (∼ (Core.mem v0 v1)))
    apply code H p ![W.o,g,A]
    intro i y
    let _ := Core.interpret E
    simp only [instanceRel,Core.satisfies,p,Formula.realize_inf,univClause,Formula.realize_imp,
      Formula.realize_not,eligibleReal,memReal,Option.elim,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Function.comp_apply]
    constructor
    · rintro ⟨hy,hmin⟩
      obtain ⟨j,rfl⟩ := W.cover hy.1
      exact congrArg W.num (le_antisymm
        (le_of_not_gt fun l => hmin _ (hm i) ((W.lt _ _).mp l))
        (le_of_not_gt fun l => minm i _ hy ((W.lt _ _).mp l)))
    · rintro rfl
      exact ⟨hm i,minm i⟩
  · intro i
    obtain ⟨h,e,x,v,r⟩ := hm i
    rw [(gg.1.2 _ h).unique v (eg _)] at r
    exact ⟨(W.lt _ _).mpr e,r⟩

omit [Nonempty M] in
theorem badMono {o t A B : M} (sub : setIncl E A B) : Bad E o t A → Bad E o t B := by
  rintro ⟨F,g,h,d⟩
  refine ⟨F,g,?_,?_⟩
  · intro k hk
    obtain ⟨i,a,u,v,w⟩ := h k hk
    exact ⟨_,_,u,sub _ v,w⟩
  · intro k l i j a b e u v
    obtain ⟨m,x,y,r,p,q,s⟩ := d k l i j a b e u v
    exact ⟨_,_,_,sub _ r,p,q,s⟩

theorem Enumeration.reindex {t A B : M} {n : W.I → M} {C : BranchLimit.Branch W}
    (P : Enumeration t B W n C) (H : modelsZF E) (sub : setIncl E A B)
    (ub : Unbounded E W.o A) : Bad E W.o t A ↔ Bad E W.o t B := by
  refine ⟨badMono sub,fun h => ?_⟩
  have cof (i) : ∃ j, i < j ∧ E (n j) A := by
    obtain ⟨x⟩ := C.ne i
    obtain ⟨y,hy,l⟩ := ub _ ((P.domain i _).mp x.property).1.1
    obtain ⟨j,rfl⟩ := (P.range _).mp (sub _ hy)
    exact ⟨j,(P.order _ _).mpr l,hy⟩
  obtain ⟨m,hm,em⟩ := forward H P.coded A cof
  obtain ⟨s,x,hs,hx,d⟩ := (P.bad H).mp h
  let r := m ∘ s
  have hr : W.Coded (W.num ∘ r) := composeCode H hm hs
  let y (i) : C.M (r i) := C.j (em (s i)).1.le (x i)
  have hy : W.Coded (fun i => (y i).val) :=
    liftCode H C.maps C.params hs hr hx (fun i => C.mapDef (em (s i)).1.le (x i))
  obtain ⟨F,g,v⟩ := joinTags H (composeCode H P.coded hr) hy
  refine ⟨F,g,?_,?_⟩
  · intro k hk
    obtain ⟨i,rfl⟩ := W.cover hk
    exact ⟨_,_,v i,(em (s i)).2,(P.domain _ _).mp (y i).property⟩
  intro k l a b c f e u w
  obtain ⟨i,rfl⟩ := W.cover (tagUnique H g u u).1
  obtain ⟨j,rfl⟩ := W.cover (tagUnique H g w w).1
  obtain ⟨_,rfl,rfl⟩ := tagUnique H g (v i) u
  obtain ⟨_,rfl,rfl⟩ := tagUnique H g (v j) w
  have edge : C.edge (C.ι (r j) (y j)) (C.ι (r i) (y i)) := by
    unfold y r
    simp only [Function.comp_apply,C.move]
    exact d i j e
  obtain ⟨z,hj,hi,rel⟩ := (C.edge_tag ⟨_,y j⟩ ⟨_,y i⟩).mp edge
  have le := (em z).1.le
  refine ⟨_,_,_,(em z).2,(P.maps (hi.trans le) (y i) _).mpr rfl,
    (P.maps (hj.trans le) (y j) _).mpr rfl,?_⟩
  have mov := (C.mem_j le _ _).mpr rel
  rw [C.comp hj le (y j),C.comp hi le (y i)] at mov
  exact mov

def Positions (E : M → M → Prop) (o t g : M) :=
  ∃ (k : ℕ) (v : Fin k → M) (p : BinaryForm (Fin k))
    (q : BinaryForm (Option (Option (Fin k)))),
    (∀ i a x, graphValue E g i a → (instanceRel E p v i x ↔ Domain E o t a x)) ∧
    ∀ i j a b x y, graphValue E g i a → graphValue E g j b →
      (Core.satisfies E q (fun l => l.elim y fun h => h.elim x fun c =>
        c.elim j fun d => d.elim i v) ↔ Map E o t a b x y)

theorem buildBranch {t B g : M} {n : W.I → M}
    (S : InternalStages.Result E W.o t W.o) (hb : Cofinal E W.o t B)
    (gg : graphOn E g W.o) (eg : ∀ i, graphValue E g (W.num i) (n i))
    (ord : ∀ i j, i < j ↔ E (n i) (n j)) (ran : ∀ x, E x B ↔ ∃ i, n i = x)
    (pos : Positions E W.o t g) :
    ∃ C : BranchLimit.Branch W, Enumeration t B W n C ∧ ∀ i, modelsZF (C.E i) := by
  have mem (i) := (ran _).mpr ⟨i,rfl⟩
  have anc {i j : W.I} (h : i ≤ j) : Ancestor E W.o t (n i) (n j) := by
    rcases hb.2.2.2.1 _ _ (mem i) (mem j) with e|e
    · exact e
    rcases e.2.2.1 with l|l
    · exact False.elim ((ord j i).mpr l |>.not_ge <| h)
    rw [l] at e
    rwa [l]
  have node (i) := (anc (le_refl i)).1
  let D (i) : Set M := Domain E W.o t (n i)
  have ne (i) : Nonempty (D i) := by
    obtain ⟨x,hx⟩ := (S.models _ (node i)).1
    exact ⟨⟨x,hx⟩⟩
  have maps {i j : W.I} (h : i ≤ j) :
      ∃ f : D i → D j, (∀ x y, Map E W.o t (n i) (n j) x.val y.val ↔ f x = y) ∧
        @SetTheory.elementary _ _ (ne i) (ne j) (fun x y => E x.val y.val)
          (fun x y => E x.val y.val) f := by
    obtain ⟨_,_,f,p,q⟩ := S.elementary _ _ (anc h)
    exact ⟨f,p,q⟩
  let J {i j} (h : i ≤ j) := (maps h).choose
  have eqn {i j} (h : i ≤ j) (x : D i) (y : M) :
      Map E W.o t (n i) (n j) x.val y ↔ y = (J h x).val := by
    have m := ((maps h).choose_spec.1 x (J h x)).mpr rfl
    exact ⟨fun r => ((S.evaluated _ (node j)).total _ _ (.inr rfl) (anc h) _ x.property).unique r m,
      fun e => e.symm ▸ m⟩
  obtain ⟨k,v,p,q,hp,hq⟩ := pos
  let C : BranchLimit.Branch W := {
    S := D
    ne := ne
    trans := fun i => (S.evaluated _ (node i)).trans _ (.inr rfl)
    j := J
    refl := by
      intro i x
      apply Subtype.ext
      exact ((eqn le_rfl x x.val).mp (((S.evaluated _ (node i)).identity _ (.inr rfl)
        _ _).mpr ⟨x.property,rfl⟩)).symm
    comp := by
      intro i j l h r x
      apply Subtype.ext
      apply (eqn (h.trans r) x _).mp
      exact ((S.evaluated _ (node l)).compose _ _ _ (.inr rfl) (anc h) (anc r) _ _).mpr
        ⟨_,(eqn h x _).mpr rfl,(eqn r (J h x) _).mpr rfl⟩
    elem := fun h => (maps h).choose_spec.2
    n := k
    params := v
    dom := p
    maps := q
    domain := fun i y => hp _ _ y (eg i)
    mapDef := fun {i j} h x y => (hq _ _ _ _ _ _ (eg i) (eg j)).trans (eqn h x y) }
  refine ⟨C,⟨⟨g,gg,eg⟩,ord,ran,fun _ _ => Iff.rfl,eqn⟩,?_⟩
  intro i σ h
  exact (S.models _ (node i)).2.2 σ (.inr h)

private theorem membershipGraph (H : modelsZF E) (B : M) :
    ∃ r, ∀ x y, E x B → E y B → (graphValue E r x y ↔ E x y) := by
  obtain ⟨P,hP,_⟩ := existsProduct E H B B
  let p : Form (Option (Fin 0)) := Core.exist (Core.exist
    (Core.pair v1 v0 v2 ⊓ Core.mem v1 v0))
  obtain ⟨r,hr,_⟩ := exactSubset E H p Fin.elim0 P
  have spec (w) : E w r ↔ E w P ∧ ∃ x y, kuratowski E x y w ∧ E x y := by
    refine (hr w).trans (and_congr_right fun _ => ?_)
    change Core.satisfies E p (fun i => i.elim w Fin.elim0) ↔ _
    let _ := Core.interpret E
    simp only [Core.satisfies,p,existClause,Formula.realize_inf,pairReal,memReal,Option.elim]
  refine ⟨r,fun x y hx hy => ⟨?_,?_⟩⟩
  · rintro ⟨w,hw,q⟩
    obtain ⟨_,a,b,u,e⟩ := (spec w).mp hw
    obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ q u).mp rfl
    exact e
  · intro e
    obtain ⟨w,q,_⟩ := pairExists E H x y
    exact ⟨w,(spec _).mpr ⟨(hP w).mpr ⟨_,hx,_,hy,q⟩,_,_,q,e⟩,q⟩

/-- The order type of an unbounded subset of internal ω is ω. -/
theorem enumerate (H : modelsZF E) {B : M} (sub : setIncl E B W.o) (ub : Unbounded E W.o B) :
    ∃ n : W.I → M, W.Coded n ∧ (∀ i j, i < j ↔ E (n i) (n j)) ∧
      ∀ x, E x B ↔ ∃ i, n i = x := by
  have O := omegaOrder E H W.o W.omega
  have oo : isOrdSet E W.o := ordOfTransitiveMembers H O.1 (fun i hi => (O.2 i hi).1)
  have found := (foundationSemantics E).mp (H _ ((memZF _).mpr (by simp)))
  obtain ⟨r,hr⟩ := membershipGraph H B
  have wf : Core.Recursion.minimalProperty E B r := by
    intro b hb ne
    obtain ⟨x,hx,mn⟩ := found b ne
    exact ⟨x,hx,fun y hy l => mn y ((hr y x (hb _ hy) (hb _ hx)).mp l) hy⟩
  obtain ⟨D,f,od,⟨_,_,dom,fn,ran,inj,rel⟩,_⟩ := ordinalOrderType E H B r wf
    (fun x h e => (O.2 x (sub _ h)).2.1 ((hr _ _ h h).mp e))
    (fun x h y k => by
      rw [hr x y h k,hr y x k h]
      exact oo.2.2.2.1 x (sub _ h) y (sub _ k))
    (fun x h y k z l a b => (hr x z h l).mpr
      ((O.2 z (sub _ l)).1 y ((hr y z k l).mp b) x ((hr x y h k).mp a)))
  have cmp {x y a b} (u : graphValue E f x a) (v : graphValue E f y b) :
      E x y ↔ E a b := (hr x y (dom _ _ u) (dom _ _ v)).symm.trans (rel x y a b u v)
  have eq : D = W.o := by
    rcases (ordinalComparison E H D W.o od oo).1 with d|e|d
    · exfalso
      obtain ⟨z,hz,_⟩ := W.omega.1.1
      obtain ⟨x,hx,_⟩ := ub z hz
      obtain ⟨a,ha,_⟩ := fn x hx
      rcases (O.2 D d).2.2.1 with v|⟨j,hj,s⟩
      · exact v a ((ran a).mpr ⟨_,ha⟩)
      obtain ⟨y,hy⟩ := (ran j).mp ((s j).mpr (.inr rfl))
      obtain ⟨w,hw,e⟩ := ub y (sub _ (dom _ _ hy))
      obtain ⟨b,hb,_⟩ := fn w hw
      have l := (cmp hy hb).mp e
      rcases (s b).mp ((ran b).mpr ⟨_,hb⟩) with k|rfl
      · exact (O.2 j hj).2.1 ((O.2 j hj).1 b k j l)
      · exact (O.2 _ hj).2.1 l
    · exact e
    · exfalso
      let p : Form (Option (Fin 1)) :=
        Core.exist (Core.eval (some (some 0)) v1 v0 ⊓ Core.mem v1 v0)
      obtain ⟨A,hA,_⟩ := exactSubset E H p ![f] B
      have spec (x) : E x A ↔ E x B ∧ ∃ a, graphValue E f x a ∧ E x a := by
        refine (hA x).trans (and_congr_right fun _ => ?_)
        change Core.satisfies E p (fun i => i.elim x ![f]) ↔ _
        let _ := Core.interpret E
        simp only [Core.satisfies,p,existClause,Formula.realize_inf,realEval,memReal,
          Option.elim,Matrix.cons_val_zero]
      obtain ⟨x,hx⟩ := (ran _).mp d
      have h := dom _ _ hx
      obtain ⟨y,hy,mn⟩ := found A ⟨x,(spec _).mpr ⟨h,_,hx,sub _ h⟩⟩
      obtain ⟨_,a,v,k⟩ := (spec _).mp hy
      obtain ⟨z,hz⟩ := (ran _).mp (od.1 a ((ran _).mpr ⟨_,v⟩) _ k)
      have l := (cmp hz v).mpr k
      exact mn z l ((spec z).mpr ⟨dom _ _ hz,_,hz,l⟩)
  subst D
  choose n hn using fun i => (ran _).mp (W.val i).property
  refine ⟨n,?_,fun i j => (W.lt _ _).trans (cmp (hn i) (hn j)).symm,?_⟩
  · let p : BinaryForm (Fin 1) := Core.eval (some (some 0)) v0 v1
    apply code H p ![f]
    intro i x
    let _ := Core.interpret E
    simp only [instanceRel,Core.satisfies,p,realEval,Option.elim,Matrix.cons_val_zero]
    exact ⟨fun h => inj _ _ _ h (hn i),fun e => e.symm ▸ hn i⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨a,ha,_⟩ := fn x hx
      obtain ⟨i,rfl⟩ := W.cover ((ran _).mpr ⟨_,ha⟩)
      exact ⟨i,inj _ _ _ (hn i) ha⟩
    · rintro ⟨i,rfl⟩
      exact dom _ _ (hn i)


open private eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

namespace Syntax
local notation "up2" x:max => (some (some x))
local notation "up3" x:max => (some (up2 x))
local notation "up4" x:max => (some (up3 x))
local notation "up5" x:max => (some (up4 x))
local notation "up6" x:max => (some (up5 x))
local notation "up7" x:max => (some (up6 x))
local notation "up8" x:max => (some (up7 x))
/- Formula witnesses for the fixed definitions. The assignments use the
innermost variable for the most recently bound set. -/
set_option linter.unusedSectionVars false

private theorem ordReal {α : Type} (x : α) (v : α → M) :
    @Formula.Realize L M (Core.interpret E) α (Core.ordinal x) v ↔ isOrdSet E (v x) :=
  (ordinalRealize E v x).2.1


private def fmZero {α : Type} (x : α) : Form α :=
  (Core.univ ((Core.mem none (some x))).not)

private theorem fmZeroReal {α : Type} (x : α) (env : α → M) :
    @Formula.Realize L M (Core.interpret E) α (fmZero x) env ↔
      Zero E (env x) := by
  let _ := Core.interpret E
  unfold InternalIteration.Zero
  simp only [fmZero, univClause, Formula.realize_not, Option.elim, memReal]

private def fmNext {α : Type} (x y : α) : Form α :=
  (Core.univ ((Core.mem none (some y)).iff ((Core.mem none (some x)) ⊔ (Core.eq none (some x)))))

private theorem fmNextReal {α : Type} (x y : α) (env : α → M) :
    @Formula.Realize L M (Core.interpret E) α (fmNext x y) env ↔
      Next E (env x) (env y) := by
  let _ := Core.interpret E
  unfold Next
  simp only [fmNext, univClause, Formula.realize_iff, Formula.realize_sup, Option.elim, memReal,
    eqReal]

private def fmNode {α : Type} (o t j : α) : Form α :=
  ((Core.mem j o) ⊓ ((fmZero j) ⊔ (Core.exist (Core.exist ((fmNext v1 (up2 j)) ⊓ (Core.eval (up2 t) v1 none))))))

private theorem fmNodeReal {α : Type} (o t j : α) (env : α → M) :
    @Formula.Realize L M (Core.interpret E) α (fmNode o t j) env ↔
      Node E (env o) (env t) (env j) := by
  let _ := Core.interpret E
  unfold Node
  simp only [fmNode, existClause, Formula.realize_inf, Formula.realize_sup, Option.elim, memReal,
    fmZeroReal, fmNextReal, realEval]

private def fmLe {α : Type} (x y : α) : Form α :=
  ((Core.mem x y) ⊔ (Core.eq x y))

private theorem fmLeReal {α : Type} (x y : α) (env : α → M) :
    @Formula.Realize L M (Core.interpret E) α (fmLe x y) env ↔
      Le E (env x) (env y) := by
  let _ := Core.interpret E
  unfold Le
  simp only [fmLe, Formula.realize_sup, memReal, eqReal]

private def fmPad {α : Type} (t i : α) : Form α :=
  (Core.exist ((Core.eval (some t) (some i) none) ⊓ (fmZero none)))

private theorem fmPadReal {α : Type} (t i : α) (env : α → M) :
    @Formula.Realize L M (Core.interpret E) α (fmPad t i) env ↔
      Pad E (env t) (env i) := by
  let _ := Core.interpret E
  unfold Pad
  simp only [fmPad, existClause, Formula.realize_inf, Option.elim, realEval, fmZeroReal]

private def fmActive {α : Type} (t i b k r g : α) : Form α :=
  (Core.exist (Core.exist (Core.exist ((Core.eval (up3 t) (up3 i) v2) ⊓ ((Core.pair (up3 b) v1 v2) ⊓
    ((Core.pair (up3 k) none v1) ⊓ (Core.pair (up3 r) (up3 g) none)))))))

private theorem fmActiveReal {α : Type} (t i b k r g : α) (env : α → M) :
    @Formula.Realize L M (Core.interpret E) α (fmActive t i b k r g) env ↔
      Active E (env t) (env i) (env b) (env k) (env r) (env g) := by
  let _ := Core.interpret E
  unfold Active
  simp only [fmActive, existClause, Formula.realize_inf, Option.elim, realEval, pairReal]

private def fmParent {α : Type} (t i b : α) : Form α :=
  (((fmPad t i) ⊓ (Core.eq b i)) ⊔ (Core.exist (Core.exist (Core.exist (fmActive (up3 t) (up3 i) (up3 b)
    v2 v1 none)))))

private theorem fmParentReal {α : Type} (t i b : α) (env : α → M) :
    @Formula.Realize L M (Core.interpret E) α (fmParent t i b) env ↔
      Parent E (env t) (env i) (env b) := by
  let _ := Core.interpret E
  unfold Parent
  simp only [fmParent, existClause, Formula.realize_inf, Formula.realize_sup, Option.elim, fmPadReal,
    eqReal, fmActiveReal]

private def fmLink {α : Type} (t b j : α) : Form α :=
  (Core.exist ((fmNext none (some j)) ⊓ (fmParent (some t) none (some b))))

private theorem fmLinkReal {α : Type} (t b j : α) (env : α → M) :
    @Formula.Realize L M (Core.interpret E) α (fmLink t b j) env ↔
      Link E (env t) (env b) (env j) := by
  let _ := Core.interpret E
  unfold Link
  simp only [fmLink, existClause, Formula.realize_inf, Option.elim, fmNextReal, fmParentReal]

private def fmAncestor {α : Type} (o t i j : α) : Form α :=
  ((fmNode o t i) ⊓ ((fmNode o t j) ⊓ ((fmLe i j) ⊓ (Core.univ ((Core.mem (some j) none).imp ((Core.univ
    (Core.univ ((Core.mem none v2).imp ((fmLe none (up3 j)).imp ((fmLink (up3 t) v1 none).imp (Core.mem
    v1 v2)))))).imp (Core.mem (some i) none)))))))

private theorem fmAncestorReal {α : Type} (o t i j : α) (env : α → M) :
    @Formula.Realize L M (Core.interpret E) α (fmAncestor o t i j) env ↔
      Ancestor E (env o) (env t) (env i) (env j) := by
  let _ := Core.interpret E
  unfold Ancestor
  simp only [fmAncestor, univClause, Formula.realize_imp, Formula.realize_inf, Option.elim, fmNodeReal,
    fmLeReal, memReal, fmLinkReal]

private def fmsetIncl {α : Type} (a b : α) : Form α :=
  (Core.univ ((Core.mem none (some a)).imp (Core.mem none (some b))))

private theorem fmsetInclReal {α : Type} (a b : α) (env : α → M) :
    @Formula.Realize L M (Core.interpret E) α (fmsetIncl a b) env ↔
      setIncl E (env a) (env b) := by
  let _ := Core.interpret E
  unfold setIncl
  simp only [fmsetIncl, univClause, Formula.realize_imp, Option.elim, memReal]

private def fmBound {α : Type} (v : α) : Form α :=
  (Core.exist (Core.exist (Core.exist ((Core.ordinal v2) ⊓ (((fmZero v2)).not ⊓ ((Core.univ ((Core.mem
    none v3).imp (Core.exist ((Core.mem none (up4 none)) ⊓ (Core.mem v1 none))))) ⊓ ((fmNext v2 v1) ⊓
    ((Core.functionGraph none v1) ⊓ ((Core.eval none v2 (up3 v)) ⊓ (Core.univ (Core.univ ((Core.eval v2
    v1 none).imp (Core.univ ((Core.mem none v1).iff (Core.exist (Core.exist ((Core.mem v1 (up4 none)) ⊓
    ((Core.eval (up5 none) v1 none) ⊓ (fmsetIncl v2 none)))))))))))))))))))

private theorem fmBoundReal {α : Type} (v : α) (env : α → M) :
    @Formula.Realize L M (Core.interpret E) α (fmBound v) env ↔
      Bound E (env v) := by
  let _ := Core.interpret E
  unfold Bound
  simp only [fmBound, existClause, univClause, Formula.realize_imp, Formula.realize_iff,
    Formula.realize_not, Formula.realize_inf, Option.elim, ordReal, fmZeroReal, memReal,
    fmNextReal, realGraph, realEval, fmsetInclReal]

private def fmPair {α : Type} (p x y z : α) : Form α :=
  (Core.exist ((Core.pair (some x) (some y) none) ⊓ (Core.eval (some p) none (some z))))

private theorem fmPairReal {α : Type} (p x y z : α) (env : α → M) :
    @Formula.Realize L M (Core.interpret E) α (fmPair p x y z) env ↔
      Pair E (env p) (env x) (env y) (env z) := by
  let _ := Core.interpret E
  unfold Pair
  simp only [fmPair, existClause, Formula.realize_inf, Option.elim, pairReal, realEval]

private def fmMaximum {α : Type} (x y z : α) : Form α :=
  (((Core.eq z x) ⊓ ((Core.eq y x) ⊔ (Core.mem y x))) ⊔ ((Core.eq z y) ⊓ (Core.mem x y)))

private theorem fmMaximumReal {α : Type} (x y z : α) (env : α → M) :
    @Formula.Realize L M (Core.interpret E) α (fmMaximum x y z) env ↔
      PreExtender.Maximum E (env x) (env y) (env z) := by
  let _ := Core.interpret E
  unfold PreExtender.Maximum
  simp only [fmMaximum, Formula.realize_inf, Formula.realize_sup, eqReal, memReal]

private def fmPairBefore {α : Type} (x y a b : α) : Form α :=
  (Core.exist (Core.exist ((fmMaximum (up2 x) (up2 y) v1) ⊓ ((fmMaximum (up2 a) (up2 b) none) ⊓
    ((Core.mem v1 none) ⊔ ((Core.eq v1 none) ⊓ ((Core.mem (up2 x) (up2 a)) ⊔ ((Core.eq (up2 x) (up2 a)) ⊓
    (Core.mem (up2 y) (up2 b))))))))))

private theorem fmPairBeforeReal {α : Type} (x y a b : α) (env : α → M) :
    @Formula.Realize L M (Core.interpret E) α (fmPairBefore x y a b) env ↔
      PreExtender.PairBefore E (env x) (env y) (env a) (env b) := by
  let _ := Core.interpret E
  unfold PreExtender.PairBefore
  simp only [fmPairBefore, existClause, Formula.realize_inf, Formula.realize_sup, Option.elim,
    fmMaximumReal, memReal, eqReal]

private def fmCoding {α : Type} (p a : α) : Form α :=
  ((Core.ordinal a) ⊓ ((Core.univ (Core.univ ((Core.mem v1 (up2 a)).imp ((Core.mem none (up2 a)).imp
    (Core.exist ((fmPair (up3 p) v2 v1 none) ⊓ (Core.univ ((fmPair (up4 p) v3 v2 none).imp (Core.eq none
    v1))))))))) ⊓ ((Core.univ ((Core.mem none (some a)).imp (Core.exist (Core.exist ((Core.mem v1 (up3
    a)) ⊓ ((Core.mem none (up3 a)) ⊓ (fmPair (up3 p) v1 none v2))))))) ⊓ ((Core.univ (Core.univ
    (Core.univ ((Core.mem v2 (up3 a)).imp ((Core.mem v1 (up3 a)).imp ((fmPair (up3 p) v2 v1 none).imp
    (Core.mem none (up3 a)))))))) ⊓ (Core.univ (Core.univ (Core.univ (Core.univ (Core.univ (Core.univ
    ((Core.mem (up5 none) (up6 a)).imp ((Core.mem (up4 none) (up6 a)).imp ((Core.mem v2 (up6 a)).imp
    ((Core.mem v1 (up6 a)).imp ((fmPair (up6 p) (up5 none) (up4 none) v3).imp ((fmPair (up6 p) v2 v1
    none).imp (((Core.eq v3 none).iff ((Core.eq (up5 none) v2) ⊓ (Core.eq (up4 none) v1))) ⊓ ((Core.mem
    v3 none).iff (fmPairBefore (up5 none) (up4 none) v2 v1)))))))))))))))))))

private theorem fmCodingReal {α : Type} (p a : α) (env : α → M) :
    @Formula.Realize L M (Core.interpret E) α (fmCoding p a) env ↔
      Coding E (env p) (env a) := by
  let _ := Core.interpret E
  unfold Coding
  simp only [fmCoding, ExistsUnique, existClause, univClause, Formula.realize_imp, Formula.realize_iff,
    Formula.realize_inf, Option.elim, ordReal, memReal, fmPairReal, eqReal,
    fmPairBeforeReal]

private def fmRep {α : Type} (P k r f a : α) : Form α :=
  ((Core.mem f P) ⊓ ((Core.functionGraph f k) ⊓ (Core.mem a r)))

private theorem fmRepReal {α : Type} (P k r f a : α) (env : α → M) :
    @Formula.Realize L M (Core.interpret E) α (fmRep P k r f a) env ↔
      Rep E (env P) (env k) (env r) (env f) (env a) := by
  let _ := Core.interpret E
  unfold Rep
  simp only [fmRep, Formula.realize_inf, memReal, realGraph]

private def fmName {α : Type} (C f a x : α) : Form α :=
  (Core.exist ((Core.pair (some f) (some a) none) ⊓ (Core.eval (some C) none (some x))))

private theorem fmNameReal {α : Type} (C f a x : α) (env : α → M) :
    @Formula.Realize L M (Core.interpret E) α (fmName C f a x) env ↔
      Name E (env C) (env f) (env a) (env x) := by
  let _ := Core.interpret E
  unfold Name
  simp only [fmName, existClause, Formula.realize_inf, Option.elim, pairReal, realEval]

private def fmAtomEq {α : Type} (p k g f a h b : α) : Form α :=
  (Core.exist (Core.exist (Core.exist ((Core.eval (up3 g) v2 v1) ⊓ ((fmPair (up3 p) (up3 a) (up3 b) none)
    ⊓ ((Core.mem none v1) ⊓ (Core.univ (Core.univ (Core.univ ((Core.mem v2 (up6 k)).imp ((Core.mem v1
    (up6 k)).imp ((fmPair (up6 p) v2 v1 none).imp ((Core.mem none (up5 none)).iff (Core.exist (Core.exist
    ((Core.eval (up8 f) (up4 none) v1) ⊓ ((Core.eval (up8 h) v3 none) ⊓ (Core.eq v1
    none))))))))))))))))))

private theorem fmAtomEqReal {α : Type} (p k g f a h b : α) (env : α → M) :
    @Formula.Realize L M (Core.interpret E) α (fmAtomEq p k g f a h b) env ↔
      Atom E (env p) (env k) (env g) Eq (env f) (env a) (env h) (env b) := by
  let _ := Core.interpret E
  unfold Atom Binary
  simp only [fmAtomEq, existClause, univClause, Formula.realize_imp, Formula.realize_iff,
    Formula.realize_inf, Option.elim, realEval, fmPairReal, memReal, eqReal]

private def fmAtomMem {α : Type} (p k g f a h b : α) : Form α :=
  (Core.exist (Core.exist (Core.exist ((Core.eval (up3 g) v2 v1) ⊓ ((fmPair (up3 p) (up3 a) (up3 b) none)
    ⊓ ((Core.mem none v1) ⊓ (Core.univ (Core.univ (Core.univ ((Core.mem v2 (up6 k)).imp ((Core.mem v1
    (up6 k)).imp ((fmPair (up6 p) v2 v1 none).imp ((Core.mem none (up5 none)).iff (Core.exist (Core.exist
    ((Core.eval (up8 f) (up4 none) v1) ⊓ ((Core.eval (up8 h) v3 none) ⊓ (Core.mem v1
    none))))))))))))))))))

private theorem fmAtomMemReal {α : Type} (p k g f a h b : α) (env : α → M) :
    @Formula.Realize L M (Core.interpret E) α (fmAtomMem p k g f a h b) env ↔
      Atom E (env p) (env k) (env g) E (env f) (env a) (env h) (env b) := by
  let _ := Core.interpret E
  unfold Atom Binary
  simp only [fmAtomMem, existClause, univClause, Formula.realize_imp, Formula.realize_iff,
    Formula.realize_inf, Option.elim, realEval, fmPairReal, memReal]

private def fmCollapse {α : Type} (P k r g C : α) : Form α :=
  (Core.exist (Core.exist ((fmCoding v1 (up2 k)) ⊓ ((fmCoding v1 (up2 r)) ⊓ ((Core.univ ((Core.mem none
    v1).iff (Core.exist (Core.exist ((fmRep (up5 P) (up5 k) (up5 r) v1 none) ⊓ (Core.pair v1 none
    v2)))))) ⊓ ((Core.functionGraph (up2 C) none) ⊓ (Core.univ (Core.univ (Core.univ ((fmName (up5 C) v2
    v1 none).imp ((Core.univ (Core.univ (Core.univ ((fmName (up8 C) v2 v1 none).imp (((Core.eq v3
    none).iff (fmAtomEq (up7 none) (up8 k) (up8 g) (up5 none) (up4 none) v2 v1)) ⊓ ((Core.mem v3
    none).iff (fmAtomMem (up7 none) (up8 k) (up8 g) (up5 none) (up4 none) v2 v1))))))) ⊓ (Core.univ
    ((Core.mem none v1).imp (Core.exist (Core.exist (fmName (up8 C) v1 none v2))))))))))))))))

private theorem fmCollapseReal {α : Type} (P k r g C : α) (env : α → M) :
    @Formula.Realize L M (Core.interpret E) α (fmCollapse P k r g C) env ↔
      Collapse E (env P) (env k) (env r) (env g) (env C) := by
  let _ := Core.interpret E
  unfold Collapse
  simp only [fmCollapse, existClause, univClause, Formula.realize_imp,
    Formula.realize_iff, Formula.realize_inf, Option.elim, fmCodingReal, memReal,
    fmRepReal, pairReal, realGraph, fmNameReal, eqReal, fmAtomEqReal, fmAtomMemReal]

private def fmStep {α : Type} (t v D i T C : α) : Form α :=
  (((fmPad t i) ⊓ ((Core.eval D i T) ⊓ (fmZero C))) ⊔ (Core.exist (Core.exist (Core.exist (Core.exist
    (Core.exist ((fmActive (up5 t) (up5 i) (up4 none) v3 v2 v1) ⊓ ((fmLe (up4 none) (up5 i)) ⊓ ((Core.mem
    v3 (up5 v)) ⊓ ((Core.mem v2 (up5 v)) ⊓ ((Core.mem v1 (up5 v)) ⊓ ((Core.eval (up5 D) (up4 none) none)
    ⊓ ((fmCollapse none v3 v2 v1 (up5 C)) ⊓ (Core.univ ((Core.mem none (up6 T)).iff ((Core.mem none (up6
    v)) ⊓ (Core.exist (Core.exist (fmName (up8 C) v1 none v2)))))))))))))))))))

private theorem fmStepReal {α : Type} (t v D i T C : α) (env : α → M) :
    @Formula.Realize L M (Core.interpret E) α (fmStep t v D i T C) env ↔
      Step E (env t) (env v) (env D) (env i) (env T) (env C) := by
  let _ := Core.interpret E
  unfold Step
  simp only [fmStep, existClause, univClause, Formula.realize_iff, Formula.realize_inf,
    Formula.realize_sup, Option.elim, fmPadReal, realEval, fmZeroReal, fmActiveReal,
    fmLeReal, memReal, fmCollapseReal, fmNameReal]

private def fmCalculation {α : Type} (t j v D U : α) : Form α :=
  ((fmBound v) ⊓ ((Core.exist ((fmNext (some j) none) ⊓ (Core.functionGraph (some D) none))) ⊓
    ((Core.functionGraph U j) ⊓ ((Core.univ ((fmZero none).imp (Core.eval (some D) none (some v)))) ⊓
    (Core.univ ((Core.mem none (some j)).imp (Core.exist (Core.exist (Core.exist ((fmNext v3 v2) ⊓
    ((Core.eval (up4 D) v2 v1) ⊓ ((Core.eval (up4 U) v3 none) ⊓ (fmStep (up4 t) (up4 v) (up4 D) v3 v1
    none)))))))))))))

private theorem fmCalculationReal {α : Type} (t j v D U : α) (env : α → M) :
    @Formula.Realize L M (Core.interpret E) α (fmCalculation t j v D U) env ↔
      Calculation E (env t) (env j) (env v) (env D) (env U) := by
  let _ := Core.interpret E
  unfold Calculation
  simp only [fmCalculation, existClause, univClause, Formula.realize_imp, Formula.realize_inf,
    Option.elim, fmBoundReal, fmNextReal, realGraph, fmZeroReal, realEval, memReal,
    fmStepReal]

private def fmDomain {α : Type} (o t j x : α) : Form α :=
  ((fmNode o t j) ⊓ (Core.exist (Core.exist (Core.exist (Core.exist ((fmCalculation (up4 t) (up4 j) v3 v2
    v1) ⊓ ((Core.eval v2 (up4 j) none) ⊓ (Core.mem (up4 x) none))))))))

private theorem fmDomainReal {α : Type} (o t j x : α) (env : α → M) :
    @Formula.Realize L M (Core.interpret E) α (fmDomain o t j x) env ↔
      Domain E (env o) (env t) (env j) (env x) := by
  let _ := Core.interpret E
  unfold Domain
  simp only [fmDomain, existClause, Formula.realize_inf, Option.elim, fmNodeReal, fmCalculationReal,
    realEval, memReal]

private def fmQuotientName {α : Type} (o t i f a x : α) : Form α :=
  (Core.exist (Core.exist (Core.exist (Core.exist (Core.exist ((fmNext (up5 i) (up4 none)) ⊓ ((fmNode
    (up5 o) (up5 t) (up4 none)) ⊓ ((fmCalculation (up5 t) (up4 none) v3 v2 v1) ⊓ ((Core.eval v1 (up5 i)
    none) ⊓ (fmName none (up5 f) (up5 a) (up5 x)))))))))))

private theorem fmQuotientNameReal {α : Type} (o t i f a x : α) (env : α → M) :
    @Formula.Realize L M (Core.interpret E) α (fmQuotientName o t i f a x) env ↔
      QuotientName E (env o) (env t) (env i) (env f) (env a) (env x) := by
  let _ := Core.interpret E
  unfold QuotientName
  simp only [fmQuotientName, existClause, Formula.realize_inf, Option.elim, fmNextReal, fmNodeReal,
    fmCalculationReal, realEval, fmNameReal]

private def fmEdge {α : Type} (o t b n x y : α) : Form α :=
  (Core.exist ((fmNext none (some n)) ⊓ (((fmPad (some t) none) ⊓ ((Core.eq (some b) none) ⊓ (Core.eq
    (some x) (some y)))) ⊔ (Core.exist (Core.exist (Core.exist (Core.exist ((fmActive (up5 t) (up4 none)
    (up5 b) v3 v2 v1) ⊓ ((Core.functionGraph none v3) ⊓ ((Core.univ ((Core.mem none (up4 none)).imp
    (Core.eval v1 none (up6 x)))) ⊓ (fmQuotientName (up5 o) (up5 t) (up4 none) none v3 (up5 y))))))))))))

private theorem fmEdgeReal {α : Type} (o t b n x y : α) (env : α → M) :
    @Formula.Realize L M (Core.interpret E) α (fmEdge o t b n x y) env ↔
      Edge E (env o) (env t) (env b) (env n) (env x) (env y) := by
  let _ := Core.interpret E
  unfold Edge
  simp only [fmEdge, existClause, univClause, Formula.realize_imp, Formula.realize_inf,
    Formula.realize_sup, Option.elim, fmNextReal, fmPadReal, eqReal, fmActiveReal,
    realGraph, memReal, realEval, fmQuotientNameReal]

private def fmMap {α : Type} (o t i j x y : α) : Form α :=
  ((fmAncestor o t i j) ⊓ (Core.exist (Core.exist ((Core.univ ((Core.mem none v2).iff ((fmAncestor (up3
    o) (up3 t) (up3 i) none) ⊓ (fmAncestor (up3 o) (up3 t) none (up3 j))))) ⊓ ((Core.functionGraph none
    v1) ⊓ ((Core.eval none (up2 i) (up2 x)) ⊓ ((Core.eval none (up2 j) (up2 y)) ⊓ ((Core.univ (Core.univ
    ((Core.eval v2 v1 none).imp (fmDomain (up4 o) (up4 t) v1 none)))) ⊓ (Core.univ (Core.univ (Core.univ
    (Core.univ ((fmLink (up6 t) v3 v2).imp ((Core.eval (up4 none) v3 v1).imp ((Core.eval (up4 none) v2
    none).imp (fmEdge (up6 o) (up6 t) v3 v2 v1 none))))))))))))))))

private theorem fmMapReal {α : Type} (o t i j x y : α) (env : α → M) :
    @Formula.Realize L M (Core.interpret E) α (fmMap o t i j x y) env ↔
      Map E (env o) (env t) (env i) (env j) (env x) (env y) := by
  let _ := Core.interpret E
  unfold Map
  simp only [fmMap, existClause, univClause, Formula.realize_imp, Formula.realize_iff,
    Formula.realize_inf, Option.elim, fmAncestorReal, memReal, realGraph, realEval,
    fmDomainReal, fmLinkReal, fmEdgeReal]

local notation "u3" x:max => some (some (some x))
local notation "u6" x:max => some (some (some (some (some (some x)))))

theorem positions {o t g : M} (gg : graphOn E g o) : Positions E o t g := by
  let p : BinaryForm (Fin 3) := Core.exist
    (Core.eval (u3 2) v2 v0 ⊓ fmDomain (u3 0) (u3 1) v0 v1)
  let q : BinaryForm (Option (Option (Fin 3))) := Core.exist (Core.exist
    (Core.eval (u6 2) (some (some v3)) v1 ⊓ Core.eval (u6 2) (some v3) v0 ⊓
      fmMap (u6 0) (u6 1) v1 v0 v3 v2))
  have unique {i x y} (h : graphValue E g i x) (k : graphValue E g i y) : x = y :=
    (gg.1.2 i ((gg.1.1 i).mpr ⟨_,h⟩)).unique h k
  let _ := Core.interpret E
  refine ⟨3,![o,t,g],p,q,?_,?_⟩
  · intro i a x e
    simp only [instanceRel,Core.satisfies,p,existClause,Formula.realize_inf,realEval,
      fmDomainReal,Option.elim,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
    refine ⟨?_,fun h => ⟨a,e,h⟩⟩
    rintro ⟨b,h,v⟩
    rwa [unique e h]
  · intro i j a b x y e f
    simp only [Core.satisfies,q,existClause,Formula.realize_inf,realEval,fmMapReal,
      Option.elim,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,and_assoc]
    refine ⟨?_,fun h => ⟨a,b,e,f,h⟩⟩
    rintro ⟨c,d,h,k,v⟩
    rwa [unique e h,unique f k]
end Syntax

theorem branch_conditional (stages : InternalStages.Expected.stages.{u}) : Expected.branch.{u} := by
  intro V _ r Z o ho t ht B hb
  have H : modelsZF r := fun σ h => Z σ (.inr h)
  obtain ⟨W,rfl⟩ := clockExists r H o ho
  have S := stages r Z _ ho t W.o (.inr rfl) ht
  obtain ⟨n,⟨g,gg,eg⟩,ord,ran⟩ := enumerate (W := W) H hb.1 hb.2.2.1
  obtain ⟨C,P,models⟩ := buildBranch S hb gg eg ord ran (Syntax.positions gg)
  have pres := P.presents H models
  exact ⟨⟨W,n,C,pres⟩,⟨fun h => P.toLabels H hb.2.2.1 (pres.labels.mp (pres.bad.mp h)),
    badOfLabels H ho S⟩,fun _ sub ub => P.reindex H sub ub⟩

open Syntax
open private closeNext voidEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

namespace Tree
variable {o t : M} (H : modelsZF E) (T : OmegaTree E o t)
include H T

theorem node {x} (hx : E x o) : Node E o t x := by
  refine ⟨hx,?_⟩
  rcases (omegaOrder E H o T.1 |>.2 x hx).2.2.1 with h|⟨i,hi,s⟩
  · exact .inl h
  obtain ⟨a,ha⟩ := (T.2.1.1.1 i).mp hi
  exact .inr ⟨i,a,s,ha⟩

theorem refl {x} (hx : E x o) : Ancestor E o t x x :=
  ⟨node H T hx,node H T hx,.inr rfl,fun _ e _ => e⟩

theorem transLe {x y z} (hz : E z o) (a : Le E x y) (b : Le E y z) : Le E x z := by
  rcases b with b|rfl
  · rcases a with a|rfl
    · exact .inl (((omegaOrder E H o T.1).2 z hz).1 y b x a)
    · exact .inl b
  exact a

theorem trans {i j k} (a : Ancestor E o t i j) (b : Ancestor E o t j k) :
    Ancestor E o t i k := by
  refine ⟨a.1,b.2.1,transLe H T b.2.1.1 a.2.2.1 b.2.2.1,?_⟩
  intro A h closed
  exact a.2.2.2 A (b.2.2.2 A h closed)
    (fun u v hv e => closed u v hv (transLe H T b.2.1.1 e b.2.2.1))

omit H [Nonempty M] in
theorem exclusive {i b k r g} (hi : E i o) (p : Pad E t i) (a : Active E t i b k r g) : False := by
  obtain ⟨z,hz,v⟩ := p
  obtain ⟨x,y,w,hx,⟨s,_,u,_,e⟩,_⟩ := a
  have : z = x := (T.2.1.1.2 i hi).unique hz hx
  subst z
  exact v s ((e s).mpr (.inl rfl))

theorem parent {i} (hi : E i o) :
    ∃ b, Le E b i ∧ Parent E t i b ∧ ∀ c, Parent E t i c → c = b := by
  rcases T.2.2 i hi with p|⟨b,k,r,g,h,l,_⟩
  · refine ⟨i,.inr rfl,.inl ⟨p,rfl⟩,?_⟩
    rintro c (⟨_,e⟩|⟨k,r,g,a⟩)
    · exact e
    exact (exclusive T hi p a).elim
  refine ⟨b,l,.inr ⟨k,r,g,h⟩,?_⟩
  rintro c (⟨p,_⟩|⟨k',r',g',a⟩)
  · exact (exclusive T hi p h).elim
  obtain ⟨x,y,z,hx,p,_⟩ := h
  obtain ⟨x',y',z',hx',p',_⟩ := a
  exact ((pairEquality E H _ _ _ _ _ _ p' p).mp ((T.2.1.1.2 i hi).unique hx' hx)).1

theorem predecessor {j} (hj : E j o) (nz : ¬ InternalIteration.Zero E j) :
    ∃ b, E b j ∧ Link E t b j ∧ ∀ c, Link E t c j → c = b := by
  have O := omegaOrder E H o T.1
  obtain ⟨i,hi,s⟩ := ((O.2 _ hj).2.2.1).resolve_left nz
  obtain ⟨b,l,p,u⟩ := parent H T hi
  refine ⟨b,(s b).mpr l,⟨i,s,p⟩,?_⟩
  rintro c ⟨x,e,v⟩
  have eq : x = i := by
    rcases (s x).mp ((e x).mpr (.inr rfl)) with a|a
    · rcases (e i).mp ((s i).mpr (.inr rfl)) with d|d
      · exact ((O.2 i hi).2.1 ((O.2 i hi).1 x a i d)).elim
      · exact d.symm
    exact a
  subst x
  exact u _ v

theorem linkLt {j b} (hj : E j o) (h : Link E t b j) : E b j := by
  have nz : ¬ InternalIteration.Zero E j := fun z => z _ ((h.choose_spec.1 h.choose).mpr (.inr rfl))
  obtain ⟨c,hc,_,u⟩ := predecessor H T hj nz
  rwa [u b h]

theorem linkAnc {j b} (hj : E j o) (h : Link E t b j) : Ancestor E o t b j := by
  have l := linkLt H T hj h
  exact ⟨node H T ((omegaOrder E H o T.1).1 j hj b l),node H T hj,.inl l,
    fun _ hj' c => c b j hj' (.inr rfl) h⟩

theorem before {j b i} (h : Link E t b j) (a : Ancestor E o t i j) (ne : i ≠ j) :
    Ancestor E o t i b := by
  have hj := a.2.1.1
  have O := omegaOrder E H o T.1
  have l := linkLt H T hj h
  have hb := O.1 _ hj _ l
  have nz : ¬ InternalIteration.Zero E j := fun z => z _ l
  obtain ⟨c,_,_,u⟩ := predecessor H T hj nz
  have keep (A) (e : E b A) (cl : ∀ x y, E y A → Le E y b → Link E t x y → E x A) :
      Le E i b ∧ E i A := by
    let p : Form (Option (Fin 3)) :=
      Core.eq v0 (some 0) ⊔ (fmLe v0 (some 1) ⊓ Core.mem v0 (some 2))
    obtain ⟨D,g,_⟩ := exactSubset E H p ![j,b,A] o
    have spec (x) : E x D ↔ E x o ∧ (x = j ∨ Le E x b ∧ E x A) := by
      refine (g x).trans (and_congr_right fun _ => ?_)
      change Core.satisfies E p (fun i => i.elim x ![j,b,A]) ↔ _
      let _ := Core.interpret E
      simp only [Core.satisfies,p,Formula.realize_sup,Formula.realize_inf,eqReal,
        fmLeReal,memReal,Option.elim,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
      rfl
    have d : E i D := by
      apply a.2.2.2 D ((spec _).mpr ⟨hj,.inl rfl⟩)
      intro x y hy _ r
      obtain ⟨yo,f⟩ := (spec y).mp hy
      have xy := linkLt H T yo r
      refine (spec x).mpr ⟨O.1 _ yo _ xy,.inr ?_⟩
      rcases f with rfl|⟨yb,yA⟩
      · rw [show x = b from (u x r).trans (u b h).symm]
        exact ⟨.inr rfl,e⟩
      exact ⟨transLe H T hb (.inl xy) yb,cl _ _ yA yb r⟩
    exact ((spec i).mp d).2.resolve_left ne
  refine ⟨a.1,node H T hb,(keep o hb ?_).1,fun A e cl => (keep A e cl).2⟩
  exact fun x y hy _ r => O.1 _ hy _ (linkLt H T hy r)

omit T in
private theorem least (o : M) (P : M → Prop) {k} (p : Form (Option (Fin k))) (v : Fin k → M)
    (spec : ∀ x, Core.satisfies E p (fun i => i.elim x v) ↔ P x)
    (ne : ∃ x, E x o ∧ P x) : ∃ x, E x o ∧ P x ∧ ∀ y, E y x → E y o → ¬ P y := by
  obtain ⟨D,g,_⟩ := exactSubset E H p v o
  obtain ⟨z,hz,h⟩ := ne
  obtain ⟨x,hx,m⟩ := (foundationSemantics E).mp (H _ ((memZF _).mpr (by simp))) D
    ⟨z,(g z).mpr ⟨hz,(spec _).mpr h⟩⟩
  obtain ⟨e,f⟩ := (g x).mp hx
  exact ⟨x,e,(spec _).mp f,fun y l r a => m y l ((g y).mpr ⟨r,(spec _).mpr a⟩)⟩

theorem root {a} (ha : E a o) : ∃ z, InternalIteration.Zero E z ∧ Ancestor E o t z a := by
  let p : Form (Option (Fin 3)) := fmAncestor (some 0) (some 1) v0 (some 2)
  have spec (x) : Core.satisfies E p (fun i => i.elim x ![o,t,a]) ↔ Ancestor E o t x a :=
    fmAncestorReal _ _ _ _ _
  obtain ⟨z,hz,u,m⟩ := least H o _ p _ spec ⟨a,ha,refl H T ha⟩
  refine ⟨z,?_,u⟩
  by_contra nz
  obtain ⟨b,l,h,_⟩ := predecessor H T hz nz
  have v := linkAnc H T hz h
  exact m _ l v.1.1 (trans H T v u)

theorem chain {i j k} (a : Ancestor E o t i k) (b : Ancestor E o t j k) :
    Ancestor E o t i j ∨ Ancestor E o t j i := by
  let p : Form (Option (Fin 4)) := fmAncestor (some 0) (some 1) (some 2) v0 ⊓
    fmAncestor (some 0) (some 1) (some 3) v0
  have spec (x) : Core.satisfies E p (fun l => l.elim x ![o,t,i,j]) ↔
      Ancestor E o t i x ∧ Ancestor E o t j x := by
    let _ := Core.interpret E
    simp only [Core.satisfies,p,Formula.realize_inf,fmAncestorReal,Option.elim]
    rfl
  obtain ⟨x,hx,⟨u,v⟩,m⟩ := least H o _ p _ spec ⟨k,a.2.1.1,a,b⟩
  by_cases e : i = x
  · subst x
    exact .inr v
  by_cases f : j = x
  · subst x
    exact .inl u
  have nz : ¬ InternalIteration.Zero E x := fun h => h _ (u.2.2.1.resolve_right e)
  obtain ⟨c,l,w,_⟩ := predecessor H T hx nz
  exact (m _ l (linkAnc H T hx w).1.1 ⟨before H T w u e,before H T w v f⟩).elim

def Tail (E : M → M → Prop) (o t a : M) := ∀ i, E i o → Le E a i → Pad E t i

theorem padMap (S : InternalStages.Result E o t o) {i j x} (_hi : E i o)
    (p : Tail E o t i) (hj : E j o) (l : Le E i j) (d : Domain E o t i x) :
    Map E o t i j x x := by
  let q : Form (Option (Fin 4)) :=
    fmLe (some 2) v0 ⊓ (fmMap (some 0) (some 1) (some 2) v0 (some 3) (some 3)).not
  have spec (z) : Core.satisfies E q (fun r => r.elim z ![o,t,i,x]) ↔
      Le E i z ∧ ¬ Map E o t i z x x := by
    let _ := Core.interpret E
    simp only [Core.satisfies,q,Formula.realize_inf,Formula.realize_not,fmLeReal,fmMapReal,Option.elim]
    rfl
  by_contra fail
  obtain ⟨z,hz,⟨iz,bad⟩,m⟩ := least H o _ q _ spec ⟨j,hj,l,fail⟩
  have V := S.evaluated _ (node H T hz)
  rcases iz with e|rfl
  · obtain ⟨k,hk,s⟩ := (((omegaOrder E H o T.1).2 _ hz).2.2.1).resolve_left (fun v => v _ e)
    have ik : Le E i k := (s i).mp e
    have u : Map E o t i k x x := by
      by_contra b
      exact m _ ((s k).mpr (.inr rfl)) hk ⟨ik,b⟩
    obtain ⟨ext,_,idk⟩ := S.pads k z hk s (p k hk ik)
    have dx := u.2.choose_spec.choose_spec
    exact bad ((V.compose i k z (.inr rfl) u.1 ext.2.1 x x).mpr
      ⟨x,u,(idk x x).mpr ⟨dx.2.2.2.2.1 _ _ dx.2.2.2.1,rfl⟩⟩)
  · exact bad ((V.identity _ (.inr rfl) _ _).mpr ⟨d,rfl⟩)

theorem padAnc (S : InternalStages.Result E o t o) {i j} (hi : E i o)
    (p : Tail E o t i) (hj : E j o) (l : Le E i j) : Ancestor E o t i j := by
  obtain ⟨x,d⟩ := (S.models _ (node H T hi)).1
  exact (padMap H T S hi p hj l d).1

theorem tailSets (S : InternalStages.Result E o t o) {a} (ha : E a o) (p : Tail E o t a) :
    ∃ B A, (∀ i, E i B ↔ Ancestor E o t i a ∨ (E i o ∧ Le E a i)) ∧
      Cofinal E o t B ∧ setIncl E A B ∧ Unbounded E o A ∧
      ∀ i, E i A ↔ E i o ∧ Le E a i := by
  let q : Form (Option (Fin 3)) :=
    fmAncestor (some 0) (some 1) v0 (some 2) ⊔ fmLe (some 2) v0
  obtain ⟨B,hB,_⟩ := exactSubset E H q ![o,t,a] o
  obtain ⟨A,hA,_⟩ := exactSubset E H (fmLe (some (0 : Fin 1)) none) ![a] o
  have ea (i) : E i A ↔ E i o ∧ Le E a i :=
    (hA i).trans (and_congr_right fun _ => fmLeReal _ _ _)
  have eb (i) : E i B ↔ Ancestor E o t i a ∨ (E i o ∧ Le E a i) := by
    have e : Core.satisfies E q (fun r => r.elim i ![o,t,a]) ↔
        Ancestor E o t i a ∨ Le E a i := by
      let _ := Core.interpret E
      simp only [Core.satisfies,q,Formula.realize_sup,fmLeReal,fmAncestorReal,Option.elim]
      rfl
    refine (hB i).trans ⟨fun h => (e.mp h.2).imp_right (fun l => ⟨h.1,l⟩),?_⟩
    rintro (h|⟨h,l⟩)
    · exact ⟨h.1.1,e.mpr (.inl h)⟩
    exact ⟨h,e.mpr (.inr l)⟩
  have sub : setIncl E A B := fun i h => (eb i).mpr (.inr ((ea i).mp h))
  have O := omegaOrder E H o T.1
  have ub : Unbounded E o A := by
    intro i hi
    rcases (O.2 a ha).2.2.2.1 i hi with l|l|l
    · exact ⟨a,(ea _).mpr ⟨ha,.inr rfl⟩,l⟩
    · subst i
      obtain ⟨j,hj,e⟩ := T.1.1.2 _ ha
      exact ⟨j,(ea _).mpr ⟨hj,.inl ((e a).mpr (.inr rfl))⟩,(e a).mpr (.inr rfl)⟩
    · obtain ⟨j,hj,e⟩ := T.1.1.2 _ hi
      exact ⟨j,(ea _).mpr ⟨hj,.inl ((e a).mpr (.inl l))⟩,(e i).mpr (.inr rfl)⟩
  have above {i j} (hi : E i o) (l : Le E a i) (hj : E j o) (e : Le E i j) :=
    padAnc H T S hi (fun k hk u => p k hk (transLe H T hk l u)) hj e
  obtain ⟨z,hz,v⟩ := root H T ha
  refine ⟨B,A,eb,⟨fun i h => ((hB i).mp h).1,⟨z,hz,(eb _).mpr (.inl v)⟩,?_,?_,?_⟩,
    sub,ub,ea⟩
  · intro i hi
    obtain ⟨j,hj,l⟩ := ub i hi
    exact ⟨j,sub j hj,l⟩
  · intro i j hi hj
    rcases (eb i).mp hi with h|⟨u,l⟩ <;> rcases (eb j).mp hj with k|⟨w,r⟩
    · exact chain H T h k
    · exact .inl (trans H T h (padAnc H T S ha p w r))
    · exact .inr (trans H T k (padAnc H T S ha p u l))
    rcases (O.2 j w).2.2.2.1 i u with e|e|e
    · exact .inl (above u l w (.inl e))
    · exact .inl (above u l w (.inr e))
    · exact .inr (above w r u (.inl e))
  · intro i j hj u
    apply (eb i).mpr
    rcases (eb j).mp hj with k|⟨w,r⟩
    · exact .inl (trans H T u k)
    rcases chain H T u (padAnc H T S ha p w r) with e|e
    · exact .inl e
    exact .inr ⟨u.1.1,e.2.2.1⟩

theorem tailIdentity (S : InternalStages.Result E o t o) {a i j x y}
    (p : Tail E o t a) (l : Le E a i) (u : Map E o t i j x y) : y = x := by
  have V := S.evaluated _ u.1.2.1
  have r := u.2.choose_spec.choose_spec
  have d := r.2.2.2.2.1 _ _ r.2.2.1
  exact (V.total _ _ (.inr rfl) u.1 _ d).unique u
    (padMap H T S u.1.1.1 (fun k hk e => p k hk (transLe H T hk l e)) u.1.2.1.1 u.1.2.2.1 d)

omit T in
private theorem minimumValue {D : M} (ne : ∃ i, E i D) {k} (p : BinaryForm (Fin k))
    (v : Fin k → M) (R : M → M → Prop) (spec : ∀ i y, instanceRel E p v i y ↔ R i y)
    (tot : ∀ i, E i D → ∃! y, R i y) :
    ∃ i x, E i D ∧ R i x ∧ ∀ j y, E j D → R j y → ¬ E y x := by
  obtain ⟨A,g,_⟩ := exactImage E H p v D (by simpa only [spec] using tot)
  obtain ⟨i,hi⟩ := ne
  obtain ⟨x,hx,_⟩ := tot i hi
  obtain ⟨y,hy,m⟩ := (foundationSemantics E).mp (H _ ((memZF _).mpr (by simp))) A
    ⟨x,(g _).mpr ⟨_,hi,(spec _ _).mpr hx⟩⟩
  obtain ⟨j,hj,vj⟩ := (g _).mp hy
  exact ⟨j,y,hj,(spec _ _).mp vj,fun l z hl r e =>
    m z e ((g _).mpr ⟨_,hl,(spec _ _).mpr r⟩)⟩

theorem tailGood (S : InternalStages.Result E o t o) {a A} (p : Tail E o t a)
    (sub : ∀ i, E i A → Le E a i) : ¬ Bad E o t A := by
  rintro ⟨F,g,v,d⟩
  let q : BinaryForm (Fin 1) := Core.exist (Core.exist
    (Core.eval (u4 0) v3 v0 ⊓ Core.pair v1 v2 v0))
  let R (i y : M) := ∃ j, Tag E F i j y
  have spec (i y) : instanceRel E q ![F] i y ↔ R i y := by
    let _ := Core.interpret E
    simp only [instanceRel,Core.satisfies,q,existClause,Formula.realize_inf,realEval,
      pairReal,Option.elim,Matrix.cons_val_zero,R,Tag]
  obtain ⟨z,hz,_⟩ := T.1.1.1
  have tot (i) (hi : E i o) : ∃! y, R i y := by
    obtain ⟨j,y,h,_⟩ := v _ hi
    refine ⟨y,⟨j,h⟩,?_⟩
    rintro b ⟨k,hk⟩
    exact (tagUnique H g hk h).2.2
  obtain ⟨i,x,hi,⟨j,hj⟩,m⟩ := minimumValue H ⟨_,hz⟩ q ![F] R spec tot
  obtain ⟨k,hk,e⟩ := T.1.1.2 _ hi
  obtain ⟨l,y,r,w,_⟩ := v _ hk
  obtain ⟨b,c,u,s,f⟩ := v _ hi
  have ja := (tagUnique H g hj u).2.1.symm ▸ s
  obtain ⟨n,X,Y,_,hX,hY,lt⟩ := d _ _ _ _ _ _ e hj r
  exact m k y hk ⟨l,r⟩ (by rwa [tailIdentity H T S p (sub _ ja) hX,
    tailIdentity H T S p (sub _ w) hY] at lt)

theorem tailNoDescent (S : InternalStages.Result E o t o) {a A} (p : Tail E o t a)
    (ub : Unbounded E o A) (sub : ∀ i, E i A ↔ E i o ∧ Le E a i) : ¬ Descent E o t := by
  rintro ⟨F,g,v,d⟩
  obtain ⟨z,hz,_⟩ := T.1.1.1
  obtain ⟨i,hi,_⟩ := ub z hz
  let q : BinaryForm (Fin 1) := Core.eval (some (some 0)) v1 v0
  have spec (i y) : instanceRel E q ![F] i y ↔ graphValue E F i y := by
    let _ := Core.interpret E
    simp only [instanceRel,Core.satisfies,q,realEval,Option.elim,Matrix.cons_val_zero]
  obtain ⟨j,x,hj,hx,m⟩ := minimumValue H ⟨_,hi⟩ q ![F] _ spec
    (fun j h => g.1.2 _ ((sub j).mp h).1)
  obtain ⟨jo,l⟩ := (sub j).mp hj
  obtain ⟨k,hk,e⟩ := ub j jo
  obtain ⟨y,hy⟩ := (g.1.1 _).mp ((sub _).mp hk).1
  have anc := padAnc H T S jo (fun i h r => p i h (transLe H T h l r))
    ((sub _).mp hk).1 (.inl e)
  have ne : j ≠ k := by
    rintro rfl
    exact ((omegaOrder E H o T.1).2 _ jo).2.1 e
  obtain ⟨w,hw,lt⟩ := d _ _ _ _ anc ne hx hy
  exact m _ _ hk hy (by rwa [tailIdentity H T S p l hw] at lt)

end Tree

theorem boundedPads (stages : InternalStages.Expected.stages.{u})
    (Z : SetTheory.models E Core.ZFC) {o t} (T : OmegaTree E o t)
    (h : ¬ Frequent E o t) :
    (∃ a B, E a o ∧ (∀ i, E i o → Le E a i → Pad E t i) ∧
      (∀ i, E i B ↔ Ancestor E o t i a ∨ (E i o ∧ Le E a i)) ∧
      Cofinal E o t B ∧ ¬ Bad E o t B) ∧ ¬ Descent E o t := by
  have H : modelsZF E := fun σ e => Z σ (.inr e)
  have S := stages E Z o T.1 t o (.inr rfl) T
  unfold Frequent at h
  obtain ⟨i,hi,f⟩ := Classical.not_forall.mp h |>.imp fun i u => Classical.not_imp.mp u
  obtain ⟨a,ha,s⟩ := T.1.1.2 _ hi
  have p : Tree.Tail E o t a := by
    intro j hj l
    have e : E i j := by
      rcases l with l|rfl
      · exact ((omegaOrder E H o T.1).2 _ hj).1 _ l _ ((s i).mpr (.inr rfl))
      exact (s i).mpr (.inr rfl)
    rcases T.2.2 j hj with r|⟨b,k,r,g,u,_⟩
    · exact r
    exact (f ⟨j,b,k,r,g,hj,e,u⟩).elim
  obtain ⟨B,A,e,c,sub,ub,ea⟩ := Tree.tailSets H T S ha p
  have reindex := (branch_conditional stages E Z o T.1 t T B c).2.2 A sub ub
  exact ⟨⟨a,B,ha,p,e,c,fun b => Tree.tailGood H T S p (fun j u => ((ea j).mp u).2)
    (reindex.mpr b)⟩,Tree.tailNoDescent H T S p ub ea⟩

namespace Compression
variable {o t s f l : M}

omit [Nonempty M] in
theorem arg {g d i x : M} (h : graphOn E g d) (v : graphValue E g i x) : E i d :=
  (h.1.1 i).mpr ⟨x,v⟩

omit [Nonempty M] in
theorem funEq {g d i x y : M} (h : graphOn E g d) (v : graphValue E g i x)
    (w : graphValue E g i y) : x = y := (h.1.2 i (arg h v)).unique v w

theorem pull (H : modelsZF E) {d f g a b : M} (F : graphOn E f a) (G : graphOn E g b)
    (sub : setIncl E d a) (into : ∀ i x, E i d → graphValue E f i x → E x b) :
    ∃ h, graphOn E h d ∧ ∀ i x, E i d → graphValue E f i x →
      ∀ y, graphValue E h i y ↔ graphValue E g x y := by
  let p : BinaryForm (Fin 2) := Core.exist
    (Core.eval (some (some (some 0))) v2 v0 ⊓ Core.eval (some (some (some 1))) v0 v1)
  have spec (i x) (v : graphValue E f i x) (y) :
      instanceRel E p ![f,g] i y ↔ graphValue E g x y := by
    let _ := Core.interpret E
    simp only [instanceRel,Core.satisfies,p,existClause,Formula.realize_inf,realEval,
      Option.elim,Matrix.cons_val_zero,Matrix.cons_val_one]
    refine ⟨?_,fun r => ⟨x,v,r⟩⟩
    rintro ⟨z,hz,r⟩
    rwa [funEq F v hz]
  have tot (i) (hi : E i d) : ∃! y, instanceRel E p ![f,g] i y := by
    obtain ⟨x,v⟩ := (F.1.1 i).mp (sub _ hi)
    simp only [spec i x v]
    exact G.1.2 x (into i x hi v)
  obtain ⟨h,gh,e⟩ := (exactGraph E H p ![f,g] d tot).exists
  exact ⟨h,gh,fun i x hi v y => (e i y).trans ((and_iff_right hi).trans (spec i x v y))⟩

structure Aligned (E : M → M → Prop) (o t s f : M) : Prop where
  tree : OmegaTree E o t
  small : OmegaTree E o s
  first : Into E f o o
  order : ∀ {i j x y}, graphValue E f i x → graphValue E f j y → (E i j ↔ E x y)
  ub : ∀ x, E x o → ∃ i y, graphValue E f i y ∧ E x y
  domain : ∀ {i x}, graphValue E f i x → ∀ a, Domain E o s i a ↔ Domain E o t x a
  anc : ∀ {i j x y}, graphValue E f i x → graphValue E f j y →
    (Ancestor E o s i j ↔ Ancestor E o t x y)
  maps : ∀ {i j x y}, graphValue E f i x → graphValue E f j y →
    ∀ a b, Map E o s i j a b ↔ Map E o t x y a b

namespace Aligned
variable (P : Aligned E o t s f) (H : modelsZF E)
include P H

theorem inj {i j x} (u : graphValue E f i x) (v : graphValue E f j x) : i = j := by
  have O := omegaOrder E H o P.tree.1
  have n := (O.2 _ (P.first.2 _ _ u)).2.1
  rcases (O.2 j (arg P.first.1 v)).2.2.2.1 i (arg P.first.1 u) with l|l|l
  · exact (n ((P.order u v).mp l)).elim
  · exact l
  exact (n ((P.order v u).mp l)).elim

theorem restrict {F} (h : Decreases E o t F) : ∃ G, Decreases E o s G ∧
    ∀ i x a, graphValue E f i x → (graphValue E G i a ↔ graphValue E F x a) := by
  obtain ⟨G,g,e⟩ := pull H P.first.1 h.1 (d := o) (fun _ u => u)
    (fun i x _ => P.first.2 i x)
  refine ⟨G,⟨g,?_,?_⟩,fun i x a u => e i x (arg P.first.1 u) u a⟩
  · intro i a u
    obtain ⟨x,hx⟩ := (P.first.1.1.1 i).mp (arg g u)
    exact (h.2.1 _ _ ((e _ _ (arg g u) hx _).mp u)).imp_left (P.domain hx a).mpr
  intro i j a b anc ne v w
  obtain ⟨x,hx⟩ := (P.first.1.1.1 i).mp (arg g v)
  obtain ⟨y,hy⟩ := (P.first.1.1.1 j).mp (arg g w)
  have n : x ≠ y := by
    rintro rfl
    exact ne (P.inj H hx hy)
  obtain ⟨z,u,k⟩ := h.2.2 _ _ _ _ ((P.anc hx hy).mp anc) n
    ((e _ _ (arg g v) hx _).mp v) ((e _ _ (arg g w) hy _).mp w)
  exact ⟨_,(P.maps hx hy _ _).mpr u,k⟩

theorem reflectBad {B A} (img : ∀ x, E x A ↔ ∃ i, E i B ∧ graphValue E f i x) :
    Bad E o t A → Bad E o s B := by
  rintro ⟨F,g,h,d⟩
  let p : BinaryForm (Fin 2) := Core.exist (Core.exist (Core.exist (Core.exist
    (Core.eval (some (u5 0)) (u5 none) v3 ⊓ Core.pair v2 v1 v3 ⊓
     Core.eval (some (u5 1)) v0 v2 ⊓ Core.pair v0 v1 (u4 none)))))
  have spec (i z) : instanceRel E p ![F,f] i z ↔
      ∃ w x a j, graphValue E F i w ∧ kuratowski E x a w ∧
        graphValue E f j x ∧ kuratowski E j a z := by
    let _ := Core.interpret E
    simp only [instanceRel,Core.satisfies,p,existClause,Formula.realize_inf,realEval,
      pairReal,Option.elim,Matrix.cons_val_zero,Matrix.cons_val_one,and_assoc]
  have tot (i) (hi : E i o) : ∃! z, instanceRel E p ![F,f] i z := by
    obtain ⟨x,a,⟨w,v,u⟩,hx,_⟩ := h _ hi
    obtain ⟨j,_,r⟩ := (img x).mp hx
    obtain ⟨z,q,_⟩ := pairExists E H j a
    refine ⟨z,(spec _ _).mpr ⟨_,_,_,_,v,u,r,q⟩,?_⟩
    intro z' ez
    obtain ⟨w',x',a',j',v',u',r',q'⟩ := (spec _ _).mp ez
    obtain ⟨_,rfl,rfl⟩ := tagUnique H g ⟨_,v,u⟩ ⟨_,v',u'⟩
    exact (pairEquality E H _ _ _ _ _ _ q' q).mpr ⟨P.inj H r' r,rfl⟩
  obtain ⟨G,gg,e⟩ := (exactGraph E H _ _ o tot).exists
  have unpack {i j a} (r : Tag E G i j a) :
      ∃ x, graphValue E f j x ∧ Tag E F i x a := by
    obtain ⟨z,v,u⟩ := r
    obtain ⟨w,x,b,k,r,s,l,q⟩ := (spec _ _).mp ((e _ _).mp v).2
    obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ u q).mp rfl
    exact ⟨_,l,_,r,s⟩
  refine ⟨G,gg,?_,?_⟩
  · intro i hi
    obtain ⟨x,a,⟨w,v,u⟩,hx,dx⟩ := h _ hi
    obtain ⟨j,hj,r⟩ := (img x).mp hx
    obtain ⟨z,q,_⟩ := pairExists E H j a
    exact ⟨j,a,⟨z,(e _ _).mpr ⟨hi,(spec _ _).mpr ⟨_,_,_,_,v,u,r,q⟩⟩,q⟩,
      hj,(P.domain r a).mpr dx⟩
  intro i j k l a b s u v
  obtain ⟨x,hx,r⟩ := unpack u
  obtain ⟨y,hy,w⟩ := unpack v
  obtain ⟨z,c,d,hz,m,n,e⟩ := d _ _ _ _ _ _ s r w
  obtain ⟨q,hq,tq⟩ := (img z).mp hz
  exact ⟨q,c,d,hq,(P.maps hx tq _ _).mpr m,(P.maps hy tq _ _).mpr n,e⟩

theorem liftBranch (stages : InternalStages.Expected.stages.{u}) (Z : SetTheory.models E Core.ZFC)
    {B} (h : Cofinal E o s B) : ∃ A, Cofinal E o t A ∧
    (∀ x, E x A ↔ ∃ i y, E i B ∧ graphValue E f i y ∧ Ancestor E o t x y) ∧
    (¬ Bad E o s B → ¬ Bad E o t A) := by
  let p : BinaryForm (Fin 1) := Core.eval (some (some 0)) v1 v0
  have spec (i y) : instanceRel E p ![f] i y ↔ graphValue E f i y := by
    let _ := Core.interpret E
    simp only [instanceRel,Core.satisfies,p,realEval,Option.elim,Matrix.cons_val_zero]
  obtain ⟨D,d,_⟩ := exactImage E H p ![f] B (by
    intro i hi
    simp only [spec]
    exact P.first.1.1.2 _ (h.1 _ hi))
  simp only [spec] at d
  have ub : Unbounded E o D := by
    intro x hx
    obtain ⟨i,y,u,l⟩ := P.ub x hx
    obtain ⟨j,hj,e⟩ := h.2.2.1 i (arg P.first.1 u)
    obtain ⟨z,v⟩ := (P.first.1.1.1 j).mp (h.1 j hj)
    exact ⟨z,(d z).mpr ⟨j,hj,v⟩,((omegaOrder E H o P.tree.1).2 _ (P.first.2 _ _ v)).1
      _ ((P.order u v).mp e) _ l⟩
  let q : Form (Option (Fin 3)) := Core.exist
    (Core.mem v0 (some (some 0)) ⊓ fmAncestor (some (some 1)) (some (some 2)) v1 v0)
  obtain ⟨A,g,_⟩ := exactSubset E H q ![D,o,t] o
  have e (x) : E x A ↔ ∃ y, E y D ∧ Ancestor E o t x y := by
    have r : Core.satisfies E q (fun j => j.elim x ![D,o,t]) ↔
        ∃ y, E y D ∧ Ancestor E o t x y := by
      let _ := Core.interpret E
      simp only [Core.satisfies,q,existClause,Formula.realize_inf,memReal,fmAncestorReal,Option.elim]
      rfl
    refine (g x).trans ⟨fun k => r.mp k.2,fun k => ⟨?_,r.mpr k⟩⟩
    obtain ⟨_,_,a⟩ := k
    exact a.1.1
  have sub : setIncl E D A := by
    intro x hx
    obtain ⟨i,_,u⟩ := (d x).mp hx
    exact (e x).mpr ⟨_,hx,Tree.refl H P.tree (P.first.2 _ _ u)⟩
  have c : Cofinal E o t A := by
    refine ⟨fun x hx => ((g x).mp hx).1,?_,?_,?_,?_⟩
    · obtain ⟨i,_,hi⟩ := h.2.1
      obtain ⟨x,u⟩ := (P.first.1.1.1 i).mp (h.1 i hi)
      obtain ⟨z,hz,v⟩ := Tree.root H P.tree (P.first.2 _ _ u)
      exact ⟨z,hz,(e z).mpr ⟨_,(d _).mpr ⟨_,hi,u⟩,v⟩⟩
    · intro i hi
      obtain ⟨y,w,l⟩ := ub i hi
      exact ⟨y,sub y w,l⟩
    · intro x y hx hy
      obtain ⟨a,ha,u⟩ := (e x).mp hx
      obtain ⟨b,hb,v⟩ := (e y).mp hy
      obtain ⟨i,hi,r⟩ := (d a).mp ha
      obtain ⟨j,hj,w⟩ := (d b).mp hb
      rcases h.2.2.2.1 i j hi hj with l|l
      · exact Tree.chain H P.tree (Tree.trans H P.tree u ((P.anc r w).mp l)) v
      exact Tree.chain H P.tree u (Tree.trans H P.tree v ((P.anc w r).mp l))
    · intro x y hy l
      obtain ⟨a,ha,u⟩ := (e y).mp hy
      exact (e x).mpr ⟨_,ha,Tree.trans H P.tree l u⟩
  refine ⟨A,c,?_,fun good b => good (P.reflectBad H d
    ((branch_conditional stages E Z o P.tree.1 t P.tree A c).2.2 D sub ub |>.mpr b))⟩
  intro x
  rw [e]
  constructor
  · rintro ⟨y,hy,u⟩
    obtain ⟨i,hi,v⟩ := (d y).mp hy
    exact ⟨i,y,hi,v,u⟩
  · rintro ⟨i,y,hi,v,u⟩
    exact ⟨y,(d y).mpr ⟨_,hi,v⟩,u⟩
end Aligned

structure Grid (E : M → M → Prop) (o t f l : M) : Prop where
  zf : modelsZF E
  tree : OmegaTree E o t
  first : Into E f o o
  last : Into E l o o
  initial : ∀ z, InternalIteration.Zero E z → graphValue E f z z
  adjacent : ∀ i j a b, Next E i j → graphValue E l i a → graphValue E f j b → Next E a b
  order : ∀ {i j x y}, graphValue E l i x → graphValue E l j y → (E i j ↔ E x y)
  active : ∀ x, (∃ i, graphValue E l i x) ↔ E x o ∧ ∃ b k r g, Active E t x b k r g
  ub : ∀ x, E x o → ∃ i y, graphValue E l i y ∧ E x y

open private nextEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

theorem gridExists (H : modelsZF E) (T : OmegaTree E o t) (h : Frequent E o t) :
    ∃ f l, Grid E o t f l := by
  obtain ⟨W,rfl⟩ := clockExists E H o T.1
  let p : Form (Option (Fin 1)) := Core.exist (Core.exist (Core.exist (Core.exist
    (fmActive (u5 0) (u4 none) v3 v2 v1 v0))))
  obtain ⟨A,e,_⟩ := exactSubset E H p ![t] W.o
  have spec (x) : E x A ↔ E x W.o ∧ ∃ b k r g, Active E t x b k r g := by
    refine (e x).trans (and_congr_right fun _ => ?_)
    change Core.satisfies E p (fun i => i.elim x ![t]) ↔ _
    let _ := Core.interpret E
    simp only [Core.satisfies,p,existClause,fmActiveReal,Option.elim,Matrix.cons_val_zero]
  have ub : Unbounded E W.o A := by
    intro i hi
    obtain ⟨j,b,k,r,g,hj,l,a⟩ := h i hi
    exact ⟨j,(spec j).mpr ⟨hj,_,_,_,_,a⟩,l⟩
  have sub : setIncl E A W.o := fun x u => ((spec x).mp u).1
  obtain ⟨n,⟨l,gl,el⟩,ord,ran⟩ := enumerate (W := W) H sub ub
  have into : Into E l W.o W.o := by
    refine ⟨gl,?_⟩
    intro i x u
    obtain ⟨j,rfl,rfl⟩ := lookup gl el u
    exact sub _ ((ran _).mpr ⟨_,rfl⟩)
  have rg (x) : (∃ i, graphValue E l i x) ↔ E x A := by
    rw [ran]
    constructor
    · rintro ⟨i,u⟩
      obtain ⟨j,_,e⟩ := lookup gl el u
      exact ⟨_,e⟩
    rintro ⟨i,rfl⟩
    exact ⟨_,el i⟩
  let q : BinaryForm (Fin 1) :=
    (fmZero v1 ⊓ Core.eq v0 v1) ⊔ Core.exist (Core.exist
      (fmNext v1 v3 ⊓ Core.eval (u4 0) v1 v0 ⊓ fmNext v0 v2))
  have rule (i x) : instanceRel E q ![l] i x ↔
      (InternalIteration.Zero E i ∧ x = i) ∨
        ∃ j y, Next E j i ∧ graphValue E l j y ∧ Next E y x := by
    let _ := Core.interpret E
    simp only [instanceRel,Core.satisfies,q,existClause,Formula.realize_sup,Formula.realize_inf,
      fmZeroReal,eqReal,fmNextReal,realEval,Option.elim,Matrix.cons_val_zero,and_assoc]
  have O := omegaOrder E H W.o T.1
  have uniq {i j x y} (s : Next E i j) (u : graphValue E l i x)
      (v : instanceRel E q ![l] j y) : Next E x y := by
    rcases (rule _ _).mp v with ⟨z,_⟩|⟨k,w,r,e,b⟩
    · exact (z i ((s i).mpr (.inr rfl))).elim
    have d : k = i := by
      rcases (s k).mp ((r k).mpr (.inr rfl)) with a|a
      · rcases (r i).mp ((s i).mpr (.inr rfl)) with c|c
        · have v := O.2 _ (arg gl u)
          exact (v.2.1 (v.1 k a i c)).elim
        exact c.symm
      exact a
    subst k
    rwa [funEq gl u e]
  have tot (i) (hi : E i W.o) : ∃! x, instanceRel E q ![l] i x := by
    rcases (O.2 i hi).2.2.1 with z|⟨j,hj,r⟩
    · refine ⟨i,(rule _ _).mpr (.inl ⟨z,rfl⟩),?_⟩
      intro y v
      rcases (rule _ _).mp v with ⟨_,e⟩|⟨j,x,s,_⟩
      · exact e
      exact (z _ ((s j).mpr (.inr rfl))).elim
    obtain ⟨x,u⟩ := (gl.1.1 j).mp hj
    obtain ⟨y,_,s⟩ := T.1.1.2 x (into.2 _ _ u)
    exact ⟨y,(rule _ _).mpr (.inr ⟨_,_,r,u,s⟩),fun w v => nextEq H (uniq r u v) s⟩
  obtain ⟨f,gf,ef⟩ := (exactGraph E H _ _ _ tot).exists
  refine ⟨f,l,H,T,⟨gf,?_⟩,into,?_,fun _ _ _ _ r u v => uniq r u ((ef _ _).mp v).2,
    ?_,fun x => (rg x).trans (spec x),?_⟩
  · intro i x u
    obtain ⟨hi,w⟩ := (ef _ _).mp u
    rcases (rule _ _).mp w with ⟨_,rfl⟩|⟨j,y,_,e,s⟩
    · exact hi
    exact closeNext H T.1.1 (into.2 _ _ e) s
  · intro z v
    obtain ⟨x,hx,u⟩ := T.1.1.1
    rw [voidEq H v u]
    exact (ef _ _).mpr ⟨hx,(rule _ _).mpr (.inl ⟨u,rfl⟩)⟩
  · intro i j x y u v
    obtain ⟨a,rfl,rfl⟩ := lookup gl el u
    obtain ⟨b,rfl,rfl⟩ := lookup gl el v
    exact (W.lt a b).symm.trans (ord a b)
  · intro x hx
    obtain ⟨y,hy,k⟩ := ub _ hx
    obtain ⟨i,u⟩ := (rg y).mpr hy
    exact ⟨_,_,u,k⟩

namespace Grid
variable (G : Grid E o t f l)
include G

theorem nat {x y} (h : E y o) (e : Le E x y) : E x o :=
  e.elim (fun r => (omegaOrder E G.zf o G.tree.1).1 _ h _ r) (fun r => r.symm ▸ h)

theorem tri {x y} (a : E x o) (b : E y o) : E x y ∨ x = y ∨ E y x :=
  ((omegaOrder E G.zf o G.tree.1).2 y b).2.2.2.1 x a

theorem irr {x} (h : E x o) : ¬ E x x := ((omegaOrder E G.zf o G.tree.1).2 _ h).2.1

theorem lt_le {x y z} (hz : E z o) (a : E x y) (b : Le E y z) : E x z := by
  rcases b with b|rfl
  · exact ((omegaOrder E G.zf o G.tree.1).2 _ hz).1 _ b _ a
  exact a

theorem le_lt {x y z} (hz : E z o) (a : Le E x y) (b : E y z) : E x z := by
  rcases a with a|rfl
  · exact G.lt_le hz a (.inl b)
  exact b

theorem le_le {x y z} (hz : E z o) (a : Le E x y) (b : Le E y z) : Le E x z :=
  Tree.transLe G.zf G.tree hz a b

theorem after {x y z} (a : E x o) (s : Next E x y) (b : E z o) (e : E x z) : Le E y z := by
  obtain ⟨u,_,v,h⟩ := ((omegaOrder E G.zf o G.tree.1).2 x a).2.2.2.2
  rw [nextEq G.zf s v]
  exact ((h z b).mp e).symm

theorem firstNat {i x} (u : graphValue E f i x) : E x o := G.first.2 _ _ u
theorem lastNat {i x} (u : graphValue E l i x) : E x o := G.last.2 _ _ u

theorem bounds {i a b} (u : graphValue E f i a) (v : graphValue E l i b) : Le E a b := by
  have O := omegaOrder E G.zf o G.tree.1
  rcases (O.2 i (arg G.first.1 u)).2.2.1 with z|⟨j,hj,s⟩
  · rw [funEq G.first.1 u (G.initial i z)]
    rcases G.tri (arg G.first.1 u) (G.lastNat v) with e|e|e
    · exact .inl e
    · exact .inr e
    exact (z _ e).elim
  obtain ⟨c,w⟩ := (G.last.1.1.1 j).mp hj
  exact G.after (G.lastNat w) (G.adjacent _ _ _ _ s w u) (G.lastNat v)
    ((G.order w v).mp ((s j).mpr (.inr rfl)))

theorem gap {i j a b} (u : graphValue E l i a) (v : graphValue E f j b) (e : E i j) :
    E a b := by
  rcases ((omegaOrder E G.zf o G.tree.1).2 _ (arg G.first.1 v)).2.2.1 with z|⟨k,hk,s⟩
  · exact (z _ e).elim
  obtain ⟨c,w⟩ := (G.last.1.1.1 k).mp hk
  apply (G.adjacent _ _ _ _ s w v a).mpr
  rcases (s i).mp e with h|rfl
  · exact .inl ((G.order u w).mp h)
  exact .inr (funEq G.last.1 u w)

theorem blockFirst {i x} (u : graphValue E f i x) : Block E f l i x := by
  obtain ⟨b,v⟩ := (G.last.1.1.1 _).mp (arg G.first.1 u)
  exact ⟨_,_,u,v,.inr rfl,G.bounds u v⟩

theorem blockLast {i x} (v : graphValue E l i x) : Block E f l i x := by
  obtain ⟨a,u⟩ := (G.first.1.1.1 _).mp (arg G.last.1 v)
  exact ⟨_,_,u,v,G.bounds u v,.inr rfl⟩

theorem index {i x} (u : Block E f l i x) : E i o := arg G.first.1 u.choose_spec.choose_spec.1
theorem point {i x} (u : Block E f l i x) : E x o :=
  G.nat (G.lastNat u.choose_spec.choose_spec.2.1) u.choose_spec.choose_spec.2.2.2

theorem strict {i j x y} (u : Block E f l i x) (v : Block E f l j y) (e : E i j) :
    E x y := by
  have hy := G.point v
  obtain ⟨_,_,_,h,_,a⟩ := u
  obtain ⟨_,_,k,_,b,_⟩ := v
  exact G.le_lt hy a (G.lt_le hy (G.gap h k e) b)

theorem mono {i j x y} (u : Block E f l i x) (v : Block E f l j y) (e : Le E x y) :
    Le E i j := by
  rcases G.tri (G.index u) (G.index v) with h|h|h
  · exact .inl h
  · exact .inr h
  exact (G.irr (G.point v) (G.lt_le (G.point v) (G.strict v u h) e)).elim

theorem unique {i j x} (u : Block E f l i x) (v : Block E f l j x) : i = j := by
  rcases G.tri (G.index u) (G.index v) with h|h|h
  · exact (G.irr (G.point v) (G.strict u v h)).elim
  · exact h
  exact (G.irr (G.point v) (G.strict v u h)).elim

theorem firstOrder {i j x y} (u : graphValue E f i x) (v : graphValue E f j y) :
    E i j ↔ E x y := by
  have a := G.blockFirst u
  have b := G.blockFirst v
  refine ⟨G.strict a b,fun h => (G.mono a b (.inl h)).resolve_right ?_⟩
  rintro rfl
  rw [funEq G.first.1 v u] at h
  exact G.irr (G.point a) h

theorem startUb (x) (hx : E x o) : ∃ i y, graphValue E f i y ∧ E x y := by
  obtain ⟨i,b,v,e⟩ := G.ub x hx
  obtain ⟨j,hj,s⟩ := G.tree.1.1.2 _ (arg G.last.1 v)
  obtain ⟨a,u⟩ := (G.first.1.1.1 j).mp hj
  exact ⟨j,a,u,(G.adjacent _ _ _ _ s v u x).mpr (.inl e)⟩

theorem cover (x) (hx : E x o) : ∃! i, Block E f l i x := by
  let p : Form (Option (Fin 2)) := Core.exist
    (Core.eval (some (some 0)) v1 v0 ⊓ fmLe (some (some 1)) v0)
  have spec (i) : Core.satisfies E p (fun r => r.elim i ![l,x]) ↔
      ∃ b, graphValue E l i b ∧ Le E x b := by
    let _ := Core.interpret E
    simp only [Core.satisfies,p,existClause,Formula.realize_inf,realEval,fmLeReal,Option.elim]
    rfl
  obtain ⟨j,y,v,e⟩ := G.ub x hx
  obtain ⟨i,hi,⟨b,hb,k⟩,mn⟩ := Tree.least G.zf o _ p _ spec
    ⟨j,arg G.last.1 v,y,v,.inl e⟩
  obtain ⟨a,ha⟩ := (G.first.1.1.1 i).mp hi
  suffices u : Le E a x from
    have h : Block E f l i x := ⟨a,b,ha,hb,u,k⟩
    ⟨i,h,fun _ r => G.unique r h⟩
  rcases G.tri (G.firstNat ha) hx with r|r|r
  · exact .inl r
  · exact .inr r
  rcases ((omegaOrder E G.zf o G.tree.1).2 _ hi).2.2.1 with z|⟨d,hd,s⟩
  · rw [funEq G.first.1 ha (G.initial _ z)] at r
    exact (z _ r).elim
  obtain ⟨w,q⟩ := (G.last.1.1.1 _).mp hd
  exact (mn _ ((s d).mpr (.inr rfl)) hd ⟨w,q,(G.adjacent _ _ _ _ s q ha x).mp r⟩).elim

theorem pad {i x b} (u : Block E f l i x) (v : graphValue E l i b) (e : E x b) :
    Pad E t x := by
  have hx := G.point u
  rcases G.tree.2.2 x hx with p|⟨c,k,r,g,a,_⟩
  · exact p
  obtain ⟨j,w⟩ := (G.active x).mpr ⟨hx,c,k,r,g,a⟩
  have eq := G.unique u (G.blockLast w)
  subst j
  rw [funEq G.last.1 w v] at e
  exact (G.irr (G.lastNat v) e).elim

private def fmBlock {α : Type} (f l i x : α) : Form α :=
  Core.exist (Core.exist (Core.eval (some (some f)) (some (some i)) v1 ⊓
    Core.eval (some (some l)) (some (some i)) v0 ⊓ fmLe v1 (some (some x)) ⊓
    fmLe (some (some x)) v0))

omit G in
private theorem blockReal {α : Type} (f l i x : α) (env : α → M) :
    @Formula.Realize L M (Core.interpret E) α (fmBlock f l i x) env ↔
      Block E (env f) (env l) (env i) (env x) := by
  let _ := Core.interpret E
  simp only [fmBlock,Block,existClause,Formula.realize_inf,realEval,fmLeReal,Option.elim,and_assoc]

omit G in
theorem activeUnique {d i b k r g c K R U} (h : modelsZF E) (v : graphOn E t d)
    (a : Active E t i b k r g) (a' : Active E t i c K R U) :
    b = c ∧ k = K ∧ r = R ∧ g = U := by
  obtain ⟨x,y,z,e,u,w,q⟩ := a
  obtain ⟨x',y',z',e',u',w',q'⟩ := a'
  obtain ⟨rfl,rfl⟩ := (pairEquality E h _ _ _ _ _ _ u u').mp (funEq v e e')
  obtain ⟨rfl,rfl⟩ := (pairEquality E h _ _ _ _ _ _ w w').mp rfl
  exact ⟨rfl,rfl,(pairEquality E h _ _ _ _ _ _ q q').mp rfl⟩

def Reparent (E : M → M → Prop) (t s f l : M) :=
  ∀ i x p k r g, graphValue E l i x →
    (Active E s i p k r g ↔ ∃ b, Active E t x b k r g ∧ Block E f l p b)

theorem reparent : ∃ s, graphOn E s o ∧ Reparent E t s f l := by
  let q : BinaryForm (Fin 3) := Core.exist (Core.exist (Core.exist (Core.exist (Core.exist
    (Core.eval (some (some (u5 2))) (some (u5 none)) (u4 none) ⊓
     Core.eval (some (some (u5 0))) (u4 none) v3 ⊓ Core.pair v2 v1 v3 ⊓
     fmBlock (some (some (u5 1))) (some (some (u5 2))) v0 v2 ⊓ Core.pair v0 v1 (u5 none))))))
  have spec (i w) : instanceRel E q ![t,f,l] i w ↔
      ∃ x a b y p, graphValue E l i x ∧ graphValue E t x a ∧ kuratowski E b y a ∧
        Block E f l p b ∧ kuratowski E p y w := by
    let _ := Core.interpret E
    simp only [instanceRel,Core.satisfies,q,existClause,Formula.realize_inf,realEval,pairReal,
      blockReal,Option.elim,and_assoc]
    rfl
  have tot (i) (hi : E i o) : ∃! w, instanceRel E q ![t,f,l] i w := by
    obtain ⟨x,u⟩ := (G.last.1.1.1 i).mp hi
    obtain ⟨hx,b,k,r,g,h⟩ := (G.active x).mp ⟨_,u⟩
    have hb := (Tree.linkAnc G.zf G.tree
      (G.tree.1.1.2 x hx).choose_spec.1
      (b := b) ⟨x,(G.tree.1.1.2 x hx).choose_spec.2,.inr ⟨k,r,g,h⟩⟩).1.1
    obtain ⟨p,v,_⟩ := G.cover _ hb
    obtain ⟨a,y,z,e,m,_⟩ := h
    obtain ⟨w,c,_⟩ := pairExists E G.zf p y
    refine ⟨w,(spec _ _).mpr ⟨_,_,_,_,_,u,e,m,v,c⟩,?_⟩
    intro w' h'
    obtain ⟨x',a',b',y',p',u',e',m',v',c'⟩ := (spec _ _).mp h'
    obtain rfl := funEq G.last.1 u u'
    obtain ⟨rfl,rfl⟩ := (pairEquality E G.zf _ _ _ _ _ _ m m').mp (funEq G.tree.2.1 e e')
    exact (pairEquality E G.zf _ _ _ _ _ _ c' c).mpr ⟨G.unique v' v,rfl⟩
  obtain ⟨s,gs,e⟩ := (exactGraph E G.zf _ _ _ tot).exists
  refine ⟨s,gs,?_⟩
  intro i x p k r g u
  constructor
  · rintro ⟨w,y,z,v,c,m,d⟩
    obtain ⟨x',a,b,y',p',u',h,hb,hp,c'⟩ := (spec _ _).mp ((e _ _).mp v).2
    obtain rfl := funEq G.last.1 u u'
    obtain ⟨rfl,rfl⟩ := (pairEquality E G.zf _ _ _ _ _ _ c c').mp rfl
    exact ⟨b,⟨a,y,z,h,hb,m,d⟩,hp⟩
  · rintro ⟨b,⟨a,y,z,h,hb,m,d⟩,hp⟩
    obtain ⟨w,c,_⟩ := pairExists E G.zf p y
    exact ⟨w,y,z,(e _ _).mpr ⟨arg G.last.1 u,(spec _ _).mpr
      ⟨_,_,_,_,_,u,h,hb,hp,c⟩⟩,c,m,d⟩

theorem activeInfo {i b k r g} (hi : E i o) (a : Active E t i b k r g) :
    Le E b i ∧ Legal E (Domain E o t i) (Domain E o t b) o k r g ∧ Mark E t i b k ∧
      ∀ j c K R h, E j i → Active E t j c K R h → E R r := by
  rcases G.tree.2.2 i hi with p|⟨c,K,R,h,u,v⟩
  · exact (Tree.exclusive G.tree hi p a).elim
  obtain ⟨rfl,rfl,rfl,rfl⟩ := activeUnique G.zf G.tree.2.1 a u
  exact v

theorem activeAt {i x} (v : graphValue E l i x) :
    ∃ b p k r g, Active E t x b k r g ∧ Block E f l p b ∧ Le E p i := by
  obtain ⟨hx,b,k,r,g,u⟩ := (G.active x).mp ⟨_,v⟩
  have e := (G.activeInfo hx u).1
  obtain ⟨p,w,_⟩ := G.cover b (G.nat hx e)
  exact ⟨_,_,_,_,_,u,w,G.mono w (G.blockLast v) e⟩

theorem slice {i a x y} (u : graphValue E f i a) (b : Block E f l i x)
    (l₁ : Le E a y) (l₂ : E y x) : Pad E t y := by
  obtain ⟨c,d,h,v,_,r⟩ := b
  have e := G.lt_le (G.lastNat v) l₂ r
  exact G.pad ⟨a,d,u,v,l₁,.inl e⟩ v e

theorem sameOnBlock {i a x} (u : graphValue E f i a) (b : Block E f l i x)
    (P : M → Prop) {k} (q : Form (Option (Fin k))) (v : Fin k → M)
    (spec : ∀ y, Core.satisfies E q (fun r => r.elim y v) ↔
      Le E a y ∧ Le E y x ∧ ¬ P y)
    (base : P a) (step : ∀ y z, E y o → Next E y z → Le E a y → Le E z x →
      Pad E t y → P y → P z) : P x := by
  have hx := G.point b
  have ax : Le E a x := by
    obtain ⟨c,d,h,_,r,_⟩ := b
    rwa [funEq G.first.1 u h]
  by_contra bad
  obtain ⟨z,hz,⟨az,zx,h⟩,m⟩ := Tree.least G.zf o _ q v spec ⟨x,hx,ax,.inr rfl,bad⟩
  rcases az with l|rfl
  · obtain ⟨y,hy,s⟩ := (((omegaOrder E G.zf o G.tree.1).2 _ hz).2.2.1).resolve_left
      (fun e => e _ l)
    have yz := (s y).mpr (.inr rfl)
    have ay : Le E a y := (s a).mp l
    have yx := G.lt_le hx yz zx
    exact m _ yz hy ⟨ay,.inl yx,fun p => h (step y z hy s ay zx (G.slice u b ay yx) p)⟩
  exact h base

theorem padSegment (S : InternalStages.Result E o t o) {i a x}
    (u : graphValue E f i a) (b : Block E f l i x) (w : M) :
    (Domain E o t a w ↔ Domain E o t x w) ∧ (Domain E o t a w → Map E o t a x w w) := by
  let P (y) := (Domain E o t a w ↔ Domain E o t y w) ∧ (Domain E o t a w → Map E o t a y w w)
  let q : Form (Option (Fin 5)) :=
    fmLe (some 0) v0 ⊓ (fmLe v0 (some 1) ⊓
      (((fmDomain (some 2) (some 3) (some 0) (some 4)).iff
        (fmDomain (some 2) (some 3) v0 (some 4))) ⊓
       ((fmDomain (some 2) (some 3) (some 0) (some 4)).imp
        (fmMap (some 2) (some 3) (some 0) v0 (some 4) (some 4)))).not)
  apply G.sameOnBlock u b P q ![a,x,o,t,w]
  · intro y
    let _ := Core.interpret E
    simp only [Core.satisfies,q,Formula.realize_inf,Formula.realize_iff,Formula.realize_not,
      Formula.realize_imp,fmLeReal,fmMapReal,fmDomainReal,Option.elim]
    rfl
  · exact ⟨Iff.rfl,fun d => ((S.evaluated _ d.1).identity _ (.inr rfl) _ _).mpr ⟨d,rfl⟩⟩
  intro y z hy s _ _ p h
  obtain ⟨ext,dom,id⟩ := S.pads y z hy s p
  refine ⟨h.1.trans (dom w).symm,?_⟩
  intro d
  exact (ext.1.compose _ _ _ (.inr rfl) (h.2 d).1 ext.2.1 _ _).mpr
    ⟨w,h.2 d,(id _ _).mpr ⟨h.1.mp d,rfl⟩⟩

theorem padAncestry (S : InternalStages.Result E o t o) {i a x}
    (u : graphValue E f i a) (b : Block E f l i x) : Ancestor E o t a x := by
  obtain ⟨w,d⟩ := (S.models _ (Tree.node G.zf G.tree (G.firstNat u))).1
  exact ((G.padSegment S u b w).2 d).1

theorem cuts (S : InternalStages.Result E o t o) {i a x h v D U}
    (u : graphValue E f i a) (b : Block E f l i x) (hh : E h o) (e : Le E x h)
    (c : Calculation E t h v D U) (w) : graphValue E D a w ↔ graphValue E D x w := by
  have ev := S.evaluated _ (Tree.node G.zf G.tree hh)
  have ah := G.le_le hh (G.padAncestry S u b).2.2.1 e
  obtain ⟨d,s,g⟩ := c.2.1
  obtain ⟨A,r⟩ := (g.1.1 a).mp ((s _).mpr ah)
  obtain ⟨X,m⟩ := (g.1.1 x).mp ((s _).mpr e)
  have eq : A = X := by
    apply extSet G.zf
    intro z
    rw [ev.exactCut _ _ _ c _ _ ah r,ev.exactCut _ _ _ c _ _ e m,(G.padSegment S u b z).1]
  subst X
  exact ⟨fun k => funEq g r k ▸ m,fun k => funEq g m k ▸ r⟩

variable (S : InternalStages.Result E o t o) (gs : graphOn E s o) (R : Reparent E t s f l)

theorem prev {j a i x} (u : graphValue E f j a) (b : Block E f l i x) (h : E x a) : E i j := by
  apply (G.mono b (G.blockFirst u) (.inl h)).resolve_right
  rintro rfl
  obtain ⟨c,_,v,_,e,_⟩ := b
  rw [funEq G.first.1 v u] at e
  exact G.irr (G.firstNat u) (G.le_lt (G.firstNat u) e h)

theorem startLe {i j x y} (u : graphValue E f i x) (v : graphValue E f j y)
    (h : Le E i j) : Le E x y := by
  rcases h with e|rfl
  · exact .inl ((G.firstOrder u v).mp e)
  exact .inr (funEq G.first.1 u v)

include S R in
/-- Retain the cuts at block starts and the collapse graphs at active steps. -/
theorem compress {j a v D U} (u : graphValue E f j a) (c : Calculation E t a v D U) :
    ∃ d w, Calculation E s j v d w ∧ (∀ X, graphValue E d j X ↔ graphValue E D a X) ∧
      ∀ i x, E i j → graphValue E l i x → ∀ C, graphValue E w i C ↔ graphValue E U x C := by
  have hj := arg G.first.1 u
  obtain ⟨a',sa,gD⟩ := c.2.1
  obtain ⟨j',hj',sj⟩ := G.tree.1.1.2 _ hj
  obtain ⟨d,gd,ed⟩ := pull G.zf G.first.1 gD (d := j')
    (fun _ e => G.nat hj' (.inl e))
    (fun i x e r => (sa _).mpr (G.startLe r u ((sj i).mp e)))
  obtain ⟨w,gw,ew⟩ := pull G.zf G.last.1 c.2.2.1 (d := j)
    (fun _ e => G.nat hj (.inl e)) (fun _ _ e r => G.gap r u e)
  refine ⟨d,w,⟨c.1,⟨j',sj,gd⟩,gw,?_,?_⟩,ed j a ((sj j).mpr (.inr rfl)) u,ew⟩
  · intro z hz
    have r := G.initial z hz
    have e : Le E z j :=
      ((G.tri (arg G.first.1 r) hj).imp_right fun h => h.resolve_right (hz j))
    exact (ed z z ((sj _).mpr e) r v).mpr (c.2.2.2.1 z hz)
  intro i hi
  have hio := G.nat hj (.inl hi)
  obtain ⟨x,hx⟩ := (G.last.1.1.1 i).mp hio
  have xa := G.gap hx u hi
  obtain ⟨z,T,C,sz,tz,cx,step⟩ := c.2.2.2.2 x xa
  obtain ⟨n,hn,sn⟩ := G.tree.1.1.2 i hio
  obtain ⟨y,hy⟩ := (G.first.1.1.1 n).mp hn
  obtain rfl := nextEq G.zf sz (G.adjacent _ _ _ _ sn hx hy)
  refine ⟨n,T,C,sn,(ed n _ ((sj _).mpr (G.after hio sn hj hi)) hy _).mpr tz,
    (ew i _ hi hx _).mpr cx,?_⟩
  rcases step with ⟨p,_⟩|⟨b,k,r,g,P,h,l,vk,vr,vg,dP,col,cut⟩
  · obtain ⟨_,_,_,_,_,h,_,_⟩ := G.activeAt hx
    exact (Tree.exclusive G.tree (G.lastNat hx) p h).elim
  have ba := G.le_lt (G.firstNat u) l xa
  obtain ⟨q,bq,_⟩ := G.cover _ (G.nat (G.firstNat u) (.inl ba))
  have qj := G.prev u bq ba
  obtain ⟨p,hp⟩ := (G.first.1.1.1 q).mp (G.index bq)
  refine .inr ⟨q,k,r,g,P,(R _ _ _ _ _ _ hx).mpr ⟨b,h,bq⟩,G.mono bq (G.blockLast hx) l,
    vk,vr,vg,?_,col,cut⟩
  exact (ed q p ((sj q).mpr (.inl qj)) hp P).mpr
    ((G.cuts S hp bq (G.firstNat u) (.inl ba) c P).mpr dP)

theorem project :
    ∃ m, graphOn E m o ∧ ∀ x i, graphValue E m x i ↔ Block E f l i x := by
  let q : BinaryForm (Fin 2) := fmBlock (some (some 0)) (some (some 1)) v0 v1
  have spec (x i) : instanceRel E q ![f,l] x i ↔ Block E f l i x := blockReal _ _ _ _ _
  obtain ⟨m,g,e⟩ := (exactGraph E G.zf q ![f,l] o (by
    intro x hx
    simp only [spec]
    exact G.cover _ hx)).exists
  refine ⟨m,g,fun x i => (e x i).trans ?_⟩
  exact ⟨fun h => (spec _ _).mp h.2,fun h => ⟨G.point h,(spec _ _).mpr h⟩⟩

theorem expandNames {j a w} (u : graphValue E f j a) (gw : graphOn E w j) :
    ∃ U, graphOn E U a ∧
      (∀ i x, E i j → graphValue E l i x → ∀ C, graphValue E w i C ↔ graphValue E U x C) ∧
      ∀ x C, graphValue E U x C → Pad E t x → InternalIteration.Zero E C := by
  let p : BinaryForm (Fin 3) :=
    (fmPad (some (some 0)) v1 ⊓ fmZero v0) ⊔ Core.exist
      (Core.eval (some (some (some 1))) v0 v2 ⊓ Core.eval (some (some (some 2))) v0 v1)
  have spec (x C) : instanceRel E p ![t,l,w] x C ↔
      (Pad E t x ∧ InternalIteration.Zero E C) ∨
        ∃ i, graphValue E l i x ∧ graphValue E w i C := by
    let _ := Core.interpret E
    simp only [instanceRel,Core.satisfies,p,Formula.realize_inf,Formula.realize_sup,
      existClause,realEval,fmPadReal,fmZeroReal,Option.elim]
    rfl
  have excl {i x} (v : graphValue E l i x) : ¬ Pad E t x := by
    obtain ⟨_,_,_,_,_,h,_⟩ := G.activeAt v
    exact fun h' => Tree.exclusive G.tree (G.lastNat v) h' h
  have act {i x} (v : graphValue E l i x) (C) :
      instanceRel E p ![t,l,w] x C ↔ graphValue E w i C := by
    rw [spec]
    refine ⟨?_,fun e => .inr ⟨_,v,e⟩⟩
    rintro (⟨h,_⟩|⟨k,m,g⟩)
    · exact (excl v h).elim
    rwa [G.unique (G.blockLast v) (G.blockLast m)]
  have pad {x C} (v : Pad E t x) (e : instanceRel E p ![t,l,w] x C) :
      InternalIteration.Zero E C := by
    rcases (spec _ _).mp e with h|⟨i,u,_⟩
    · exact h.2
    exact (excl u v).elim
  have tot (x) (hx : E x a) : ∃! C, instanceRel E p ![t,l,w] x C := by
    have xo := G.nat (G.firstNat u) (.inl hx)
    rcases G.tree.2.2 x xo with h|⟨b,k,r,g,h,_⟩
    · obtain ⟨z,_,v⟩ := G.tree.1.1.1
      exact ⟨z,(spec _ _).mpr (.inl ⟨h,v⟩),fun _ e => voidEq G.zf (pad h e) v⟩
    obtain ⟨i,v⟩ := (G.active _).mpr ⟨xo,b,k,r,g,h⟩
    simp only [act v]
    exact gw.1.2 i (G.prev u (G.blockLast v) hx)
  obtain ⟨U,g,e⟩ := (exactGraph E G.zf _ _ _ tot).exists
  exact ⟨U,g,fun i x hi v C => ((e _ _).trans
    ((and_iff_right (G.gap v u hi)).trans (act v C))).symm,
    fun x C h v => pad v ((e x C).mp h).2⟩

include gs R in
theorem unpadded (i) (hi : E i o) : ¬ Pad E s i := by
  obtain ⟨x,hx⟩ := (G.last.1.1.1 _).mp hi
  obtain ⟨b,p,k,r,g,h,v,_⟩ := G.activeAt hx
  obtain ⟨w,_,_,e,⟨c,_,_,_,z⟩,_⟩ := (R i x p k r g hx).mpr ⟨b,h,v⟩
  rintro ⟨y,a,u⟩
  rw [funEq gs a e] at u
  exact u _ ((z c).mpr (.inl rfl))

include gs R in
/-- Repeat the cuts on each block and use the empty collapse graph on pads. -/
theorem expand {j a v d w} (u : graphValue E f j a) (c : Calculation E s j v d w) :
    ∃ D U, Calculation E t a v D U ∧ (∀ X, graphValue E d j X ↔ graphValue E D a X) ∧
      ∀ i x, E i j → graphValue E l i x → ∀ C, graphValue E w i C ↔ graphValue E U x C := by
  have ha := G.firstNat u
  obtain ⟨a',ha',sa⟩ := G.tree.1.1.2 _ ha
  obtain ⟨j',sj,gd⟩ := c.2.1
  obtain ⟨m,gm,em⟩ := G.project
  obtain ⟨D,gD,hD⟩ := pull G.zf gm gd (d := a') (fun _ e => G.nat ha' (.inl e))
    (fun x i h e => (sj _).mpr (G.mono ((em _ _).mp e) (G.blockFirst u) ((sa _).mp h)))
  have ed {i x} (b : Block E f l i x) (h : Le E x a) (T) :
      graphValue E D x T ↔ graphValue E d i T :=
    hD x i ((sa x).mpr h) ((em x i).mpr b) T
  obtain ⟨U,gU,ew,pad⟩ := G.expandNames u c.2.2.1
  refine ⟨D,U,⟨c.1,⟨_,sa,gD⟩,gU,?_,?_⟩,fun X => (ed (G.blockFirst u) (.inr rfl) X).symm,ew⟩
  · intro z hz
    have r := G.initial z hz
    have e : Le E z a := (G.tri (G.firstNat r) ha).imp_right fun h => h.resolve_right (hz a)
    exact (ed (G.blockFirst r) e _).mpr (c.2.2.2.1 z hz)
  intro x xa
  have xo := G.nat ha (.inl xa)
  obtain ⟨i,b,_⟩ := G.cover x xo
  have ij := G.prev u b xa
  obtain ⟨y,yo,sy⟩ := G.tree.1.1.2 x xo
  have ya := G.after xo sy ha xa
  obtain ⟨z,hz⟩ := (G.last.1.1.1 _).mp (G.index b)
  have xz : Le E x z := by
    obtain ⟨_,_,_,r,_,l⟩ := b
    rwa [funEq G.last.1 hz r]
  rcases xz with lt|rfl
  · obtain ⟨T,ht⟩ := (gD.1.1 x).mp ((sa x).mpr (.inl xa))
    obtain ⟨C,hc⟩ := (gU.1.1 x).mp xa
    have p := G.pad b hz lt
    have by' : Block E f l i y := by
      obtain ⟨r,_,e,_,k,_⟩ := b
      exact ⟨r,z,e,hz,.inl ((sy r).mpr k),G.after xo sy (G.lastNat hz) lt⟩
    exact ⟨y,T,C,sy,(ed by' ya _).mpr ((ed b (.inl xa) _).mp ht),
      hc,.inl ⟨p,ht,pad _ _ hc p⟩⟩
  obtain ⟨n,T,C,sn,ht,hc,step⟩ := c.2.2.2.2 i ij
  have hn := closeNext G.zf G.tree.1.1 (G.index b) sn
  obtain ⟨r,hr⟩ := (G.first.1.1.1 n).mp hn
  obtain rfl := nextEq G.zf sy (G.adjacent _ _ _ _ sn hz hr)
  refine ⟨_,T,C,sy,(ed (G.blockFirst hr) ya _).mpr ht,(ew _ _ ij hz _).mp hc,?_⟩
  rcases step with ⟨p,_⟩|⟨q,k,r,g,P,h,_,vk,vr,vg,hP,col,cut⟩
  · exact (G.unpadded gs R _ (G.index b) p).elim
  obtain ⟨w',act,bq⟩ := (R _ _ _ _ _ _ hz).mp h
  have wx := (G.activeInfo xo act).1
  exact .inr ⟨w',k,r,g,P,act,wx,vk,vr,vg,(ed bq (.inl (G.le_lt ha wx xa)) _).mpr hP,col,cut⟩

include gs in
theorem nodeSmall {i} (hi : E i o) : Node E o s i := by
  refine ⟨hi,?_⟩
  rcases ((omegaOrder E G.zf o G.tree.1).2 i hi).2.2.1 with z|⟨j,hj,e⟩
  · exact .inl z
  obtain ⟨x,u⟩ := (gs.1.1 j).mp hj
  exact .inr ⟨j,x,e,u⟩

include S gs R in
theorem domains {i x} (b : Block E f l i x) (y) :
    Domain E o s i y ↔ Domain E o t x y := by
  obtain ⟨a,u⟩ := (G.first.1.1.1 _).mp (G.index b)
  rw [← (G.padSegment S u b y).1]
  constructor
  · rintro ⟨_,v,d,w,T,c,h,e⟩
    obtain ⟨D,U,k,r,_⟩ := G.expand gs R u c
    exact ⟨Tree.node G.zf G.tree (G.firstNat u),v,D,U,T,k,(r T).mp h,e⟩
  · rintro ⟨_,v,D,U,T,c,h,e⟩
    obtain ⟨d,w,k,r,_⟩ := G.compress S R u c
    exact ⟨G.nodeSmall gs (G.index b),v,d,w,T,k,(r T).mpr h,e⟩

include R in
theorem transferMark {i x p b k} (u : graphValue E l i x) (v : Block E f l p b)
    (h : Mark E t x b k) : Mark E s i p k := by
  intro pi
  obtain ⟨z,hz⟩ := (G.last.1.1.1 p).mp (G.index v)
  have bz : Le E b z := by
    obtain ⟨_,_,_,e,_,w⟩ := v
    rwa [funEq G.last.1 hz e]
  obtain ⟨j,c,K,r,g,bj,jx,a,kr,m⟩ := h (G.strict v (G.blockLast u) pi)
  have hj := G.nat (G.lastNat u) (.inl jx)
  obtain ⟨q,w⟩ := (G.active j).mpr ⟨hj,c,K,r,g,a⟩
  have eq : q = p := by
    rcases G.mono v (G.blockLast w) bj with l'|e
    · obtain ⟨_,_,_,_,_,act,_⟩ := G.activeAt hz
      exact (Tree.exclusive G.tree (G.lastNat hz) (m z bz ((G.order hz w).mp l')) act).elim
    exact e.symm
  subst q
  obtain ⟨d,dc,_⟩ := G.cover c (G.nat hj (G.activeInfo hj a).1)
  refine ⟨p,d,K,r,g,.inr rfl,pi,(R _ _ _ _ _ _ w).mpr ⟨_,a,dc⟩,kr,?_⟩
  intro n pn np
  exact (G.irr (G.index v) (G.le_lt (G.index v) pn np)).elim

include S gs R in
theorem nice : OmegaTree E o s := by
  refine ⟨G.tree.1,gs,?_⟩
  intro i hi
  obtain ⟨x,u⟩ := (G.last.1.1.1 i).mp hi
  obtain ⟨b,p,k,r,g,a,v,e⟩ := G.activeAt u
  obtain ⟨_,leg,m,inc⟩ := G.activeInfo (G.lastNat u) a
  refine .inr ⟨p,k,r,g,(R _ _ _ _ _ _ u).mpr ⟨_,a,v⟩,e,?_,G.transferMark R u v m,?_⟩
  · rw [show Domain E o s i = Domain E o t x from funext fun y =>
          propext (G.domains S gs R (G.blockLast u) y),
        show Domain E o s p = Domain E o t b from funext fun y =>
          propext (G.domains S gs R v y)]
    exact leg
  intro j c K r' g' ji h
  obtain ⟨y,w⟩ := (G.last.1.1.1 _).mp (G.nat hi (.inl ji))
  obtain ⟨d,act,_⟩ := (R _ _ _ _ _ _ w).mp h
  exact inc _ _ _ _ _ ((G.order w u).mp ji) act

include S gs R in
theorem names {i x n y} (u : graphValue E l i x) (sn : Next E i n)
    (hy : graphValue E f n y) (F a b) :
    QuotientName E o s i F a b ↔ QuotientName E o t x F a b := by
  have sy := G.adjacent _ _ _ _ sn u hy
  have e := (sn i).mpr (.inr rfl)
  constructor
  · rintro ⟨j,v,d,w,C,sj,_,c,h,r⟩
    obtain rfl := nextEq G.zf sn sj
    obtain ⟨D,U,k,_,m⟩ := G.expand gs R hy c
    exact ⟨y,v,D,U,C,sy,Tree.node G.zf G.tree (G.firstNat hy),k,(m i x e u C).mp h,r⟩
  · rintro ⟨j,v,D,U,C,sj,_,c,h,r⟩
    obtain rfl := nextEq G.zf sy sj
    obtain ⟨d,w,k,_,m⟩ := G.compress S R hy c
    exact ⟨n,v,d,w,C,sn,G.nodeSmall gs (arg G.first.1 hy),k,(m i x e u C).mpr h,r⟩

include S gs R in
theorem forwardStep (L : InternalStages.Result E o s o)
    {i x b p k r g j y z} (u : graphValue E l i x) (sn : Next E i j)
    (hy : graphValue E f j y) (a : Active E t x b k r g) (v : Block E f l p b)
    (hz : graphValue E f p z) {c d} (m : Map E o s p j c d) : Map E o t z y c d := by
  have h := (R _ _ _ _ _ _ u).mpr ⟨b,a,v⟩
  obtain ⟨F,hF,kF,q⟩ := ((L.active _ _ _ _ _ _ (arg G.last.1 u) sn h).realizes.constants _ _).mp m
  have e := G.adjacent _ _ _ _ sn u hy
  have tmap := ((S.active _ _ _ _ _ _ (G.lastNat u) e a).realizes.constants c d).mpr
    ⟨F,hF,kF,(G.names S gs R u sn hy F k d).mp q⟩
  have dc := (G.domains S gs R (G.blockFirst hz) c).mp
    (m.2.choose_spec.choose_spec.2.2.2.2.1 _ _ m.2.choose_spec.choose_spec.2.2.1)
  have pad := (G.padSegment S hz v c).2 dc
  exact ((S.evaluated _ tmap.1.2.1).compose _ _ _ (.inr rfl) pad.1 tmap.1 _ _).mpr ⟨_,pad,tmap⟩

include S gs R in
theorem forwardMap (L : InternalStages.Result E o s o) {i a j y c d}
    (u : graphValue E f i a) (v : graphValue E f j y) (m : Map E o s i j c d) :
    Map E o t a y c d := by
  let P (n) := ∃ z b, graphValue E f n z ∧ Map E o s i n c b ∧ ¬ Map E o t a z c b
  let q : Form (Option (Fin 7)) := Core.exist (Core.exist
    (Core.eval (some (some (some 0))) v2 v1 ⊓
     fmMap (some (some (some 1))) (some (some (some 2))) (some (some (some 3))) v2
       (some (some (some 4))) v0 ⊓
     (fmMap (some (some (some 1))) (some (some (some 5))) (some (some (some 6))) v1
       (some (some (some 4))) v0).not))
  have spec (n) : Core.satisfies E q (fun l => l.elim n ![f,o,s,i,c,t,a]) ↔ P n := by
    let _ := Core.interpret E
    simp only [Core.satisfies,q,P,existClause,Formula.realize_inf,Formula.realize_not,
      realEval,fmMapReal,Option.elim,and_assoc]
    rfl
  by_contra bad
  obtain ⟨n,hn,⟨z,b,hz,M',h⟩,mn⟩ := Tree.least G.zf o P q _ spec
    ⟨j,arg G.first.1 v,y,d,v,m,bad⟩
  have V := L.evaluated _ M'.1.2.1
  by_cases eq : i = n
  · subst n
    obtain ⟨dc,rfl⟩ := (V.identity i (.inr rfl) _ _).mp M'
    rw [← funEq G.first.1 u hz] at h
    exact h (((S.evaluated _ (Tree.node G.zf G.tree (G.firstNat u))).identity _ (.inr rfl) _ _).mpr
      ⟨(G.domains S gs R (G.blockFirst u) _).mp dc,rfl⟩)
  have nz : ¬ InternalIteration.Zero E n := fun k => k _ (M'.1.2.2.1.resolve_right eq)
  obtain ⟨k,hk,sn⟩ := (((omegaOrder E G.zf o G.tree.1).2 n hn).2.2.1).resolve_left nz
  obtain ⟨x,hx⟩ := (G.last.1.1.1 k).mp hk
  obtain ⟨w,p,K,r,g,act,bp,_⟩ := G.activeAt hx
  have link : Link E s p n := ⟨k,sn,.inr ⟨K,r,g,(R _ _ _ _ _ _ hx).mpr ⟨_,act,bp⟩⟩⟩
  have T := G.nice S gs R
  have pn := Tree.linkAnc G.zf T hn link
  have ip := Tree.before G.zf T link M'.1 eq
  obtain ⟨b',r₁,r₂⟩ := (V.compose _ _ _ (.inr rfl) ip pn _ _).mp M'
  obtain ⟨z',hz'⟩ := (G.first.1.1.1 _).mp (G.index bp)
  have e₁ : Map E o t a z' c b' := by
    by_contra fail
    exact mn _ (Tree.linkLt G.zf T hn link) (G.index bp) ⟨_,_,hz',r₁,fail⟩
  have e₂ := G.forwardStep S gs R L hx sn hz act bp hz' r₂
  exact h (((S.evaluated _ e₂.1.2.1).compose _ _ _ (.inr rfl) e₁.1 e₂.1 _ _).mpr
    ⟨_,e₁,e₂⟩)

include R in
theorem projectLink {b n p j} (v : Block E f l p b) (w : Block E f l j n)
    (link : Link E t b n) : p = j ∨ Link E s p j := by
  obtain ⟨x,e,h⟩ := link
  have xo := G.nat (G.point w) (.inl ((e x).mpr (.inr rfl)))
  rcases h with ⟨pad,rfl⟩|⟨k,r,g,a⟩
  · left
    obtain ⟨c,d,u,z,k,l'⟩ := v
    have xd : E b d := by
      apply l'.resolve_right
      rintro rfl
      obtain ⟨_,_,_,_,_,a,_⟩ := G.activeAt z
      exact Tree.exclusive G.tree xo pad a
    exact G.unique ⟨c,d,u,z,.inl ((e _).mpr k),G.after xo e (G.lastNat z) xd⟩ w
  right
  obtain ⟨i,hx⟩ := (G.active x).mpr ⟨xo,b,k,r,g,a⟩
  obtain ⟨m,hm,d⟩ := G.tree.1.1.2 _ (arg G.last.1 hx)
  obtain ⟨y,hy⟩ := (G.first.1.1.1 _).mp hm
  obtain rfl := nextEq G.zf e (G.adjacent _ _ _ _ d hx hy)
  obtain rfl := G.unique w (G.blockFirst hy)
  exact ⟨i,d,.inr ⟨k,r,g,(R _ _ _ _ _ _ hx).mpr ⟨_,a,v⟩⟩⟩

include gs R in
/-- Pull predecessor-closed sets back along the block projection. -/
theorem backwardAnc {i a j y} (u : graphValue E f i a) (v : graphValue E f j y)
    (h : Ancestor E o t a y) : Ancestor E o s i j := by
  refine ⟨G.nodeSmall gs (arg G.first.1 u),G.nodeSmall gs (arg G.first.1 v),
    G.mono (G.blockFirst u) (G.blockFirst v) h.2.2.1,?_⟩
  intro A hj closed
  obtain ⟨m,_,em⟩ := G.project
  let q : Form (Option (Fin 2)) := Core.exist
    (Core.eval (some (some 0)) v1 v0 ⊓ Core.mem v0 (some (some 1)))
  obtain ⟨D,d,_⟩ := exactSubset E G.zf q ![m,A] o
  have spec {k x} (b : Block E f l k x) : E x D ↔ E k A := by
    have r : Core.satisfies E q (fun l => l.elim x ![m,A]) ↔
        ∃ i, graphValue E m x i ∧ E i A := by
      let _ := Core.interpret E
      simp only [Core.satisfies,q,existClause,Formula.realize_inf,realEval,memReal,Option.elim]
      rfl
    refine (d x).trans ⟨?_,fun e => ⟨G.point b,r.mpr ⟨_,(em _ _).mpr b,e⟩⟩⟩
    rintro ⟨_,e⟩
    obtain ⟨i,hi,w⟩ := r.mp e
    rwa [G.unique b ((em _ _).mp hi)]
  apply (spec (G.blockFirst u)).mp
  apply h.2.2.2 D ((spec (G.blockFirst v)).mpr hj)
  intro b n hn l' link
  have no := G.nat (G.firstNat v) l'
  obtain ⟨k,bk,_⟩ := G.cover n no
  obtain ⟨p,bp,_⟩ := G.cover b (Tree.linkAnc G.zf G.tree no link).1.1
  apply (spec bp).mpr
  have hk := (spec bk).mp hn
  rcases G.projectLink R bp bk link with rfl|e
  · exact hk
  exact closed _ _ hk (G.mono bk (G.blockFirst v) l') e

include S gs R in
theorem aligned (L : InternalStages.Result E o s o) : Aligned E o t s f := by
  refine ⟨G.tree,G.nice S gs R,G.first,fun u v => G.firstOrder u v,G.startUb,
    fun u => G.domains S gs R (G.blockFirst u),?_,?_⟩
  · intro i j x y u v
    refine ⟨fun h => ?_,G.backwardAnc gs R u v⟩
    obtain ⟨a,d⟩ := (L.models _ h.1).1
    obtain ⟨b,m,_⟩ := (L.evaluated _ h.2.1).total _ _ (.inr rfl) h a d
    exact (G.forwardMap S gs R L u v m).1
  intro i j x y u v a b
  refine ⟨G.forwardMap S gs R L u v,fun m => ?_⟩
  have h := G.backwardAnc gs R u v m.1
  have d := m.2.choose_spec.choose_spec
  have da := d.2.2.2.2.1 _ _ d.2.2.1
  obtain ⟨c,r,_⟩ := (L.evaluated _ h.2.1).total _ _ (.inr rfl) h a
    ((G.domains S gs R (G.blockFirst u) a).mpr da)
  have e := ((S.evaluated _ m.1.2.1).total _ _ (.inr rfl) m.1 _ da).unique
    m (G.forwardMap S gs R L u v r)
  rwa [e]

include S gs R in
theorem contracts (stages : InternalStages.Expected.stages.{u}) (Z : SetTheory.models E Core.ZFC) :
    Contracts E o t s f l := by
  have L := stages E Z _ G.tree.1 s o (.inr rfl) (G.nice S gs R)
  have P := G.aligned S gs R L
  exact ⟨P.small,G.unpadded gs R,G.first,G.last,G.initial,fun _ _ _ u v => G.bounds u v,
    G.adjacent,G.cover,fun _ _ _ b v => G.pad b v,R,fun _ _ b => G.domains S gs R b,
    fun _ _ _ _ u v => P.anc u v,fun _ _ _ _ u v => P.maps u v,
    fun _ h => P.liftBranch G.zf stages Z h,fun _ h => P.restrict G.zf h⟩
end Grid
end Compression

theorem pads_conditional (stages : InternalStages.Expected.stages.{u}) : Expected.pads.{u} := by
  intro V _ r Z o ho t T
  refine ⟨?_,boundedPads stages Z T⟩
  intro h
  have H : modelsZF r := fun σ e => Z σ (.inr e)
  obtain ⟨f,l,G⟩ := Compression.gridExists H T h
  obtain ⟨s,gs,R⟩ := G.reparent
  exact ⟨s,f,l,G.contracts (stages r Z o ho t o (.inr rfl) T) gs R stages Z⟩

end PC2D1.FND06.InternalBranchCodes

universe v8_closure_e623fd6dc5688857_u0
theorem _root_.«PC2D1».«FND06».«InternalBranchCodes».«branch» : _root_.«PC2D1».«FND06».«InternalBranchCodes».«Expected».«branch».{v8_closure_e623fd6dc5688857_u0} :=
  @_root_.«PC2D1».«FND06».«InternalBranchCodes».«branch_conditional».{v8_closure_e623fd6dc5688857_u0} (@_root_.«PC2D1».«FND06».«InternalStages».«stages».{v8_closure_e623fd6dc5688857_u0})
theorem _root_.«PC2D1».«FND06».«InternalBranchCodes».«pads» : _root_.«PC2D1».«FND06».«InternalBranchCodes».«Expected».«pads».{v8_closure_e623fd6dc5688857_u0} :=
  @_root_.«PC2D1».«FND06».«InternalBranchCodes».«pads_conditional».{v8_closure_e623fd6dc5688857_u0} (@_root_.«PC2D1».«FND06».«InternalStages».«stages».{v8_closure_e623fd6dc5688857_u0})
