import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.BranchLimit
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.RankModel

open FirstOrder FirstOrder.Language JointFoundations.FND02
open JointFoundations.FND02.Core
universe u v
namespace PC2D1.FND06.BranchLimit
namespace Chain
variable (C : Chain.{u})

local instance stageStr (i) : L.Structure (C.M i) := Core.interpret (C.E i)
local instance limitStr : L.Structure C.Limit := Core.interpret C.edge
def emb {i k} (h : i ≤ k) :
    C.M i ↪ₑ[L] C.M k :=
  ⟨C.j h, fun _ p s => (C.elem h p s).symm⟩

theorem mem_j {i k} (h : i ≤ k) (x y : C.M i) :
    C.E k (C.j h x) (C.j h y) ↔ C.E i x y :=
  (C.elem h (Core.mem (0 : Fin 2) 1) ![x,y]).symm

theorem atStage (R : ∀ i, C.M i → C.M i → Prop)
    (e : ∀ {i k} (h : i ≤ k) x y, R k (C.j h x) (C.j h y) ↔ R i x y)
    (a b : C.Tag) {k} (h : a.1 ≤ k) (g : b.1 ≤ k) :
    C.later R a b ↔ R k (C.j h a.2) (C.j g b.2) := by
  refine ⟨?_,fun r => ⟨k,h,g,r⟩⟩
  rintro ⟨l,p,q,r⟩
  apply (e (le_max_left k l) _ _).mp
  simpa only [C.comp] using (e (le_max_right k l) _ _).mpr r

theorem sameAt (a b : C.Tag) {k} (h : a.1 ≤ k) (g : b.1 ≤ k) :
    C.same a b ↔ C.j h a.2 = C.j g b.2 :=
  C.atStage (fun _ => Eq) (fun h _ _ => (C.emb h).injective.eq_iff) a b h g

theorem equiv : Equivalence C.same := by
  constructor
  · exact fun a => ⟨_,le_rfl,le_rfl,rfl⟩
  · rintro a b ⟨k,h,g,e⟩
    exact ⟨k,g,h,e.symm⟩
  · intro a b c p q
    let k := max a.1 (max b.1 c.1)
    have ha : a.1 ≤ k := by unfold k; omega
    have hb : b.1 ≤ k := by unfold k; omega
    have hc : c.1 ≤ k := by unfold k; omega
    exact (C.sameAt a c ha hc).mpr (((C.sameAt a b ha hb).mp p).trans
      ((C.sameAt b c hb hc).mp q))

theorem tag_eq (a b : C.Tag) : C.tag a = C.tag b ↔ C.same a b := by
  let _ : Setoid C.Tag := ⟨C.same,C.equiv⟩
  exact ⟨fun h => @Quotient.exact _ _ a b h,Quot.sound⟩

theorem move {i k} (h : i ≤ k) x : C.ι k (C.j h x) = C.ι i x :=
  Quot.sound ⟨k,le_rfl,h,C.refl _ _⟩

theorem inj (i) : Function.Injective (C.ι i) := by
  intro x y h
  exact (C.emb (le_refl i)).injective ((C.sameAt ⟨i,x⟩ ⟨i,y⟩ le_rfl le_rfl).mp
    ((C.tag_eq _ _).mp h))

theorem edge_tag (a b : C.Tag) : C.edge (C.tag a) (C.tag b) ↔ C.later C.E a b := by
  refine ⟨?_,fun r => ⟨a,b,rfl,rfl,r⟩⟩
  rintro ⟨c,d,p,q,r⟩
  let k := max (max a.1 b.1) (max c.1 d.1)
  have ha : a.1 ≤ k := by unfold k; omega
  have hb : b.1 ≤ k := by unfold k; omega
  have hc : c.1 ≤ k := by unfold k; omega
  have hd : d.1 ≤ k := by unfold k; omega
  refine ⟨k,ha,hb,?_⟩
  rw [← (C.sameAt c a hc ha).mp ((C.tag_eq _ _).mp p),
      ← (C.sameAt d b hd hb).mp ((C.tag_eq _ _).mp q)]
  exact (C.atStage C.E C.mem_j c d hc hd).mp r

theorem edge_ι (i) (x y : C.M i) : C.edge (C.ι i x) (C.ι i y) ↔ C.E i x y := by
  have e := (C.edge_tag ⟨i,x⟩ ⟨i,y⟩).trans
    (C.atStage C.E C.mem_j ⟨i,x⟩ ⟨i,y⟩ le_rfl le_rfl)
  simpa only [C.refl,ι] using e

end Chain

theorem quotient : Expected.quotient.{u} :=
  fun C => ⟨C.equiv,C.tag_eq,C.edge_tag,C.move,C.inj⟩

theorem codes : Expected.codes.{u} := by
  intro A _ E H n p v s ht
  exact ⟨(exactGraph E H p v s ht).exists,(exactImage E H p v s ht).exists⟩

namespace Chain
variable (C : Chain.{u})
attribute [local instance] stageStr limitStr

theorem term {α : Type} (i) (t : L.Term α) (s : α → C.M i) :
    t.realize (C.ι i ∘ s) = C.ι i (t.realize s) := by
  cases t with
  | var => rfl
  | func f => exact nomatch f

theorem bounded {α : Type} {n} (p : L.BoundedFormula α n)
    (i) (s : α → C.M i) (v : Fin n → C.M i) :
    p.Realize (C.ι i ∘ s) (C.ι i ∘ v) ↔ p.Realize s v := by
  induction p generalizing i with
  | falsum => rfl
  | equal =>
    simp only [BoundedFormula.Realize, ← Sum.comp_elim, C.term, (C.inj i).eq_iff]
  | rel r ts =>
    simp only [BoundedFormula.Realize, ← Sum.comp_elim, C.term]
    exact C.edge_ι i _ _
  | imp _ _ a b => rw [BoundedFormula.Realize, a, b, BoundedFormula.Realize]
  | all p ih =>
    rw [BoundedFormula.realize_all, BoundedFormula.realize_all]
    constructor
    · intro f x
      apply (ih i s (Fin.snoc v x)).mp
      rw [Fin.comp_snoc]
      exact f _
    · intro f y
      obtain ⟨⟨l,z⟩,rfl⟩ := Quot.exists_rep y
      let k := max i l
      have h : i ≤ k := le_max_left _ _
      have g : l ≤ k := le_max_right _ _
      have t : p.all.Realize (C.j h ∘ s) (C.j h ∘ v) :=
        ((C.emb h).map_boundedFormula p.all s v).mpr (BoundedFormula.realize_all.mpr f)
      have e := (ih k (C.j h ∘ s) (Fin.snoc (C.j h ∘ v) (C.j g z))).mpr
        (BoundedFormula.realize_all.mp t _)
      have mv : C.ι k ∘ C.j h = C.ι i := funext (C.move h)
      rw [Fin.comp_snoc, ← Function.comp_assoc, ← Function.comp_assoc, mv, C.move] at e
      exact e

theorem elementary (i) : SetTheory.elementary (C.E i) C.edge (C.ι i) := by
  intro n p s
  have h := C.bounded p i s default
  rw [Unique.eq_default (C.ι i ∘ (default : Fin 0 → C.M i))] at h
  exact h.symm

end Chain
theorem truth : Expected.truth.{u} := by
  intro C
  refine ⟨C.elementary,?_⟩
  intro n p a k h
  refine Iff.trans ?_ (C.elementary k p (fun i => C.j (h i) (a i).2)).symm
  have e : C.tag ∘ a = C.ι k ∘ (fun i => C.j (h i) (a i).2) :=
    funext fun i => (C.move (h i) _).symm
  rw [e]

namespace Chain
variable (C : Chain.{u})

theorem predecessors (i) (x : C.M i) (y : C.Limit) :
    C.edge y (C.ι i x) ↔
    ∃ (k : ℕ) (h : i ≤ k) (z : C.M k), C.E k z (C.j h x) ∧ C.ι k z = y := by
  constructor
  · obtain ⟨⟨l,z⟩,rfl⟩ := Quot.exists_rep y
    intro r
    obtain ⟨k,g,h,e⟩ := (C.edge_tag ⟨l,z⟩ ⟨i,x⟩).mp r
    exact ⟨k,h,C.j g z,e,C.move g z⟩
  · rintro ⟨k,h,z,r,rfl⟩
    exact C.move h x ▸ (C.edge_ι k z (C.j h x)).mpr r

theorem smallGraph {A B : Type u} (f : A → B) (s : Set A) [Small.{v} s] :
    Small.{v} (graph f s) := by
  let π : graph f s → s := fun x => ⟨x.val.1,x.property.1⟩
  apply small_of_injective (f := π)
  intro x y h
  have e : x.val.1 = y.val.1 := congrArg Subtype.val h
  exact Subtype.ext (Prod.ext e (x.property.2.symm.trans ((congrArg f e).trans y.property.2)))

theorem setLikeLimit (H : ∀ i, SetLike.{u,v} (C.E i)) : SetLike.{u,v} C.edge := by
  intro x
  obtain ⟨⟨i,a⟩,rfl⟩ := Quot.exists_rep x
  let I := {k : ℕ // i ≤ k}
  let B (k : I) := {z // C.E k.val z (C.j k.property a)}
  have : ∀ k, Small.{v} (B k) := fun k => H _ _
  let π : (Σ k, B k) → {y // C.edge y (C.ι i a)} :=
    fun ⟨k,z⟩ => ⟨C.ι k.val z.val,(C.predecessors i a _).mpr
      ⟨k.val,k.property,z.val,z.property,rfl⟩⟩
  apply small_of_surjective (f := π)
  intro y
  obtain ⟨k,h,z,r,e⟩ := (C.predecessors i a _).mp y.property
  exact ⟨⟨⟨k,h⟩,⟨z,r⟩⟩,Subtype.ext e⟩

end Chain

theorem members : Expected.members.{u,v} := by
  intro C
  refine ⟨C.predecessors,C.setLikeLimit,?_⟩
  intro i s hs
  exact ⟨Chain.smallGraph _ _,fun _ _ => Chain.smallGraph _ _⟩

theorem obstruction : Expected.obstruction.{u} := by
  rintro C ⟨m,h,_,a,_,r⟩ wf
  apply (wellFounded_iff_isEmpty_descending_chain.mp wf).false
  refine ⟨fun i => C.ι (m i) (a i),fun i => ?_⟩
  have e := (C.edge_ι _ _ _).mpr (r i)
  rw [C.move] at e
  exact e


namespace Chain
variable (C : Chain.{u})
attribute [local instance] stageStr

theorem transport {i k} (h : i ≤ k) (q : BinaryForm (Fin 0)) (x y : C.M i)
    (r : instanceRel (C.E i) q default x y) :
    instanceRel (C.E k) q default (C.j h x) (C.j h y) := by
  let s : Option (Option (Fin 0)) → C.M i :=
    fun a => a.elim y (fun b => b.elim x default)
  have e : C.j h ∘ s = fun a => a.elim (C.j h y) (fun b => b.elim (C.j h x) default) := by
    funext a
    rcases a with _|(_|b)
    · rfl
    · rfl
    · exact Fin.elim0 b
  have t : q.Realize (C.j h ∘ s) := ((C.emb h).map_formula q s).mpr r
  rw [e] at t
  exact t

theorem labels_of_ranks (q : BinaryForm (Fin 0))
    (H : ∀ i, Rank.ranks (C.E i) (instanceRel (C.E i) q default))
    (bad : ¬ WellFounded C.edge) : C.labels := by
  rw [wellFounded_iff_isEmpty_descending_chain,not_isEmpty_iff] at bad
  obtain ⟨⟨f,r⟩⟩ := bad
  choose a ha using fun i => Quot.exists_rep (f i)
  let m : ℕ → ℕ := Nat.rec (a 0).1 (fun i k => max (k+1) (a (i+1)).1)
  have hm : StrictMono m := strictMono_nat_of_lt_succ fun i =>
    Nat.lt_of_succ_le (le_max_left (m i + 1) (a (i+1)).1)
  have le (i) : (a i).1 ≤ m i := by
    cases i with
    | zero => exact le_rfl
    | succ i => exact le_max_right (m i + 1) _
  let b (i) := C.j (le i) (a i).2
  have hb (i) : C.ι (m i) (b i) = f i := (C.move (le i) _).trans (ha i)
  choose d hd using fun i => ((H (m i)).1 (b i)).exists
  refine ⟨m,hm,fun k => ⟨k,hm.id_le k⟩,d,fun i => ((H _).2 _ _ (hd i)).1,?_⟩
  intro i
  let g := (hm (Nat.lt_succ_self i)).le
  have e : C.E (m (i+1)) (b (i+1)) (C.j g (b i)) := by
    apply (C.edge_ι _ _ _).mp
    rw [C.move g (b i),hb (i+1),hb i]
    exact r i
  have t := C.transport g q _ _ (hd i)
  exact (((H _).2 _ _ t).2.1 _).mpr ⟨_,e,_,hd (i+1),Or.inr rfl⟩

end Chain

theorem descent : Expected.descent.{u} := by
  intro C H
  obtain ⟨_,q,hq⟩ := rankRecursion.{u}
  exact ⟨C.labels_of_ranks q (fun i => (hq (C.E i) (H i) default).2.2.1),obstruction C⟩

theorem tagCodes : Expected.tagCodes.{u} := by
  intro A _ E H t s
  let p : BinaryForm (Fin 1) := Core.pair (some (some 0)) (some none) none
  have spec (x z : A) : instanceRel E p ![t] x z ↔ kuratowski E t x z :=
    (graphFormulas E (fun i : Option (Option (Fin 1)) =>
      i.elim z (fun j => j.elim x ![t])) (some (some 0)) (some none) none).1
  have ht : ∀ x, E x s → ∃! z, instanceRel E p ![t] x z := by
    intro x _
    simp only [spec]
    exact pairExists E H t x
  obtain ⟨⟨f,hf,e⟩,_⟩ := codes E H p ![t] s ht
  exact ⟨f,hf,fun x z => (e x z).trans (and_congr_right fun _ => spec x z)⟩

private def entry : Form (Option (Fin 1)) :=
  Core.exist (Core.exist (Core.exist
    (Core.eval (some (some (some (some 0)))) (some (some none)) (some none) ⊓
      Core.mem none (some none) ⊓
      Core.pair (some (some none)) none (some (some (some none))))))

private theorem entry_iff {A : Type u} [Nonempty A] (E : A → A → Prop) (f w : A) :
    Core.satisfies E entry (fun i => i.elim w ![f]) ↔
      ∃ t y z, graphValue E f t y ∧ E z y ∧ kuratowski E t z w := by
  let _ := Core.interpret E
  have memReal {α : Type} (x y : α) (s : α → A) :
      (Core.mem x y).Realize s ↔ E (s x) (s y) := Iff.rfl
  have ev {α : Type} (x y z : α) (s : α → A) :
      (Core.eval x y z).Realize s ↔ graphValue E (s x) (s y) (s z) :=
    (graphFormulas E s x y z).2.1
  have pair {α : Type} (x y z : α) (s : α → A) :
      (Core.pair x y z).Realize s ↔ kuratowski E (s x) (s y) (s z) :=
    (graphFormulas E s x y z).1
  simp only [Core.satisfies, entry, existClause, Formula.realize_inf, memReal, ev, pair,
    Option.elim, and_assoc, Matrix.cons_val_zero]

private theorem sumSet {A : Type u} [Nonempty A] (E : A → A → Prop) (H : modelsZF E)
    {n} (p : BinaryForm (Fin n)) (v : Fin n → A) (I : A)
    (ht : ∀ t, E t I → ∃! y, instanceRel E p v t y) :
    ∃ B, ∀ w, E w B ↔ ∃ t y z, (E t I ∧ instanceRel E p v t y) ∧ E z y ∧ kuratowski E t z w := by
  obtain ⟨⟨f,_,hf⟩,b,hb⟩ := codes E H p v I ht
  obtain ⟨U,hU⟩ := (unionSemantics E).mp
    (H _ ((memZF _).mpr (.inr (.inr (.inr (.inl rfl)))))) b
  obtain ⟨P,hP,_⟩ := existsProduct E H I U
  obtain ⟨B,hB,_⟩ := exactSubset E H entry ![f] P
  refine ⟨B,fun w => ?_⟩
  refine (hB w).trans ((and_congr_right fun _ => entry_iff E f w).trans ?_)
  simp only [hf]
  refine ⟨And.right,fun r => ⟨?_,r⟩⟩
  obtain ⟨t,y,z,⟨h,e⟩,a,d⟩ := r
  exact (hP w).mpr ⟨t,h,z,(hU z).mpr ⟨y,(hb y).mpr ⟨t,h,e⟩,a⟩,d⟩

theorem memberCodes : Expected.memberCodes.{u,v} := by
  intro C A _ E H enc inj trans i x I k surj n p v spec
  have ht (t) (h : E t I) : ∃! y, instanceRel E p v t y := by
    let a : {t // E t I} := ⟨t,h⟩
    exact ⟨_,(spec a _).mpr rfl,fun y e => (spec a y).mp e⟩
  obtain ⟨B,hB⟩ := sumSet E H p v I ht
  have reps (w) : E w B ↔ ∃ (t : {t // E t I}) (z : C.M (k t).val),
      C.E (k t).val z (C.j (k t).property x) ∧ kuratowski E t.val (enc (k t).val z) w := by
    rw [hB]
    constructor
    · rintro ⟨t,y,z,⟨h,e⟩,a,d⟩
      let u : {t // E t I} := ⟨t,h⟩
      rw [(spec u _).mp e] at a
      obtain ⟨z',hz,rfl⟩ := (trans _ _ _).mp a
      exact ⟨u,z',hz,d⟩
    · rintro ⟨t,z,h,d⟩
      exact ⟨t.val,_,_,⟨t.property,(spec t _).mpr rfl⟩,(trans _ _ _).mpr ⟨z,h,rfl⟩,d⟩
  refine ⟨B,reps,fun y => ?_⟩
  rw [C.predecessors]
  constructor
  · rintro ⟨l,h,z,r,rfl⟩
    obtain ⟨t,he⟩ := surj ⟨l,h⟩
    obtain ⟨w,d,_⟩ := pairExists E H t.val (enc l z)
    have aux : ∃ a : C.M (k t).val,
        C.E (k t).val a (C.j (k t).property x) ∧
        kuratowski E t.val (enc (k t).val a) w ∧ C.ι (k t).val a = C.ι l z := by
      rw [he]
      exact ⟨z,r,d,rfl⟩
    obtain ⟨a,ha,da,ea⟩ := aux
    exact ⟨t,a,w,(reps w).mpr ⟨t,a,ha,da⟩,da,ea⟩
  · rintro ⟨t,z,w,b,d,rfl⟩
    obtain ⟨s,a,r,d'⟩ := (reps w).mp b
    obtain ⟨e,e'⟩ := (pairEquality E H _ _ _ _ _ _ d' d).mp rfl
    have : s = t := Subtype.ext e
    subst s
    have : a = z := inj _ e'
    subst a
    exact ⟨_,(k t).property,z,r,rfl⟩

end PC2D1.FND06.BranchLimit

namespace PC2D1.FND06.BranchLimit
open Core.Omega
open private extSet memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realEval realGraph restrOn indBy closeNext closeZero voidEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

theorem clockExists : Expected.clockExists.{u} := by
  classical
  intro A _ R H o ho
  let I := {x // R x o}
  let r (i j : I) := R i.val j.val
  have ord := (omegaOrder R H o ho).2
  have : IsStrictTotalOrder I r := {
    irrefl := fun i => (ord _ i.property).2.1
    trans := fun i j k a b => (ord _ k.property).1 _ b _ a
    trichotomous := fun i j a b => Subtype.ext ((((ord _ j.property).2.2.2.1 _ i.property).resolve_left a).resolve_right b) }
  exact ⟨⟨o,ho,I,linearOrderOfSTO r,Equiv.refl _,fun _ _ => Iff.rfl⟩,rfl⟩

variable {A : Type u} [Nonempty A] {R : A → A → Prop} {W : Clock R}
namespace Branch
variable (C : Branch W)

local instance stageStr (i) : L.Structure (C.M i) := Core.interpret (C.E i)
local instance limitStr : L.Structure C.Limit := Core.interpret C.edge
def emb {i k} (h : i ≤ k) :
    C.M i ↪ₑ[L] C.M k :=
  ⟨C.j h, fun _ p s => (C.elem h p s).symm⟩

theorem mem_j {i k} (h : i ≤ k) (x y : C.M i) :
    C.E k (C.j h x) (C.j h y) ↔ C.E i x y :=
  (C.elem h (Core.mem (0 : Fin 2) 1) ![x,y]).symm

theorem atStage (R : ∀ i, C.M i → C.M i → Prop)
    (e : ∀ {i k} (h : i ≤ k) x y, R k (C.j h x) (C.j h y) ↔ R i x y)
    (a b : C.Tag) {k} (h : a.1 ≤ k) (g : b.1 ≤ k) :
    C.later R a b ↔ R k (C.j h a.2) (C.j g b.2) := by
  refine ⟨?_,fun r => ⟨k,h,g,r⟩⟩
  rintro ⟨l,p,q,r⟩
  apply (e (le_max_left k l) _ _).mp
  simpa only [C.comp] using (e (le_max_right k l) _ _).mpr r

theorem sameAt (a b : C.Tag) {k} (h : a.1 ≤ k) (g : b.1 ≤ k) :
    C.same a b ↔ C.j h a.2 = C.j g b.2 :=
  C.atStage (fun _ => Eq) (fun h _ _ => (C.emb h).injective.eq_iff) a b h g

theorem equiv : Equivalence C.same := by
  constructor
  · exact fun a => ⟨_,le_rfl,le_rfl,rfl⟩
  · rintro a b ⟨k,h,g,e⟩
    exact ⟨k,g,h,e.symm⟩
  · intro a b c p q
    let k := max a.1 (max b.1 c.1)
    have ha : a.1 ≤ k := by unfold k; solve_by_elim [le_max_of_le_left, le_max_of_le_right, le_refl]
    have hb : b.1 ≤ k := by unfold k; solve_by_elim [le_max_of_le_left, le_max_of_le_right, le_refl]
    have hc : c.1 ≤ k := by unfold k; solve_by_elim [le_max_of_le_left, le_max_of_le_right, le_refl]
    exact (C.sameAt a c ha hc).mpr (((C.sameAt a b ha hb).mp p).trans
      ((C.sameAt b c hb hc).mp q))

theorem tag_eq (a b : C.Tag) : C.tag a = C.tag b ↔ C.same a b := by
  let _ : Setoid C.Tag := ⟨C.same,C.equiv⟩
  exact ⟨fun h => @Quotient.exact _ _ a b h,Quot.sound⟩

theorem move {i k} (h : i ≤ k) x : C.ι k (C.j h x) = C.ι i x :=
  Quot.sound ⟨k,le_rfl,h,C.refl _ _⟩

theorem inj (i) : Function.Injective (C.ι i) := by
  intro x y h
  exact (C.emb (le_refl i)).injective ((C.sameAt ⟨i,x⟩ ⟨i,y⟩ le_rfl le_rfl).mp
    ((C.tag_eq _ _).mp h))

theorem edge_tag (a b : C.Tag) : C.edge (C.tag a) (C.tag b) ↔ C.later C.E a b := by
  refine ⟨?_,fun r => ⟨a,b,rfl,rfl,r⟩⟩
  rintro ⟨c,d,p,q,r⟩
  let k := max (max a.1 b.1) (max c.1 d.1)
  have ha : a.1 ≤ k := by unfold k; solve_by_elim [le_max_of_le_left, le_max_of_le_right, le_refl]
  have hb : b.1 ≤ k := by unfold k; solve_by_elim [le_max_of_le_left, le_max_of_le_right, le_refl]
  have hc : c.1 ≤ k := by unfold k; solve_by_elim [le_max_of_le_left, le_max_of_le_right, le_refl]
  have hd : d.1 ≤ k := by unfold k; solve_by_elim [le_max_of_le_left, le_max_of_le_right, le_refl]
  refine ⟨k,ha,hb,?_⟩
  rw [← (C.sameAt c a hc ha).mp ((C.tag_eq _ _).mp p),
      ← (C.sameAt d b hd hb).mp ((C.tag_eq _ _).mp q)]
  exact (C.atStage C.E C.mem_j c d hc hd).mp r

theorem edge_ι (i) (x y : C.M i) : C.edge (C.ι i x) (C.ι i y) ↔ C.E i x y := by
  have e := (C.edge_tag ⟨i,x⟩ ⟨i,y⟩).trans
    (C.atStage C.E C.mem_j ⟨i,x⟩ ⟨i,y⟩ le_rfl le_rfl)
  simpa only [C.refl,ι] using e

attribute [local instance] stageStr limitStr

theorem term {α : Type} (i) (t : L.Term α) (s : α → C.M i) :
    t.realize (C.ι i ∘ s) = C.ι i (t.realize s) := by
  cases t with
  | var => rfl
  | func f => exact nomatch f

theorem bounded {α : Type} {n} (p : L.BoundedFormula α n)
    (i) (s : α → C.M i) (v : Fin n → C.M i) :
    p.Realize (C.ι i ∘ s) (C.ι i ∘ v) ↔ p.Realize s v := by
  induction p generalizing i with
  | falsum => rfl
  | equal =>
    simp only [BoundedFormula.Realize, ← Sum.comp_elim, C.term, (C.inj i).eq_iff]
  | rel r ts =>
    simp only [BoundedFormula.Realize, ← Sum.comp_elim, C.term]
    exact C.edge_ι i _ _
  | imp _ _ a b => rw [BoundedFormula.Realize, a, b, BoundedFormula.Realize]
  | all p ih =>
    rw [BoundedFormula.realize_all, BoundedFormula.realize_all]
    constructor
    · intro f x
      apply (ih i s (Fin.snoc v x)).mp
      rw [Fin.comp_snoc]
      exact f _
    · intro f y
      obtain ⟨⟨l,z⟩,rfl⟩ := Quot.exists_rep y
      let k := max i l
      have h : i ≤ k := le_max_left _ _
      have g : l ≤ k := le_max_right _ _
      have t : p.all.Realize (C.j h ∘ s) (C.j h ∘ v) :=
        ((C.emb h).map_boundedFormula p.all s v).mpr (BoundedFormula.realize_all.mpr f)
      have e := (ih k (C.j h ∘ s) (Fin.snoc (C.j h ∘ v) (C.j g z))).mpr
        (BoundedFormula.realize_all.mp t _)
      have mv : C.ι k ∘ C.j h = C.ι i := funext (C.move h)
      rw [Fin.comp_snoc, ← Function.comp_assoc, ← Function.comp_assoc, mv, C.move] at e
      exact e

theorem elementary (i) : SetTheory.elementary (C.E i) C.edge (C.ι i) := by
  intro n p s
  have h := C.bounded p i s default
  rw [Unique.eq_default (C.ι i ∘ (default : Fin 0 → C.M i))] at h
  exact h.symm

theorem predecessors (i) (x : C.M i) (y : C.Limit) :
    C.edge y (C.ι i x) ↔
    ∃ (k : W.I) (h : i ≤ k) (z : C.M k), C.E k z (C.j h x) ∧ C.ι k z = y := by
  constructor
  · obtain ⟨⟨l,z⟩,rfl⟩ := Quot.exists_rep y
    intro r
    obtain ⟨k,g,h,e⟩ := (C.edge_tag ⟨l,z⟩ ⟨i,x⟩).mp r
    exact ⟨k,h,C.j g z,e,C.move g z⟩
  · rintro ⟨k,h,z,r,rfl⟩
    exact C.move h x ▸ (C.edge_ι k z (C.j h x)).mpr r

theorem transport {i k} (h : i ≤ k) (q : BinaryForm (Fin 0)) (x y : C.M i)
    (r : instanceRel (C.E i) q default x y) :
    instanceRel (C.E k) q default (C.j h x) (C.j h y) := by
  let s : Option (Option (Fin 0)) → C.M i :=
    fun a => a.elim y (fun b => b.elim x default)
  have e : C.j h ∘ s = fun a => a.elim (C.j h y) (fun b => b.elim (C.j h x) default) := by
    funext a
    rcases a with _|(_|b)
    · rfl
    · rfl
    · exact Fin.elim0 b
  have t : q.Realize (C.j h ∘ s) := ((C.emb h).map_formula q s).mpr r
  rw [e] at t
  exact t

end Branch

theorem branchTruth : Expected.branchTruth.{u} := by
  intro A _ R W C
  refine ⟨C.equiv,C.tag_eq,C.edge_tag,C.move,C.inj,C.elementary,?_⟩
  intro n p a k h
  refine Iff.trans ?_ (C.elementary k p (fun i => C.j (h i) (a i).2)).symm
  have e : C.tag ∘ a = C.ι k ∘ (fun i => C.j (h i) (a i).2) :=
    funext fun i => (C.move (h i) _).symm
  rw [e]

theorem branchObstruction : Expected.branchObstruction.{u} := by
  rintro A _ R W C ⟨m,h,a,_,mc,ac,_,r⟩
  refine ⟨m,a,mc,ac,fun i j e => ?_⟩
  have g := (h ((W.lt i j).mpr ((e _).mpr (.inr rfl)))).le
  have s := (C.edge_ι _ _ _).mpr (r i j e g)
  rw [C.move] at s
  exact s

namespace Clock
theorem inject (W : Clock R) : Function.Injective W.num :=
  fun _ _ e => W.val.injective (Subtype.ext e)
theorem cover (W : Clock R) {x} (h : R x W.o) : ∃ i, W.num i = x :=
  ⟨W.val.symm ⟨x,h⟩,congrArg Subtype.val (W.val.apply_symm_apply _)⟩
end Clock

namespace Clock
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "up" x:max => some x
local notation "up2" x:max => some (some x)
local notation "up3" x:max => some (some (some x))

private def pool {α : Type} (s i r t : α) : Form α :=
  Core.mem t i ⊔ Core.exist (Core.eval (up s) (up i) v0 ⊓ Core.mem (up t) v0) ⊔
    Core.exist (Core.exist (Core.eval (up2 r) v1 v0 ⊓
      (Core.mem (up2 t) v0 ⊔ Core.eq (up2 t) v0)))

private def Pool (R : A → A → Prop) (s i r t : A) :=
  (R t i ∨ ∃ z, graphValue R s i z ∧ R t z) ∨
    ∃ j z, graphValue R r j z ∧ (R t z ∨ t = z)

private theorem poolReal {α : Type} (s i r t : α) (v : α → A) :
    @Formula.Realize L A (Core.interpret R) α (pool s i r t) v ↔
      Pool R (v s) (v i) (v r) (v t) := by
  let _ := Core.interpret R
  simp only [pool, Pool, existClause, Formula.realize_sup, Formula.realize_inf,
    realEval, memReal, eqReal, Option.elim]

private def rule : BinaryForm (Fin 2) :=
  Core.exist (Core.functionGraph v2 v0 ⊓ exactSet
    (Core.mem v0 (up (up3 0)) ⊓ pool (up (up3 1)) v1 v3 v0) v1)

private theorem ruleReal (H : modelsZF R) {i r : A} (hr : graphOn R r i) (o s y : A) :
    instanceRel R rule ![o,s] r y ↔
    ∀ t, R t y ↔ R t o ∧ Pool R s i r t := by
  let _ := Core.interpret R
  simp only [instanceRel, Core.satisfies, rule, exactSet, existClause, univClause,
    Formula.realize_inf, Formula.realize_iff, poolReal, memReal, realGraph, Option.elim,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨?_,fun h => ⟨i,hr,h⟩⟩
  rintro ⟨d,hd,h⟩
  have e : d = i := extSet H fun t => (hd.1.1 t).trans (hr.1.1 t).symm
  subst d
  exact h

private theorem total (H : modelsZF R) {i r : A} (hr : graphOn R r i) (o s : A) :
    ∃! y, instanceRel R rule ![o,s] r y := by
  let p : Form (Option (Fin 3)) := pool (some 0) (some 1) (some 2) none
  obtain ⟨y,hy,_⟩ := exactSubset R H p ![s,i,r] o
  have spec (t) : R t y ↔ R t o ∧ Pool R s i r t :=
    (hy t).trans (and_congr_right fun _ => poolReal (some (0 : Fin 3)) (some 1)
      (some 2) none (fun j => j.elim t ![s,i,r]))
  exact ⟨y,(ruleReal H hr o s y).mpr spec, fun z hz =>
    extSet H fun t => ((ruleReal H hr o s z).mp hz t).trans (spec t).symm⟩

private theorem joinNat (H : modelsZF R) {o x y : A} (ho : leastInductive R o)
    (hx : R x o) (hy : R y o) : ∃ z, R z o ∧ ∀ t, R t z ↔ R t x ∨ R t y := by
  have ord := (omegaOrder R H o ho).2
  rcases (ord y hy).2.2.2.1 x hx with e|e|e
  · exact ⟨y,hy,fun t => ⟨Or.inr,fun h => h.elim ((ord y hy).1 _ e t) id⟩⟩
  · subst x
    exact ⟨y,hy,fun _ => or_self_iff.symm⟩
  · exact ⟨x,hx,fun t => ⟨Or.inl,fun h => h.elim id ((ord x hx).1 _ e t)⟩⟩

theorem dominate (H : modelsZF R) (s : W.I → W.I) (hs : W.Coded (W.num ∘ s)) :
    ∃ m : W.I → W.I, StrictMono m ∧ W.Coded (W.num ∘ m) ∧ ∀ i, s i ≤ m i ∧ i ≤ m i := by
  obtain ⟨g,hg,sg⟩ := hs
  have ho := W.omega
  have ord := omegaOrder R H W.o ho
  obtain ⟨z,hz,vz⟩ := ho.1.1
  obtain ⟨a,ha⟩ := (hg.1.1 z).mp hz
  obtain ⟨f,hf,_⟩ := (omegaRecursion R H W.o ho rule ![W.o,g] a
    (fun _ _ _ _ hr => total H hr _ _)).2.1
  have gv (i b) (hi : R i W.o) (hb : graphValue R g i b) : R b W.o := by
    obtain ⟨k,rfl⟩ := W.cover hi
    rw [(hg.1.2 _ hi).unique hb (sg k)]
    exact (W.val (s k)).property
  have eqn (i y b) (hi : R i W.o) (hy : graphValue R f i y) (hb : graphValue R g i b)
      (t) : R t y ↔ R t W.o ∧ ((R t i ∨ R t b) ∨
        ∃ j c, R j i ∧ graphValue R f j c ∧ (R t c ∨ t = c)) := by
    obtain ⟨y',hy',r,hr,e⟩ := hf.2 i hi
    have : y' = y := (hf.1.1.2 _ hi).unique hy' hy
    subst y'
    rcases e with ⟨vi,ey⟩|⟨_,e⟩
    · subst y
      have : i = z := voidEq H vi vz
      subst i
      have : b = a := (hg.1.2 z hz).unique hb ha
      subst b
      exact ⟨fun h => ⟨ord.1 a (gv z a hz ha) t h,.inl (.inr h)⟩,by
        rintro ⟨_,(h|h)|⟨j,_,h,_⟩⟩
        · exact (vz _ h).elim
        · exact h
        · exact (vz j h).elim⟩
    have gr := restrOn H hf.1 (ord.1 i hi) hr
    rw [(ruleReal H gr _ _ _).mp e t]
    apply and_congr_right
    intro _
    constructor
    · rintro ((h|⟨c,hc,h⟩)|⟨j,c,hc,h⟩)
      · exact .inl (.inl h)
      · rw [(hg.1.2 i hi).unique hc hb] at h
        exact .inl (.inr h)
      · have hj := (gr.1.1 j).mpr ⟨c,hc⟩
        obtain ⟨w,hw,p⟩ := hc
        exact .inr ⟨j,c,hj,⟨w,((hr w).mp hw).1,p⟩,h⟩
    · rintro ((h|h)|⟨j,c,hj,⟨w,hw,p⟩,h⟩)
      · exact .inl (.inl h)
      · exact .inl (.inr ⟨_,hb,h⟩)
      · exact .inr ⟨j,c,⟨w,(hr w).mpr ⟨hw,j,hj,c,p⟩,p⟩,h⟩
  have nat : ∀ i, R i W.o → ∀ y, graphValue R f i y → R y W.o := by
    let p : Form (Option (Fin 2)) :=
      Core.univ ((Core.eval (up2 0) v1 v0).imp (Core.mem v0 (up2 1)))
    refine indBy H ho (fun i => ∀ y, graphValue R f i y → R y W.o) p ![f,W.o] ?_ ?_ ?_
    · intro i
      let _ := Core.interpret R
      simp only [Core.satisfies,p,univClause,Formula.realize_imp,realEval,memReal,
        Option.elim,Matrix.cons_val_zero,Matrix.cons_val_one]
    · intro i vi y hy
      have : i = z := voidEq H vi vz
      subst i
      obtain ⟨c,hc,_,_,h⟩ := hf.2 z hz
      rw [(hf.1.1.2 _ hz).unique hy hc,(h.resolve_right (fun e => e.1 vz)).2]
      exact gv z a hz ha
    intro i k hi hk ih y hy
    have hko := closeNext H ho.1 hi hk
    obtain ⟨b,hb⟩ := (hg.1.1 k).mp hko
    obtain ⟨c,hc⟩ := (hf.1.1.1 i).mp hi
    obtain ⟨d,hd,nd⟩ := ho.1.2 c (ih c hc)
    obtain ⟨e,he,je⟩ := joinNat H ho hko (gv k b hko hb)
    obtain ⟨l,hl,jl⟩ := joinNat H ho he hd
    suffices y = l by rwa [this]
    apply extSet H
    intro t
    rw [eqn k y b hko hy hb,jl,je,nd]
    constructor
    · rintro ⟨ht,h|⟨j,w,hj,hw,h⟩⟩
      · exact .inl h
      rcases (hk j).mp hj with hji|rfl
      · obtain ⟨b',hb'⟩ := (hg.1.1 i).mp hi
        exact .inr (.inl ((eqn i c b' hi hc hb' t).mpr ⟨ht,.inr ⟨j,w,hji,hw,h⟩⟩))
      · rw [(hf.1.1.2 _ hi).unique hw hc] at h
        exact .inr h
    · intro h
      refine ⟨ord.1 l hl t ((jl t).mpr (h.imp (je t).mpr (nd t).mpr)),?_⟩
      exact h.imp_right fun e => ⟨i,c,(hk i).mpr (.inr rfl),hc,e⟩
  choose y hy using fun i => (hf.1.1.1 (W.num i)).mp (W.val i).property
  choose m hm using fun i => W.cover (nat _ (W.val i).property _ (hy i))
  have val (i) : graphValue R f (W.num i) (W.num (m i)) := (hm i).symm ▸ hy i
  have step (i t) := eqn _ _ _ (W.val i).property (val i) (sg i) t
  refine ⟨m,?_,⟨f,hf.1,val⟩,?_⟩
  · intro i j e
    exact (W.lt _ _).mpr ((step j _).mpr ⟨(W.val _).property,
      .inr ⟨_,_,(W.lt _ _).mp e,val i,.inr rfl⟩⟩)
  · intro i
    have no := (ord.2 _ (W.val (m i)).property).2.1
    exact ⟨le_of_not_gt fun e => no ((step i _).mpr ⟨(W.val _).property,
      .inl (.inr ((W.lt _ _).mp e))⟩),le_of_not_gt fun e =>
      no ((step i _).mpr ⟨(W.val _).property,.inl (.inl ((W.lt _ _).mp e))⟩)⟩
end Clock

namespace Branch
variable (C : Branch W)
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "u1" x:max => some x
local notation "u2" x:max => some (some x)
local notation "u3" x:max => some (some (some x))
local notation "u4" x:max => some (some (some (some x)))
local notation "u5" x:max => some (some (some (some (some x))))

private abbrev Quad (n : ℕ) := BinaryForm (Option (Option (Fin n)))
private def holds {n} (p : Quad n) (v : Fin n → A) (i k x y : A) :=
  Core.satisfies R p (fun a => a.elim y fun b => b.elim x fun c =>
    c.elim k fun d => d.elim i v)

private def app {α : Type} {n} (p : Quad n) (v : Fin n → α) (i k x y : α) :=
  Formula.relabel (fun a => a.elim y fun b => b.elim x fun c =>
    c.elim k fun d => d.elim i v) p

private theorem appReal {α : Type} {n} (p : Quad n) (v : Fin n → α)
    (i k x y : α) (s : α → A) :
    @Formula.Realize L A (Core.interpret R) α (app p v i k x y) s ↔
      holds (R := R) p (s ∘ v) (s i) (s k) (s x) (s y) := by
  let _ := Core.interpret R
  unfold app holds Core.satisfies
  rw [Formula.realize_relabel]
  apply iff_of_eq
  congr 1
  funext a
  rcases a with _|(_|(_|(_|a))) <;> rfl

private def liftGraph {n} (p : Quad n) : BinaryForm (Fin (n+3)) :=
  Core.exist (Core.exist (Core.exist
    (Core.eval (u5 0) v4 v2 ⊓ Core.eval (u5 (Fin.succ 0)) v4 v1 ⊓
     Core.eval (u5 (Fin.succ (Fin.succ 0))) v4 v0 ⊓
     app p (fun i => u5 i.succ.succ.succ) v2 v1 v0 v3)))

private theorem liftReal {n} (p : Quad n) (v : Fin n → A) (a b c t y : A) :
    instanceRel R (liftGraph p) (Fin.cons a (Fin.cons b (Fin.cons c v))) t y ↔
    ∃ i k x, graphValue R a t i ∧ graphValue R b t k ∧ graphValue R c t x ∧
      holds (R := R) p v i k x y := by
  let _ := Core.interpret R
  simp only [instanceRel,Core.satisfies,liftGraph,existClause,Formula.realize_inf,appReal,
    realEval,Option.elim,Fin.cons_zero,Fin.cons_succ,Function.comp_def,and_assoc]

private theorem liftCode (H : modelsZF R) {n} (p : Quad n) (v : Fin n → A)
    {i k x y : W.I → A} (hi : W.Coded i) (hk : W.Coded k) (hx : W.Coded x)
    (h : ∀ t z, holds (R := R) p v (i t) (k t) (x t) z ↔ z = y t) :
    W.Coded y := by
  obtain ⟨a,ga,ha⟩ := hi
  obtain ⟨b,gb,hb⟩ := hk
  obtain ⟨c,gc,hc⟩ := hx
  let u : Fin (n+3) → A := Fin.cons a (Fin.cons b (Fin.cons c v))
  have spec (t : W.I) (z) : instanceRel R (liftGraph p) u (W.num t) z ↔ z = y t := by
    rw [liftReal]
    refine ⟨?_,fun e => ⟨_,_,_,ha t,hb t,hc t,(h t _).mpr e⟩⟩
    rintro ⟨i',k',x',e,f,g,d⟩
    rw [(ga.1.2 _ (W.val t).property).unique e (ha t),
        (gb.1.2 _ (W.val t).property).unique f (hb t),
        (gc.1.2 _ (W.val t).property).unique g (hc t)] at d
    exact (h t _).mp d
  have tot (t) (ht : R t W.o) : ∃! z, instanceRel R (liftGraph p) u t z := by
    obtain ⟨l,rfl⟩ := W.cover ht
    exact ⟨_,(spec l _).mpr rfl,fun _ => (spec l _).mp⟩
  obtain ⟨g,hg,e⟩ := (exactGraph R H _ _ _ tot).exists
  exact ⟨g,hg,fun t => (e _ _).mpr ⟨(W.val t).property,(spec t _).mpr rfl⟩⟩

private def guardF {α : Type} (v : Fin C.n → α) (i x : α) :=
  Formula.relabel (fun a => a.elim x fun b => b.elim i v) C.dom

private theorem guardReal {α : Type} (v : Fin C.n → α) (i x : α) (s : α → A)
    (hv : ∀ j, s (v j) = C.params j) (k : W.I) (hi : s i = W.num k) :
    Core.truth R (C.guardF v i x) s ↔ s x ∈ C.S k := by
  let _ := Core.interpret R
  rw [← C.domain]
  unfold Core.truth guardF instanceRel Core.satisfies
  rw [Formula.realize_relabel]
  apply iff_of_eq
  congr 1
  funext a
  rcases a with _|(_|a)
  · rfl
  · exact hi
  · exact hv a

private def rankF (q : BinaryForm (Fin 0)) : Quad C.n :=
  C.guardF (fun i => u4 i) v2 v0 ⊓
    Core.translate (C.guardF (fun i => u5 i) v3 v0)
      (fun a => a.elim v0 (fun b => b.elim v1 Fin.elim0)) q

private theorem rankReal (q : BinaryForm (Fin 0)) (k : W.I) (x : C.M k) (y : A) :
    holds (R := R) (C.rankF q) C.params (W.num k) (W.num k) x.val y ↔
      ∃ hy : y ∈ C.S k, instanceRel (C.E k) q default x ⟨y,hy⟩ := by
  let _ := Core.interpret R
  let v : Option (Option (Option (Option (Fin C.n)))) → A :=
    fun a => a.elim y fun b => b.elim x.val fun c =>
      c.elim (W.num k) fun d => d.elim (W.num k) C.params
  have g := C.guardReal (fun i => u4 i) v2 v0 v (fun _ => rfl) k rfl
  have spec (hy : y ∈ C.S k) := interpretation R (C.S k)
    (C.guardF (fun i => u5 i) v3 v0)
    (fun a => a.elim v0 (fun b => b.elim v1 Fin.elim0)) q
    (fun a => a.elim ⟨y,hy⟩ (fun b => b.elim x default)) v
    (by rintro (_|(_|i)); · rfl
        · rfl
        · exact Fin.elim0 i)
    (fun t => C.guardReal (fun i => u5 i) v3 v0 (fun j => j.elim t v) (fun _ => rfl) k rfl)
  unfold holds Core.satisfies rankF
  rw [Formula.realize_inf]
  exact ⟨fun h => ⟨g.mp h.1,(spec _).mpr h.2⟩,
    fun ⟨hy,h⟩ => ⟨g.mpr hy,(spec hy).mp h⟩⟩

theorem codedLabels (H : modelsZF R) (q : BinaryForm (Fin 0))
    (ranks : ∀ i, Rank.ranks (C.E i) (instanceRel (C.E i) q default))
    (bad : C.Bad) : C.Labels := by
  obtain ⟨s,x,hs,hx,e⟩ := bad
  obtain ⟨m,hm,mc,dom⟩ := Clock.dominate H s hs
  let b (i) := C.j (dom i).1 (x i)
  have bc : W.Coded (fun i => (b i).val) :=
    liftCode H C.maps C.params hs mc hx (fun i => C.mapDef (dom i).1 (x i))
  choose a ha using fun i => ((ranks (m i)).1 (b i)).exists
  have ac : W.Coded (fun i => (a i).val) := by
    apply liftCode H (C.rankF q) C.params mc mc bc
    intro i y
    rw [Function.comp_apply,C.rankReal]
    constructor
    · rintro ⟨hy,h⟩
      exact congrArg Subtype.val (((ranks _).1 _).unique h (ha i))
    · rintro rfl
      exact ⟨(a i).property,ha i⟩
  refine ⟨m,hm,a,fun i => ⟨i,(dom i).2⟩,mc,ac,fun i => ((ranks _).2 _ _ (ha i)).1,?_⟩
  intro i j h g
  have t := C.transport g q _ _ (ha i)
  have r : C.E (m j) (b j) (C.j g (b i)) := by
    apply (C.edge_ι _ _ _).mp
    rw [C.move]
    unfold b
    rw [C.move,C.move]
    exact e i j h
  exact (((ranks _).2 _ _ t).2.1 _).mpr ⟨_,r,_,ha j,.inr rfl⟩

private def fixed : BinaryForm (Fin (C.n+2)) :=
  app C.maps (fun i => u2 i.succ.succ) (u2 0) (u2 (Fin.succ 0)) v1 v0

private def moving : BinaryForm (Fin (C.n+2)) :=
  app C.maps (fun i => u2 i.succ.succ) (u2 0) v1 (u2 (Fin.succ 0)) v0

private def args (i : W.I) (b : A) : Fin (C.n+2) → A :=
  Fin.cons (W.num i) (Fin.cons b C.params)

private theorem fixedReal {i k : W.I} (h : i ≤ k) (x : C.M i) (y : A) :
    instanceRel R C.fixed (C.args i (W.num k)) x.val y ↔ y = (C.j h x).val := by
  let _ := Core.interpret R
  simp only [instanceRel, Core.satisfies,fixed,args,appReal,Option.elim,
    Fin.cons_zero,Fin.cons_succ,Function.comp_def]
  exact C.mapDef h x y

private theorem movingReal {i k : W.I} (h : i ≤ k) (x : C.M i) (y : A) :
    instanceRel R C.moving (C.args i x.val) (W.num k) y ↔ y = (C.j h x).val := by
  let _ := Core.interpret R
  simp only [instanceRel, Core.satisfies,moving,args,appReal,Option.elim,
    Fin.cons_zero,Fin.cons_succ,Function.comp_def]
  exact C.mapDef h x y

private theorem tailSet (H : modelsZF R) (i : W.I) :
    ∃ I, ∀ t, R t I ↔ ∃ k, i ≤ k ∧ W.num k = t := by
  let p : Form (Option (Fin 1)) := (Core.mem none (some 0)).not
  obtain ⟨I,hI,_⟩ := exactSubset R H p ![W.num i] W.o
  refine ⟨I,fun t => ?_⟩
  let _ := Core.interpret R
  rw [hI]
  simp only [Core.satisfies,p,Formula.realize_not,memReal,Option.elim,Matrix.cons_val_zero]
  constructor
  · rintro ⟨ht,e⟩
    obtain ⟨k,rfl⟩ := W.cover ht
    exact ⟨k,le_of_not_gt fun l => e ((W.lt k i).mp l),rfl⟩
  · rintro ⟨k,h,rfl⟩
    exact ⟨(W.val k).property,fun e => (not_lt_of_ge h) ((W.lt k i).mpr e)⟩
end Branch

theorem branchDescent : Expected.branchDescent.{u} := by
  intro A _ R H W C Z
  obtain ⟨_,q,hq⟩ := rankRecursion.{u}
  exact ⟨C.codedLabels H q (fun i => (hq _ (Z i) default).2.2.1),branchObstruction C⟩

theorem branchSets : Expected.branchSets.{u} := by
  intro A _ R H W C i
  constructor
  · intro s sub k h
    have tot (x) (hx : R x s) : ∃! y, instanceRel R C.fixed (C.args i (W.num k)) x y := by
      let t : C.M i := ⟨x,sub x hx⟩
      exact ⟨_,(C.fixedReal h t _).mpr rfl,fun _ => (C.fixedReal h t _).mp⟩
    obtain ⟨f,hf,e⟩ := (exactGraph R H _ _ _ tot).exists
    exact ⟨f,hf,fun x hx => (e _ _).mpr ⟨hx,(C.fixedReal h x _).mpr rfl⟩⟩
  intro x
  obtain ⟨I,hI⟩ := Branch.tailSet H i
  have tot (t) (ht : R t I) : ∃! y, instanceRel R C.moving (C.args i x.val) t y := by
    obtain ⟨k,h,rfl⟩ := (hI t).mp ht
    exact ⟨_,(C.movingReal h x _).mpr rfl,fun _ => (C.movingReal h x _).mp⟩
  obtain ⟨B,hB⟩ := sumSet R H _ _ _ tot
  have reps (w) : R w B ↔ ∃ (k : W.I) (h : i ≤ k) (z : C.M k),
      C.E k z (C.j h x) ∧ kuratowski R (W.num k) z.val w := by
    rw [hB]
    constructor
    · rintro ⟨t,y,z,⟨ht,e⟩,a,d⟩
      obtain ⟨k,h,rfl⟩ := (hI _).mp ht
      rw [(C.movingReal h x _).mp e] at a
      exact ⟨k,h,⟨z,C.trans k _ (C.j h x).property z a⟩,a,d⟩
    · rintro ⟨k,h,z,a,d⟩
      exact ⟨_,_,_,⟨(hI _).mpr ⟨k,h,rfl⟩,(C.movingReal h x _).mpr rfl⟩,a,d⟩
  refine ⟨B,reps,fun y => ?_⟩
  rw [C.predecessors]
  constructor
  · rintro ⟨k,h,z,a,rfl⟩
    obtain ⟨w,d,_⟩ := pairExists R H (W.num k) z.val
    exact ⟨k,z,w,(reps w).mpr ⟨k,h,z,a,d⟩,d,rfl⟩
  · rintro ⟨k,z,w,b,d,rfl⟩
    obtain ⟨l,h,a,r,d'⟩ := (reps w).mp b
    obtain ⟨e,e'⟩ := (pairEquality R H _ _ _ _ _ _ d' d).mp rfl
    have : l = k := W.inject e
    subst l
    have : a = z := Subtype.ext e'
    subst a
    exact ⟨_,h,z,r,rfl⟩

end PC2D1.FND06.BranchLimit

namespace PC2D1.FND06.BranchLimit
variable {A : Type u} {R : A → A → Prop} {W : Clock R}
namespace CodedChain
variable (C : CodedChain W)

local instance stageStr (i) : L.Structure (C.M i) := Core.interpret (C.E i)
local instance limitStr : L.Structure C.Limit := Core.interpret C.edge
def emb {i k} (h : i ≤ k) :
    C.M i ↪ₑ[L] C.M k :=
  ⟨C.j h, fun _ p s => (C.elem h p s).symm⟩

theorem mem_j {i k} (h : i ≤ k) (x y : C.M i) :
    C.E k (C.j h x) (C.j h y) ↔ C.E i x y :=
  (C.elem h (Core.mem (0 : Fin 2) 1) ![x,y]).symm

theorem atStage (R : ∀ i, C.M i → C.M i → Prop)
    (e : ∀ {i k} (h : i ≤ k) x y, R k (C.j h x) (C.j h y) ↔ R i x y)
    (a b : C.Tag) {k} (h : a.1 ≤ k) (g : b.1 ≤ k) :
    C.later R a b ↔ R k (C.j h a.2) (C.j g b.2) := by
  refine ⟨?_,fun r => ⟨k,h,g,r⟩⟩
  rintro ⟨l,p,q,r⟩
  apply (e (le_max_left k l) _ _).mp
  simpa only [C.comp] using (e (le_max_right k l) _ _).mpr r

theorem sameAt (a b : C.Tag) {k} (h : a.1 ≤ k) (g : b.1 ≤ k) :
    C.same a b ↔ C.j h a.2 = C.j g b.2 :=
  C.atStage (fun _ => Eq) (fun h _ _ => (C.emb h).injective.eq_iff) a b h g

theorem equiv : Equivalence C.same := by
  constructor
  · exact fun a => ⟨_,le_rfl,le_rfl,rfl⟩
  · rintro a b ⟨k,h,g,e⟩
    exact ⟨k,g,h,e.symm⟩
  · intro a b c p q
    let k := max a.1 (max b.1 c.1)
    have ha : a.1 ≤ k := by unfold k; solve_by_elim [le_max_of_le_left, le_max_of_le_right, le_refl]
    have hb : b.1 ≤ k := by unfold k; solve_by_elim [le_max_of_le_left, le_max_of_le_right, le_refl]
    have hc : c.1 ≤ k := by unfold k; solve_by_elim [le_max_of_le_left, le_max_of_le_right, le_refl]
    exact (C.sameAt a c ha hc).mpr (((C.sameAt a b ha hb).mp p).trans
      ((C.sameAt b c hb hc).mp q))

theorem tag_eq (a b : C.Tag) : C.tag a = C.tag b ↔ C.same a b := by
  let _ : Setoid C.Tag := ⟨C.same,C.equiv⟩
  exact ⟨fun h => @Quotient.exact _ _ a b h,Quot.sound⟩

theorem move {i k} (h : i ≤ k) x : C.ι k (C.j h x) = C.ι i x :=
  Quot.sound ⟨k,le_rfl,h,C.refl _ _⟩

theorem inj (i) : Function.Injective (C.ι i) := by
  intro x y h
  exact (C.emb (le_refl i)).injective ((C.sameAt ⟨i,x⟩ ⟨i,y⟩ le_rfl le_rfl).mp
    ((C.tag_eq _ _).mp h))

theorem edge_tag (a b : C.Tag) : C.edge (C.tag a) (C.tag b) ↔ C.later C.E a b := by
  refine ⟨?_,fun r => ⟨a,b,rfl,rfl,r⟩⟩
  rintro ⟨c,d,p,q,r⟩
  let k := max (max a.1 b.1) (max c.1 d.1)
  have ha : a.1 ≤ k := by unfold k; solve_by_elim [le_max_of_le_left, le_max_of_le_right, le_refl]
  have hb : b.1 ≤ k := by unfold k; solve_by_elim [le_max_of_le_left, le_max_of_le_right, le_refl]
  have hc : c.1 ≤ k := by unfold k; solve_by_elim [le_max_of_le_left, le_max_of_le_right, le_refl]
  have hd : d.1 ≤ k := by unfold k; solve_by_elim [le_max_of_le_left, le_max_of_le_right, le_refl]
  refine ⟨k,ha,hb,?_⟩
  rw [← (C.sameAt c a hc ha).mp ((C.tag_eq _ _).mp p),
      ← (C.sameAt d b hd hb).mp ((C.tag_eq _ _).mp q)]
  exact (C.atStage C.E C.mem_j c d hc hd).mp r

theorem edge_ι (i) (x y : C.M i) : C.edge (C.ι i x) (C.ι i y) ↔ C.E i x y := by
  have e := (C.edge_tag ⟨i,x⟩ ⟨i,y⟩).trans
    (C.atStage C.E C.mem_j ⟨i,x⟩ ⟨i,y⟩ le_rfl le_rfl)
  simpa only [C.refl,ι] using e

attribute [local instance] stageStr limitStr

theorem term {α : Type} (i) (t : L.Term α) (s : α → C.M i) :
    t.realize (C.ι i ∘ s) = C.ι i (t.realize s) := by
  cases t with
  | var => rfl
  | func f => exact nomatch f

theorem bounded {α : Type} {n} (p : L.BoundedFormula α n)
    (i) (s : α → C.M i) (v : Fin n → C.M i) :
    p.Realize (C.ι i ∘ s) (C.ι i ∘ v) ↔ p.Realize s v := by
  induction p generalizing i with
  | falsum => rfl
  | equal =>
    simp only [BoundedFormula.Realize, ← Sum.comp_elim, C.term, (C.inj i).eq_iff]
  | rel r ts =>
    simp only [BoundedFormula.Realize, ← Sum.comp_elim, C.term]
    exact C.edge_ι i _ _
  | imp _ _ a b => rw [BoundedFormula.Realize, a, b, BoundedFormula.Realize]
  | all p ih =>
    rw [BoundedFormula.realize_all, BoundedFormula.realize_all]
    constructor
    · intro f x
      apply (ih i s (Fin.snoc v x)).mp
      rw [Fin.comp_snoc]
      exact f _
    · intro f y
      obtain ⟨⟨l,z⟩,rfl⟩ := Quot.exists_rep y
      let k := max i l
      have h : i ≤ k := le_max_left _ _
      have g : l ≤ k := le_max_right _ _
      have t : p.all.Realize (C.j h ∘ s) (C.j h ∘ v) :=
        ((C.emb h).map_boundedFormula p.all s v).mpr (BoundedFormula.realize_all.mpr f)
      have e := (ih k (C.j h ∘ s) (Fin.snoc (C.j h ∘ v) (C.j g z))).mpr
        (BoundedFormula.realize_all.mp t _)
      have mv : C.ι k ∘ C.j h = C.ι i := funext (C.move h)
      rw [Fin.comp_snoc, ← Function.comp_assoc, ← Function.comp_assoc, mv, C.move] at e
      exact e

theorem elementary (i) : SetTheory.elementary (C.E i) C.edge (C.ι i) := by
  intro n p s
  have h := C.bounded p i s default
  rw [Unique.eq_default (C.ι i ∘ (default : Fin 0 → C.M i))] at h
  exact h.symm

end CodedChain

theorem codedTruthLimit : Expected.codedTruthLimit.{u} := by
  intro A R W C
  refine ⟨C.equiv,C.tag_eq,C.edge_tag,C.move,C.inj,C.elementary,?_⟩
  intro n p a k h
  refine Iff.trans ?_ (C.elementary k p (fun i => C.j (h i) (a i).2)).symm
  have e : C.tag ∘ a = C.ι k ∘ (fun i => C.j (h i) (a i).2) :=
    funext fun i => (C.move (h i) _).symm
  rw [e]

end PC2D1.FND06.BranchLimit
