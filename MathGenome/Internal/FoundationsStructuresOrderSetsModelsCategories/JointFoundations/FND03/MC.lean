import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Elimination
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.MC
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.Finset.Sum

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Filter
universe u v w
namespace JointFoundations.FND03

variable {L : Language.{u,v}} {T : L.Theory}

private def Reflects (T : L.Theory) : Prop :=
  ∀ (M N : Theory.ModelType.{u,v,max u v w} T) (f : M ↪[L] N)
      (n m : ℕ) (p : L.Formula (Fin n ⊕ Fin m)), p.IsQF →
      ∀ x : Fin n → M,
        (∃ y : Fin m → N, p.Realize (Sum.elim (f ∘ x) y)) →
        ∃ y : Fin m → M, p.Realize (Sum.elim x y)

private theorem enumerate {A : Type*} [Nonempty A] (s : Finset A) :
    ∃ (n : ℕ) (x : Fin n → A) (r : A → Fin n), ∀ a ∈ s, x (r a) = a := by
  classical
  let a := Classical.arbitrary A
  let t := insert a s
  let e := Fintype.equivFin t
  refine ⟨_, fun i => (e.symm i).val,
    fun b => e (if h : b ∈ t then ⟨b,h⟩ else ⟨a, Finset.mem_insert_self ..⟩), ?_⟩
  intro b hb
  have ht : b ∈ t := Finset.mem_insert_of_mem hb
  simp [ht]

private theorem agree {A B : Type*} [L.Structure B] [DecidableEq A]
    (p : L.Formula A) (x y : A → B) (h : ∀ a ∈ p.freeVarFinset, x a = y a) :
    p.Realize x ↔ p.Realize y := by
  let z : p.freeVarFinset → B := fun i => x i
  exact (BoundedFormula.realize_restrictFreeVar (φ := p) (v := z) (f := id)
    (xs := default) x (fun _ => rfl)).symm.trans
    (BoundedFormula.realize_restrictFreeVar y (fun i => h i i.property))

variable (H : Reflects.{u,v,w} T) {M N : Theory.ModelType.{u,v,max u v w} T} (f : M ↪[L] N)
include H in
private theorem reflectNames (p : L.Formula (M ⊕ N)) (hq : p.IsQF)
    (hp : p.Realize (Sum.elim f id)) :
    ∃ g : N → M, p.Realize (Sum.elim id g) := by
  classical
  obtain ⟨n,x,r,hx⟩ := enumerate p.freeVarFinset.toLeft
  obtain ⟨m,y,s,hy⟩ := enumerate p.freeVarFinset.toRight
  let k := Sum.map r s
  have hq' : (p.relabel k).IsQF := hq.relabel (Sum.inl ∘ k)
  have ht : (p.relabel k).Realize (Sum.elim (f ∘ x) y) := by
    rw [Formula.realize_relabel]
    apply (agree p _ _ _).mpr hp
    rintro (a|b) ha
    · simp [k, hx a (Finset.mem_toLeft.mpr ha)]
    · simp [k, hy b (Finset.mem_toRight.mpr ha)]
  obtain ⟨z,hz⟩ := H M N f n m _ hq' x ⟨y,ht⟩
  rw [Formula.realize_relabel] at hz
  refine ⟨z ∘ s, (agree p _ _ ?_).mp hz⟩
  rintro (a|b) ha
  · simp [k, hx a (Finset.mem_toLeft.mpr ha)]
  · rfl

include H in
-- A finite intersection of diagram conditions is represented by a single conjunction.
private theorem diagramFilter :
    ∃ U : Ultrafilter (N → M), ∀ p : L.Formula (M ⊕ N), p.IsQF →
      p.Realize (Sum.elim f id) →
      ∀ᶠ g in U, p.Realize (Sum.elim id g) := by
  classical
  let S : Set (Set (N → M)) := {s | ∃ p : L.Formula (M ⊕ N), p.IsQF ∧
    p.Realize (Sum.elim f id) ∧ s = {g | p.Realize (Sum.elim id g)}}
  have closed (t : Finset (Set (N → M))) (ht : ↑t ⊆ S) : ⋂₀ (↑t : Set (Set (N → M))) ∈ S := by
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨⊤, .top, Formula.realize_top.mpr trivial, ?_⟩
      ext
      simp
    | @insert a t _ ih =>
      rw [Finset.coe_insert, Set.insert_subset_iff] at ht
      obtain ⟨p,hp,ep,rfl⟩ := ht.1
      obtain ⟨q,hq,eq,he⟩ := ih ht.2
      refine ⟨p ⊓ q, hp.inf hq, Formula.realize_inf.mpr ⟨ep,eq⟩, ?_⟩
      rw [Finset.coe_insert, Set.sInter_insert, he]
      ext
      simp
  have hn (t : Finset (Set (N → M))) (ht : ↑t ⊆ S) :
      (⋂₀ (↑t : Set (Set (N → M)))).Nonempty := by
    obtain ⟨p,hp,ep,he⟩ := closed t ht
    rw [he]
    exact reflectNames H f p hp ep
  obtain ⟨U,hU⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty S hn
  exact ⟨U, fun p hp ep => hU ⟨p,hp,ep,rfl⟩⟩

include H in
-- Evaluation embeds N into the ultrapower of M over the elementary diagonal.
private theorem extension :
    ∃ (P : Theory.ModelType.{u,v,max u v w} T) (j : N ↪[L] P) (d : M ↪ₑ[L] P),
      ∀ a, j (f a) = d a := by
  obtain ⟨U,hU⟩ := diagramFilter H f
  let A := fun _ : N → M => (M : Type _)
  let P := (U : Filter (N → M)).Product A
  have : P ⊨ T := by
    rw [Theory.model_iff]
    intro p hp
    exact (Ultraproduct.sentence_realize (M := A) (u := U) p).mpr
      (Eventually.of_forall fun _ => Theory.realize_sentence_of_mem T hp)
  let d : M ↪ₑ[L] P := {
    toFun := fun a => (fun _ : N → M => a : P)
    map_formula' := by
      intro n p x
      exact (Ultraproduct.realize_formula_cast (M := A) (u := U) p
        (fun i _ => x i)).trans (by
          exact ⟨fun h => h.exists.choose_spec, fun h => Eventually.of_forall (fun _ => h)⟩) }
  let j : N → P := fun b => (fun g : N → M => g b : P)
  have pos (p : L.Formula (M ⊕ N)) (hq : p.IsQF) (hp : p.Realize (Sum.elim f id)) :
      p.Realize (Sum.elim d j) := by
    let v : M ⊕ N → ∀ g, A g := fun i g => Sum.elim id g i
    have e : Sum.elim d j = fun i => (v i : P) := by funext i; cases i <;> rfl
    rw [e]
    exact (Ultraproduct.realize_formula_cast (M := A) (u := U) p v).mpr (hU p hq hp)
  have test (p : L.Formula (M ⊕ N)) (hq : p.IsQF) :
      p.Realize (Sum.elim d j) ↔ p.Realize (Sum.elim f id) := by
    refine ⟨fun h => ?_, pos p hq⟩
    by_contra hn
    exact (Formula.realize_not.mp (pos _ hq.not hn)) h
  let t : N → L.Term (M ⊕ N) := fun b => .var (.inr b)
  have eq (a b : L.Term (M ⊕ N)) :
      a.realize (Sum.elim d j) = b.realize (Sum.elim d j) ↔
      a.realize (Sum.elim f id) = b.realize (Sum.elim f id) := by
    simpa only [Formula.realize_equal] using test (a.equal b) (.of_isAtomic (.equal _ _))
  refine ⟨Theory.ModelType.of T P, ?_⟩
  refine ⟨{ toFun := j,
            inj' := ?_,
            map_fun' := ?_,
            map_rel' := ?_ }, d, ?_⟩
  · exact fun a b h => (eq (t a) (t b)).mp h
  · intro n F x
    exact (eq (t (funMap F x)) (.func F (t ∘ x))).mpr rfl
  · intro n R x
    have hr := test (R.formula (t ∘ x)) (.of_isAtomic (.rel _ _))
    rw [Formula.realize_rel, Formula.realize_rel] at hr
    exact hr
  · intro a
    exact (eq (t (f a)) (.var (.inl a))).mpr rfl

include H in
-- Each universal step needs just one extension, since the induction hypothesis
-- applies to the new embedding of N into P.
private theorem transfer {n k : ℕ} (p : L.BoundedFormula (Fin n) k)
    (x : Fin n → M) (y : Fin k → M) :
    p.Realize (f ∘ x) (f ∘ y) ↔ p.Realize x y := by
  induction p generalizing M N with
  | falsum => rfl
  | equal a b => exact (BoundedFormula.IsAtomic.equal a b).isQF.realize_embedding f
  | rel R ts => exact (BoundedFormula.IsAtomic.rel R ts).isQF.realize_embedding f
  | imp p q ih ik =>
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_imp, ih f x y, ik f x y]
  | all p ih =>
    constructor
    · intro h
      rw [BoundedFormula.realize_all] at h ⊢
      intro a
      apply (ih f x (Fin.snoc y a)).mp
      rw [Fin.comp_snoc]
      exact h _
    · intro h
      obtain ⟨P,j,d,hd⟩ := extension H f
      have he := (d.map_boundedFormula p.all x y).mpr h
      rw [BoundedFormula.realize_all] at he ⊢
      intro b
      apply (ih j (f ∘ x) (Fin.snoc (f ∘ y) b)).mp
      rw [Fin.comp_snoc, ← Function.comp_assoc, ← Function.comp_assoc,
        show j ∘ f = ⇑d from funext hd]
      exact he _

theorem modelComplete_iff_reflectsExistentials (T : L.Theory) :
    ModelComplete.{u,v,w} T ↔
    ∀ (M N : Theory.ModelType.{u,v,max u v w} T) (f : M ↪[L] N)
      (n m : ℕ) (p : L.Formula (Fin n ⊕ Fin m)), p.IsQF →
      ∀ x : Fin n → M,
        (∃ y : Fin m → N, p.Realize (Sum.elim (f ∘ x) y)) →
        ∃ y : Fin m → M, p.Realize (Sum.elim x y) := by
  constructor
  · intro h M N f n m p _ x hx
    exact Formula.realize_iExs.mp ((h M N f n (p.iExs (Fin m)) x).mp
      (Formula.realize_iExs.mpr hx))
  · intro h M N f n p x
    have ht := transfer h f p x default
    rw [Unique.eq_default (f ∘ (default : Fin 0 → M))] at ht
    exact ht

end JointFoundations.FND03
