import Mathlib.Tactic.FinCases
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.StageElementarity

open JointFoundations.FND02 JointFoundations.FND02.Core FirstOrder.Language
universe u
namespace PC2D1.FND06.StageElementarity
open InternalIteration InternalEvaluation Reflection
variable {M : Type u} [Nonempty M] {E : M → M → Prop} {o t i j : M}
  {δ : TupleForm 4} {φ μ : TupleForm 6} {n : ℕ} {α : Type}

private def guardForm (δ : TupleForm 4) (n : ℕ) : Form (Option (Fin n ⊕ Fin 3)) :=
  Formula.relabel ![some (.inr 0), some (.inr 1), some (.inr 2), none] δ

private def test (E : M → M → Prop) (δ : TupleForm 4) (p : TupleForm n)
    (o t i : M) (x : Fin n → M) :=
  Core.satisfies E (Core.translate (guardForm δ n) Sum.inl p) (Sum.elim x ![o,t,i])

private theorem test_iff (uni : InternalEvaluation.Uniform E δ φ μ) (p : TupleForm n)
    (x : Fin n → Subtype (Domain E o t i)) :
    test E δ p o t i (Subtype.val ∘ x) ↔ Core.inside E (Domain E o t i) p x := by
  symm
  apply interpretation E (Domain E o t i) (guardForm δ n) Sum.inl p x
    (Sum.elim (Subtype.val ∘ x) ![o,t,i]) (fun _ => rfl)
  intro a
  let _ := Core.interpret E
  unfold truth guardForm
  refine Formula.realize_relabel.trans (Iff.trans ?_ (uni.1 o t i a))
  apply iff_of_eq
  unfold Core.satisfies
  congr 1
  funext k
  fin_cases k <;> rfl

private theorem testD (E : M → M → Prop) (δ : TupleForm 4) (p : TupleForm n)
    (o t : M) (i : α) (x : Fin n → α) :
    D E (fun s => test E δ p o t (s i) (s ∘ x)) := by
  refine ⟨Fin n ⊕ Fin 3,inferInstance,Core.translate (guardForm δ n) Sum.inl p,
    Sum.elim (Sum.inl ∘ x) ![.inr o,.inr t,.inl i],?_⟩
  intro s
  unfold test
  apply iff_of_eq
  congr 1
  funext k
  cases k with
  | inl => rfl
  | inr k => fin_cases k <;> rfl

private theorem tupleAll {R : (α → M) → (Fin n → M) → Prop}
    (h : ∀ {β : Type} (f : α → β) (g : Fin n → β),
      D E (fun s => R (s ∘ f) (s ∘ g))) :
    D E (fun s => ∀ x, R s x) := by
  induction n generalizing α with
  | zero =>
    exact (h id Fin.elim0).cong fun s => ⟨fun a x => Subsingleton.elim (s ∘ Fin.elim0) x ▸ a,
      fun a => a _⟩
  | succ n ih =>
    let Q := fun (s : α → M) (a : M) => ∀ x : Fin n → M, R s (Fin.cons a x)
    suffices d : D E (fun s => ∀ a, Q s a) by
      exact d.cong fun s => ⟨fun b x => by simpa using b (x 0) (Fin.tail x),
        fun b _ _ => b _⟩
    apply D.all (R := Q)
    apply ih (R := fun s x => R (s ∘ some) (Fin.cons (s none) x))
    intro β f g
    refine (h (f ∘ some) (Fin.cons (f none) g)).cong fun s => ?_
    apply iff_of_eq
    congr 1
    funext k
    cases k using Fin.cases <;> simp

private theorem eachD {R : Fin n → (α → M) → Prop} (h : ∀ k, D E (R k)) :
    D E (fun s => ∀ k, R k s) := by
  induction n with
  | zero =>
    have a := Classical.arbitrary M
    have d := (D.mem E () ()).sub (β := α) (fun _ => .inr a)
    exact (d.imp d).cong fun _ => ⟨fun _ k => k.elim0,fun _ => id⟩
  | succ n ih =>
    refine ((h 0).and (ih (R := fun k => R k.succ) (fun k => h k.succ))).cong ?_
    exact fun s => ⟨fun a k => Fin.cases a.1 a.2 k,fun a => ⟨a 0,fun k => a _⟩⟩

private theorem mapD (uni : InternalEvaluation.Uniform E δ φ μ)
    (o t : M) (i j x y : α) :
    D E (fun s => Map E o t (s i) (s j) (s x) (s y)) := by
  refine ⟨Fin 6,inferInstance,μ,![.inr o,.inr t,.inl i,.inl j,.inl x,.inl y],?_⟩
  intro v
  refine Iff.trans ?_ (uni.2.2 o t (v i) (v j) (v x) (v y))
  apply iff_of_eq
  congr 1
  funext z
  fin_cases z <;> rfl

private def Good (E : M → M → Prop) (δ : TupleForm 4) (p : TupleForm n)
    (o t i j : M) :=
  (∃ x y, Map E o t i j x y) ∧
  ∀ x y : Fin n → M, (∀ k, Map E o t i j (x k) (y k)) →
    (test E δ p o t i x ↔ test E δ p o t j y)

private theorem goodD (uni : InternalEvaluation.Uniform E δ φ μ)
    (p : TupleForm n) (o t : M) (i j : α) :
    D E (fun s => Good E δ p o t (s i) (s j)) := by
  unfold Good
  apply D.and
  · apply D.ex
    apply D.ex
    exact mapD uni o t _ _ _ _
  apply tupleAll
  intro β f g
  apply tupleAll
  intro γ l r
  apply D.imp
  · apply eachD
    intro k
    exact mapD uni o t (l (f i)) (l (f j)) (l (g k)) (r k)
  have a := testD E δ p o t (l (f i)) (l ∘ g)
  have b := testD E δ p o t (l (f j)) r
  exact ((a.imp b).and (b.imp a)).cong fun _ => ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩

omit [Nonempty M] in
private theorem endpoints {x y : M} (h : Map E o t i j x y) :
    Domain E o t i x ∧ Domain E o t j y := by
  obtain ⟨_,_,_,_,_,hx,hy,hd,_⟩ := h
  exact ⟨hd _ _ hx,hd _ _ hy⟩

private theorem edgeTruth (uni : InternalEvaluation.Uniform E δ φ μ) (p : TupleForm n)
    (edge : Elementary E o t i j) (x y : Fin n → M)
    (h : ∀ k, Map E o t i j (x k) (y k)) :
    test E δ p o t i x ↔ test E δ p o t j y := by
  obtain ⟨s,w,f,graph,el⟩ := edge
  let a : Fin n → Subtype (Domain E o t i) := fun k => ⟨x k,(endpoints (h k)).1⟩
  let b : Fin n → Subtype (Domain E o t j) := fun k => ⟨y k,(endpoints (h k)).2⟩
  have e : f ∘ a = b := funext fun k => (graph (a k) (b k)).mp (h k)
  have q := el p a
  have qb : Core.inside E (Domain E o t i) p a ↔ Core.inside E (Domain E o t j) p b :=
    Eq.mp (congrArg (fun v => Core.inside E (Domain E o t i) p a ↔ Core.inside E (Domain E o t j) p v) e) q
  exact (test_iff uni p a).trans (qb.trans (test_iff uni p b).symm)

private theorem propagate (Z : SetTheory.models E Core.ZFC)
    (uni : InternalEvaluation.Uniform E δ φ μ)
    (ev : ∀ a, Node E o t a → Evaluated E o t a)
    (ne : ∀ a, Node E o t a → Set.Nonempty (Domain E o t a))
    (edges : ∀ b a, Node E o t a → Link E t b a →
      Ancestor E o t b a ∧ Elementary E o t b a)
    (anc : Ancestor E o t i j) (p : TupleForm n) : Good E δ p o t i j := by
  let P := fun a => Good E δ p o t a j
  have dp : D E (fun s : Unit → M => P (s ())) :=
    (goodD uni p o t true false).sub (fun b => if b then .inl () else .inr j)
  obtain ⟨m,q,v,hq⟩ := one (P := P) dp
  have H : modelsZF E := fun σ h => Z σ (.inr h)
  obtain ⟨A,hA⟩ := (separationSemantics E q).mp (H _ (.inl (.inr ⟨m,q,rfl⟩))) o v
  have mem (a) : E a A ↔ E a o ∧ P a := (hA a).trans (and_congr_right fun _ => hq a)
  have ej := ev j anc.2.1
  have jj : Le E j j := .inr rfl
  apply ((mem i).mp (anc.2.2.2 A ?_ ?_)).2
  · obtain ⟨z,hz⟩ := ne j anc.2.1
    refine (mem j).mpr ⟨anc.2.1.1,⟨z,z,(ej.identity j jj z z).mpr ⟨hz,rfl⟩⟩,?_⟩
    intro x y h
    have e : x = y := funext fun k => ((ej.identity j jj _ _).mp (h k)).2
    rw [e]
  · intro b a ha _ l
    obtain ⟨_,⟨x,y,hxy⟩,truth⟩ := (mem a).mp ha
    obtain ⟨ba,edge⟩ := edges b a hxy.1.1 l
    have comp := ej.compose b a j jj ba hxy.1
    obtain ⟨z,hz⟩ := ne b ba.1
    obtain ⟨w,hw,_⟩ := (ev a ba.2.1).total b a (.inr rfl) ba z hz
    obtain ⟨u,hu,_⟩ := ej.total a j jj hxy.1 w (endpoints hw).2
    refine (mem b).mpr ⟨ba.1.1,⟨z,u,(comp z u).mpr ⟨w,hw,hu⟩⟩,?_⟩
    intro r s rs
    choose mid left right using fun k => (comp _ _).mp (rs k)
    exact (edgeTruth uni p edge r mid left).trans (truth mid s right)

theorem result_conditional : Expected.result.{u} := by
  intro V _ E Z o _ δ φ μ uni t d _ _ ev models edges i j anc
  have ne := fun a h => (models a h).1
  have total := (ev j anc.2.1).total i j (.inr rfl) anc
  let S : Set V := Domain E o t i
  let T : Set V := Domain E o t j
  have ex (x : S) : ∃ y : T, Map E o t i j x.val y.val := by
    obtain ⟨y,hy,_⟩ := total x.val x.property
    exact ⟨⟨y,(endpoints hy).2⟩,hy⟩
  choose f hf using ex
  refine ⟨ne i anc.1,ne j anc.2.1,f,?_,?_⟩
  · intro x y
    exact ⟨fun h => Subtype.ext ((total _ x.property).unique (hf x) h),
      fun h => h ▸ hf x⟩
  · intro n p x
    have h := (propagate Z uni ev ne edges anc p).2 (Subtype.val ∘ x)
      (Subtype.val ∘ (f ∘ x)) (fun k => hf (x k))
    exact (test_iff uni p x).symm.trans (h.trans (test_iff uni p (f ∘ x)))

end PC2D1.FND06.StageElementarity

theorem _root_.«PC2D1».«FND06».«StageElementarity».«result» : _root_.«PC2D1».«FND06».«StageElementarity».«Expected».«result» :=
  @_root_.«PC2D1».«FND06».«StageElementarity».«result_conditional»
