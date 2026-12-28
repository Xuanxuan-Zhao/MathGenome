import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Elimination
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.QE
import Mathlib.ModelTheory.Topology.Types

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Set
universe u v w a b

namespace JointFoundations.FND03
variable {L : Language.{u,v}} {T : L.Theory} {n : ℕ}

theorem modelCompleteOfQE (h : EliminatesQuantifiers T) : ModelComplete.{u,v,w} T := by
  intro M N f n p x
  obtain ⟨q,hq,e⟩ := h n p
  refine e.realize_iff.trans (Iff.trans ?_ e.realize_iff.symm)
  have H := hq.realize_embedding f (v := x) (xs := default)
  rwa [Subsingleton.elim (f ∘ (default : Fin 0 → M)) default] at H

private def locus (T : L.Theory) (p : TupleFormula L n) :=
  T.typesWith (Formula.equivSentence p)

private theorem atTuple {M : Theory.ModelType.{u,v,max u v} T} {x : Fin n → M}
    {p : TupleFormula L n} : T.typeOf x ∈ locus T p ↔ p.Realize x :=
  Theory.CompleteType.formula_mem_typeOf

private theorem negLoc (p : TupleFormula L n) : locus T p.not = (locus T p)ᶜ := by
  ext t
  obtain ⟨M,x,rfl⟩ := T.exists_modelType_is_realized_in t
  rw [mem_compl_iff, atTuple, atTuple, Formula.realize_not]

private theorem unionLoc (p q : TupleFormula L n) :
    locus T (p ⊔ q) = locus T p ∪ locus T q := by
  ext t
  obtain ⟨M,x,rfl⟩ := T.exists_modelType_is_realized_in t
  rw [mem_union, atTuple, atTuple, atTuple, Formula.realize_sup]

private theorem cover {S D : Set (T.CompleteType (Fin n))} (hc : IsCompact S)
    (h : ∀ t ∈ S, ∃ p : TupleFormula L n, p.IsQF ∧ locus T p ⊆ D ∧ t ∈ locus T p) :
    ∃ p : TupleFormula L n, p.IsQF ∧ locus T p ⊆ D ∧ S ⊆ locus T p := by
  let I := {p : TupleFormula L n // p.IsQF ∧ locus T p ⊆ D}
  have : Nonempty I := by
    refine ⟨⟨⊥, .falsum, ?_⟩⟩
    intro t ht
    obtain ⟨M,x,rfl⟩ := T.exists_modelType_is_realized_in t
    exact (Formula.realize_bot.mp (atTuple.mp ht)).elim
  suffices ∃ i : I, S ⊆ locus T i.val by
    obtain ⟨i,hi⟩ := this
    exact ⟨_,i.property.1,i.property.2,hi⟩
  apply hc.elim_directed_cover (fun i : I => locus T i.val)
    (fun _ => CompleteType.isOpen_typesWith _)
  · intro t ht
    obtain ⟨p,hp,hd,hm⟩ := h t ht
    exact mem_iUnion.mpr ⟨⟨p,hp,hd⟩,hm⟩
  · intro i j
    refine ⟨⟨i.val ⊔ j.val, i.property.1.sup j.property.1, ?_⟩, ?_, ?_⟩
    · rw [unionLoc]
      exact union_subset i.property.2 j.property.2
    · simp only [unionLoc, subset_union_left]
    · simp only [unionLoc, subset_union_right]

theorem eliminateDetermined (p : TupleFormula L n)
    (h : ∀ (M N : Theory.ModelType.{u,v,max u v} T) (x : Fin n → M) (y : Fin n → N),
      SameQF (L := L) x y → (p.Realize x ↔ p.Realize y)) :
    ∃ q : TupleFormula L n, q.IsQF ∧ (p ⇔[T] q) := by
  classical
  have hc : IsClopen (locus T p) := CompleteType.isClopen_typesWith _
  suffices ∃ q : TupleFormula L n, q.IsQF ∧ locus T q ⊆ locus T p ∧ locus T p ⊆ locus T q by
    obtain ⟨q,hq,h₁,h₂⟩ := this
    refine ⟨q,hq,?_⟩
    intro M x xs
    rw [Subsingleton.elim xs default, BoundedFormula.realize_iff]
    change p.Realize x ↔ q.Realize x
    rw [← atTuple, ← atTuple, Subset.antisymm h₁ h₂]
  apply cover hc.isClosed.isCompact
  intro t ht
  obtain ⟨M,x,rfl⟩ := T.exists_modelType_is_realized_in t
  have H : ∀ s ∈ (locus T p)ᶜ, ∃ q : TupleFormula L n, q.IsQF ∧
      locus T q ⊆ {T.typeOf x}ᶜ ∧ s ∈ locus T q := by
    intro s hs
    obtain ⟨N,y,rfl⟩ := T.exists_modelType_is_realized_in s
    have hn : ¬ SameQF (L := L) x y :=
      fun e => hs (atTuple.mpr ((h M N x y e).mp (atTuple.mp ht)))
    unfold SameQF at hn
    push Not at hn
    obtain ⟨q,hq,hd⟩ := hn
    rcases hd with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · refine ⟨q.not,hq.not,?_,atTuple.mpr hy⟩
      rintro _ hm rfl
      exact atTuple.mp hm hx
    · refine ⟨q,hq,?_,atTuple.mpr hy⟩
      rintro _ hm rfl
      exact hx (atTuple.mp hm)
  obtain ⟨q,hq,hd,hs⟩ := cover hc.compl.isClosed.isCompact H
  refine ⟨q.not,hq.not,?_,?_⟩
  · rw [negLoc]
    exact compl_subset_comm.mp hs
  · rw [negLoc]
    exact fun hm => hd hm rfl

theorem qeOfTypes (h : ∀ (M N : Theory.ModelType.{u,v,max u v} T) (n : ℕ)
    (x : Fin n → M) (y : Fin n → N), SameQF (L := L) x y →
    ∀ p : TupleFormula L n, p.Realize x ↔ p.Realize y) : EliminatesQuantifiers T :=
  fun n p => eliminateDetermined p fun M N x y e => h M N n x y e p

/-- The truth-table row at x, as a conjunction of signed atoms. -/
private theorem row {M N : Type (max u v)} [L.Structure M] [L.Structure N]
    (x : Fin n → M) (q : TupleFormula L n) (hq : q.IsQF) :
    ∃ s : List (TupleFormula L n), (∀ p ∈ s, IsLiteral p) ∧
      (∀ p ∈ s, p.Realize x) ∧
      ∀ y : Fin n → N, (∀ p ∈ s, p.Realize y) → (q.Realize x ↔ q.Realize y) := by
  induction hq with
  | falsum => exact ⟨[],by simp,by simp,fun _ _ => Iff.rfl⟩
  | @of_isAtomic p hp =>
    by_cases h : Formula.Realize p x
    · refine ⟨[p],by simpa using (show IsLiteral p from Or.inl hp),by simpa,?_⟩
      exact fun y hy => iff_of_true h (hy p (by simp))
    · refine ⟨[p.not],?_,by simpa,?_⟩
      · simp only [List.mem_singleton, forall_eq]
        exact Or.inr ⟨p,hp,rfl⟩
      exact fun y hy => iff_of_false h (hy p.not (by simp))
  | imp _ _ i j =>
    obtain ⟨s,hs,hx,he⟩ := i
    obtain ⟨t,ht,hy,hf⟩ := j
    refine ⟨s ++ t, ?_, ?_, fun y h => imp_congr (he y ?_) (hf y ?_)⟩
    · exact fun p hp => (List.mem_append.mp hp).elim (hs p) (ht p)
    · exact fun p hp => (List.mem_append.mp hp).elim (hx p) (hy p)
    · exact fun p hp => h p (List.mem_append_left _ hp)
    · exact fun p hp => h p (List.mem_append_right _ hp)

private abbrev Test (T : L.Theory) :=
  ∀ (M N : Theory.ModelType.{u,v,max u v} T) (n : ℕ)
    (x : Fin n → M) (y : Fin n → N), SameQF (L := L) x y →
    ∀ s : List (TupleFormula L (n+1)), (∀ p ∈ s, IsLiteral p) →
    ((∃ z : M, ∀ p ∈ s, p.Realize (Fin.snoc x z)) ↔
     (∃ z : N, ∀ p ∈ s, p.Realize (Fin.snoc y z)))

private theorem transfer (h : Test T) {M N : Theory.ModelType.{u,v,max u v} T}
    {x : Fin n → M} {y : Fin n → N} (e : SameQF (L := L) x y)
    {q : TupleFormula L (n+1)} (hq : q.IsQF) :
    (∃ z : M, q.Realize (Fin.snoc x z)) → ∃ z : N, q.Realize (Fin.snoc y z) := by
  rintro ⟨z,hz⟩
  obtain ⟨s,hs,hx,he⟩ := row (N := N) (Fin.snoc x z) q hq
  obtain ⟨w,hw⟩ := (h M N n x y e s hs).mp ⟨z,hx⟩
  exact ⟨w,(he _ hw).mp hz⟩


private theorem snocComp {M : Type*} {k : ℕ} (x : Fin n → M) (g : Fin k → Fin n) (z : M) :
    (Fin.snoc x z : Fin (n+1) → M) ∘
      (Fin.snoc (Fin.castSucc ∘ g) (Fin.last n) : Fin (k+1) → Fin (n+1)) =
      Fin.snoc (x ∘ g) z := by
  funext i
  cases i using Fin.lastCases <;> simp

private theorem agreeBounded (h : Test T) {k m : ℕ} (p : L.BoundedFormula (Fin k) m) :
    ∀ {n : ℕ} (f : Fin k → Fin n) (g : Fin m → Fin n)
      (M N : Theory.ModelType.{u,v,max u v} T) (x : Fin n → M) (y : Fin n → N),
      SameQF (L := L) x y →
      (p.Realize (x ∘ f) (x ∘ g) ↔ p.Realize (y ∘ f) (y ∘ g)) := by
  induction p with
  | falsum => intros; rfl
  | equal t s =>
    intro n f g M N x y e
    have H := e ((t.relabel (Sum.elim f g)).equal (s.relabel (Sum.elim f g)))
      (BoundedFormula.IsAtomic.equal _ _).isQF
    simpa only [Formula.realize_equal, Term.realize_relabel, Sum.comp_elim,
      BoundedFormula.Realize] using H
  | rel R ts =>
    intro n f g M N x y e
    have H := e (R.formula fun i => (ts i).relabel (Sum.elim f g))
      (BoundedFormula.IsAtomic.rel _ _).isQF
    simpa only [Formula.realize_rel, Term.realize_relabel, Sum.comp_elim,
      BoundedFormula.Realize] using H
  | imp _ _ i j =>
    intro n f g M N x y e
    exact imp_congr (i f g M N x y e) (j f g M N x y e)
  | @all m p ih =>
    intro n f g M N x y e
    let F := Fin.castSucc ∘ f
    let G : Fin (m+1) → Fin (n+1) := Fin.snoc (Fin.castSucc ∘ g) (Fin.last n)
    let r := Formula.relabel (Sum.elim F G) p.toFormula
    have hr (A : Theory.ModelType.{u,v,max u v} T) (a : Fin (n+1) → A) :
        r.Realize a ↔ p.Realize (a ∘ F) (a ∘ G) := by
      simp only [r,Formula.realize_relabel,BoundedFormula.realize_toFormula,
        Function.comp_assoc,Sum.elim_comp_inl,Sum.elim_comp_inr]
    obtain ⟨q,hq,hiff⟩ := eliminateDetermined (T := T) r (by
      intro A B a b hab
      rw [hr,hr]
      exact ih F G A B a b hab)
    have aux (A : Theory.ModelType.{u,v,max u v} T) (a : Fin n → A) :
        p.all.Realize (a ∘ f) (a ∘ g) ↔ ¬ ∃ z : A, Formula.Realize q.not (Fin.snoc a z) := by
      rw [BoundedFormula.realize_all, not_exists]
      apply forall_congr'
      intro z
      rw [Formula.realize_not, not_not, ← hiff.realize_iff, hr]
      have eq : (Fin.snoc a z : Fin (n+1) → A) ∘ F = a ∘ f := by
        funext i
        simp [F]
      rw [eq]
      rw [show (Fin.snoc a z : Fin (n+1) → A) ∘ G = _ from snocComp a g z]
    rw [aux,aux]
    exact not_congr ⟨transfer (M := M) (N := N) h e hq.not,
      transfer (M := N) (N := M) h (fun p hp => (e p hp).symm) hq.not⟩

theorem qeOfLiterals (h :
  ∀ (M N : Theory.ModelType.{u,v,max u v} T) (n : ℕ)
    (x : Fin n → M) (y : Fin n → N), SameQF (L := L) x y →
    ∀ s : List (TupleFormula L (n+1)), (∀ p ∈ s, IsLiteral p) →
    ((∃ z : M, ∀ p ∈ s, p.Realize (Fin.snoc x z)) ↔
     (∃ z : N, ∀ p ∈ s, p.Realize (Fin.snoc y z)))) : EliminatesQuantifiers T := by
  apply qeOfTypes
  intro M N n x y e p
  have H := agreeBounded h p id Fin.elim0 M N x y e
  rw [Subsingleton.elim (x ∘ Fin.elim0 : Fin 0 → M) default,
    Subsingleton.elim (y ∘ Fin.elim0 : Fin 0 → N) default] at H
  exact H

private theorem termRep {M : Type a} [L.Structure M] (x : Fin n → M)
    (z : Substructure.closure L (range x)) :
    ∃ t : L.Term (Fin n), t.realize x = z.val := by
  refine Substructure.closure_induction (p := fun a => ∃ t : L.Term (Fin n), t.realize x = a)
    z.property ?_ ?_
  · rintro _ ⟨i,rfl⟩
    exact ⟨.var i,rfl⟩
  · intro k f v hv
    change ∀ i, ∃ t : L.Term (Fin n), t.realize x = v i at hv
    choose ts ht using hv
    exact ⟨.func f ts, congrArg (funMap f) (funext ht)⟩

private def evalTerm {M : Type a} [L.Structure M] (x : Fin n → M)
    (t : L.Term (Fin n)) : Substructure.closure L (range x) :=
  ⟨t.realize x, t.realize_mem x fun i => Substructure.subset_closure (mem_range_self i)⟩

theorem generatedIso {M : Type a} {N : Type b} [L.Structure M] [L.Structure N]
    [Nonempty M] [Nonempty N] {n : ℕ} (x : Fin n → M) (y : Fin n → N)
    (h : SameQF (L := L) x y) :
    let A := Substructure.closure L (Set.range x)
    let B := Substructure.closure L (Set.range y)
    (Nonempty (L.Term (Fin n)) → Nonempty A ∧ Nonempty B ∧
      ∃ e : A ≃[L] B, ∀ i, (e ⟨x i, Substructure.subset_closure (Set.mem_range_self i)⟩ : N) = y i) ∧
    (IsEmpty (L.Term (Fin n)) → n = 0 ∧ IsEmpty A ∧ IsEmpty B ∧
      ∀ R : L.Relations 0, RelMap R (Fin.elim0 : Fin 0 → M) ↔ RelMap R (Fin.elim0 : Fin 0 → N)) := by
  classical
  intro A B
  have rel (k : ℕ) (R : L.Relations k) (ts : Fin k → L.Term (Fin n)) :
      RelMap R (fun i => (ts i).realize x) ↔ RelMap R (fun i => (ts i).realize y) := by
    simpa only [Formula.realize_rel] using
      h (R.formula ts) (BoundedFormula.IsAtomic.rel _ _).isQF
  constructor
  · rintro ⟨t⟩
    refine ⟨⟨evalTerm x t⟩,⟨evalTerm y t⟩,?_⟩
    have eq (s t : L.Term (Fin n)) : s.realize x = t.realize x ↔ s.realize y = t.realize y := by
      simpa only [Formula.realize_equal] using
        h (s.equal t) (BoundedFormula.IsAtomic.equal _ _).isQF
    choose r hr using termRep (L := L) x
    let f : A → B := fun a => evalTerm y (r a)
    have hf (a : A) (s : L.Term (Fin n)) (hs : s.realize x = a.val) :
        (f a).val = s.realize y := (eq (r a) s).mp ((hr a).trans hs.symm)
    have bij : Function.Bijective f := by
      constructor
      · intro a b hab
        apply Subtype.ext
        exact (hr a).symm.trans (((eq (r a) (r b)).mpr (congrArg Subtype.val hab)).trans (hr b))
      · intro b
        obtain ⟨s,hs⟩ := termRep y b
        exact ⟨evalTerm x s, Subtype.ext ((hf _ s rfl).trans hs)⟩
    let E : A ≃[L] B := {
      toEquiv := _root_.Equiv.ofBijective f bij
      map_fun' := by
        intro k F v
        apply Subtype.ext
        change (f (funMap F v)).val = funMap F (fun i => (f (v i)).val)
        apply hf _ (.func F (r ∘ v))
        exact congrArg (funMap F) (funext fun i => hr (v i))
      map_rel' := by
        intro k R v
        change RelMap R (fun i => (f (v i)).val) ↔ RelMap R (fun i => (v i).val)
        have H := (rel k R (r ∘ v)).symm
        simp only [Function.comp_apply,hr] at H
        exact H }
    exact ⟨E,fun i => hf _ (.var i) rfl⟩
  · intro ht
    refine ⟨?_,⟨fun a => ht.false (termRep x a).choose⟩,
      ⟨fun b => ht.false (termRep y b).choose⟩,?_⟩
    · cases n with
      | zero => rfl
      | succ k => exact (ht.false (.var 0)).elim
    · intro R
      have H := rel 0 R Fin.elim0
      rw [Subsingleton.elim (fun i : Fin 0 => (Fin.elim0 i : L.Term (Fin n)).realize x) (Fin.elim0 : Fin 0 → M),
          Subsingleton.elim (fun i : Fin 0 => (Fin.elim0 i : L.Term (Fin n)).realize y) (Fin.elim0 : Fin 0 → N)] at H
      exact H

end JointFoundations.FND03
