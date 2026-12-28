import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.D03_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.D03_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.D03_05

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal Set
universe u v
namespace JointFoundations.FND03
namespace Vaught
variable {L : Language.{u,v}} {T : L.Theory} {n : ℕ}

private theorem transport {M N : Type (max u v)} [L.Structure M] [L.Structure N]
    [Nonempty M] [Nonempty N] [M ⊨ T] [N ⊨ T] (e : M ≃[L] N) (a : Fin n → M) :
    T.typeOf (e ∘ a) = T.typeOf a := by
  refine SetLike.ext fun φ => ?_
  rw [Theory.CompleteType.mem_typeOf, Theory.CompleteType.mem_typeOf]
  exact e.toElementaryEmbedding.map_formula _ _

private theorem realizes (ht : T.IsComplete) (S : Theory.ModelType.{u,v,max u v} T)
    (hs : IsSaturated L S (ℵ₀ : Cardinal.{0})) (p : TypeSpace T n) :
    ∃ a : Fin n → S, T.typeOf a = p := by
  obtain ⟨P,a,rfl⟩ := T.exists_modelType_is_realized_in p
  obtain ⟨R,b,hR,_,hb⟩ := BF.Good.many hs a (SmallSat.emptyGood ht P S)
    (by simp [BF.Below, aleph0_pos])
  refine ⟨b, SetLike.ext fun φ => ?_⟩
  rw [Theory.CompleteType.mem_typeOf, Theory.CompleteType.mem_typeOf]
  exact (hR a b hb _).symm

private theorem finiteBase (ht : T.IsComplete) (S : Theory.ModelType.{u,v,max u v} T)
    (hs : IsSaturated L S (ℵ₀ : Cardinal.{0})) (A : Set S)
    (h : Finite (TypesOver L A n)) : Finite (TypeSpace T n) := by
  choose a ha using fun p : TypeSpace T n => realizes ht S hs p
  apply Finite.of_injective (fun p => (namedTheory L A).typeOf (a p))
  intro p q he
  rw [← ha p, ← ha q]
  refine SetLike.ext fun σ => ?_
  obtain ⟨φ,rfl⟩ := Formula.equivSentence.surjective σ
  have e := SetLike.ext_iff.mp he (Formula.equivSentence ((L.lhomWithConstants A).onFormula φ))
  simpa only [Theory.CompleteType.formula_mem_typeOf, LHom.realize_onFormula] using e

/-- Match the interpretations of the names before moving the tuple by saturation. -/
private theorem realizeNamed {S N : Type (max u v)} [L.Structure S] [Nonempty S]
    {A : Set S} [L.Structure N] [Nonempty N] [L[[A]].Structure N]
    [(L.lhomWithConstants A).IsExpansionOn N] [N ⊨ namedTheory L A]
    (hs : IsSaturated L S (ℵ₀ : Cardinal.{0})) (ha : BF.Below (ℵ₀ : Cardinal.{0}) A)
    (e : N ≃[L] S) (a : Fin n → S) :
    ∃ b : Fin n → N, (namedTheory L A).typeOf b = (namedTheory L A).typeOf a := by
  let f : A → S × S := fun i => (i.val, e (L.con i : N))
  have hg : BF.Good L (range f) := by
    intro k x y hxy φ
    choose i hi using hxy
    let z : Fin k → N := fun j => L.con (i j)
    have eq : e.toElementaryEmbedding ∘ z = y := funext fun j => congrArg Prod.snd (hi j)
    rw [← eq, e.toElementaryEmbedding.map_formula]
    apply (BF.named (L := L) (M := N) (A := A) z x _ φ).symm
    intro j
    exact ⟨i j, Prod.ext rfl (congrArg Prod.fst (hi j))⟩
  obtain ⟨R,c,hR,hr,hc⟩ := BF.Good.many hs a hg (ha.rng f)
  let b := e.symm ∘ c
  refine ⟨b, SetLike.ext fun σ => ?_⟩
  obtain ⟨φ,rfl⟩ := Formula.equivSentence.surjective σ
  rw [Theory.CompleteType.formula_mem_typeOf, Theory.CompleteType.formula_mem_typeOf]
  apply Iff.symm
  refine (namesToVariables (L := L) a default φ).symm.trans (Iff.trans ?_
    (namesToVariables (L := L) b default φ))
  refine Iff.trans ?_ (e.toElementaryEmbedding.map_formula _ _)
  apply hR.all
  rintro (i|i)
  · exact hr ⟨i,rfl⟩
  · change (a i, e (e.symm (c i))) ∈ R
    simpa using hc i

variable [Countable L.Symbols]

private theorem third (ht : T.IsComplete)
    (P S : Theory.ModelType.{u,v,max u v} T) (hp : IsAtomicModel T P)
    (cs : #S = ℵ₀) (hs : IsSaturated L S (ℵ₀ : Cardinal.{0}))
    (a : Fin n → S) (ha : ¬ IsIsolatedType (T.typeOf a)) :
    ∃ N : Theory.ModelType.{u,v,max u v} T, #N = ℵ₀ ∧
      ¬ Nonempty (N ≃[L] P) ∧ ¬ Nonempty (N ≃[L] S) := by
  let A := range a
  have : Finite A := Set.finite_range a
  have hA : BF.Below (ℵ₀ : Cardinal.{0}) A := by
    simp [BF.Below]
  have : Countable S := mk_le_aleph0_iff.mp cs.le
  have small : ∀ m, Countable (TypesOver L A m) := fun m =>
    Function.Surjective.countable (f := (namedTheory L A).typeOf (M := S) (α := Fin m))
      (hs.realizeTuple A hA m)
  have hi : Infinite S := aleph0_le_mk_iff.mp cs.ge
  obtain ⟨N,cn,_,hn⟩ :=
    (smallTheories.{max u v,v,0,0,max u v} (namedTheory L A)
      (completeTheory.isComplete _ _) (mk_le_aleph0 (α := L[[A]].Symbols))
      ⟨(inferInstance : S ⊨ namedTheory L A).bundled, hi⟩).2.2.2 small
  let := (L.lhomWithConstants A).reduct N
  have hN : N ⊨ T := by
    constructor
    intro σ hσ
    apply ((L.lhomWithConstants A).realize_onSentence N σ).mp
    apply Theory.realize_sentence_of_mem (namedTheory L A)
    exact ((L.lhomWithConstants A).realize_onSentence S σ).mpr (T.realize_sentence_of_mem hσ)
  have tr (e : N ≃[L] P) (b : Fin n → N) : T.typeOf (e ∘ b) = T.typeOf b := transport e b
  have rn (e : N ≃[L] S) (x : Fin n → S) :
      ∃ y : Fin n → N, (namedTheory L A).typeOf y = (namedTheory L A).typeOf x :=
    realizeNamed hs hA e x
  refine ⟨hN.bundled, cn, ?_, ?_⟩
  · rintro ⟨e⟩
    let b : Fin n → N := fun j => L.con (⟨a j,mem_range_self j⟩ : A)
    have hb : T.typeOf b = T.typeOf a := by
      refine SetLike.ext fun σ => ?_
      rw [Theory.CompleteType.mem_typeOf, Theory.CompleteType.mem_typeOf]
      exact BF.named (L := L) (A := A) b a (fun j => ⟨⟨a j,mem_range_self j⟩,rfl⟩) _
    apply ha
    rw [← hb, ← tr e b]
    exact hp _ _
  · rintro ⟨e⟩
    have hf : Finite (TypesOver L A n) := by
      apply (isolated_iff_finite_types _ _).mp
      intro q
      obtain ⟨x,rfl⟩ := hs.realizeTuple A hA n q
      obtain ⟨y,hy⟩ := rn e x
      rw [← hy]
      exact hn _ _
    exact ha ((isolated_iff_finite_types T n).mpr (finiteBase ht S hs A hf) _)

private theorem twoSmall (h : CompleteWithInfiniteModel T)
    (A B : Theory.ModelType.{u,v,max u v} T) (ca : #A = ℵ₀) (cb : #B = ℵ₀)
    (cover : ∀ M : Theory.ModelType.{u,v,max u v} T, #M = ℵ₀ →
      Nonempty (M ≃[L] A) ∨ Nonempty (M ≃[L] B)) (m : ℕ) :
    Countable (TypeSpace T m) := by
  have : Countable A := mk_le_aleph0_iff.mp ca.le
  have : Countable B := mk_le_aleph0_iff.mp cb.le
  apply Function.Surjective.countable (f := Sum.elim (T.typeOf (M := A) (α := Fin m))
    (T.typeOf (M := B) (α := Fin m)))
  intro p
  obtain ⟨M,c,x,rfl⟩ := countable_realization h p
  rcases cover M c with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · exact ⟨Sum.inl (e ∘ x), transport (T := T) e x⟩
  · exact ⟨Sum.inr (e ∘ x), transport (T := T) e x⟩

end Vaught

open Vaught

theorem vaughtNoTwo {L : Language.{u,v}} [Countable L.Symbols] (T : L.Theory)
    (ht : T.IsComplete) (A B : Theory.ModelType.{u,v,max u v} T)
    (ca : #A = ℵ₀) (cb : #B = ℵ₀) (ne : ¬ Nonempty (A ≃[L] B)) :
    ∃ C : Theory.ModelType.{u,v,max u v} T, #C = ℵ₀ ∧
      ¬ Nonempty (C ≃[L] A) ∧ ¬ Nonempty (C ≃[L] B) := by
  by_contra no
  have cover (M : Theory.ModelType.{u,v,max u v} T) (c : #M = ℵ₀) :
      Nonempty (M ≃[L] A) ∨ Nonempty (M ≃[L] B) := by
    by_cases h : Nonempty (M ≃[L] A)
    · exact .inl h
    · exact .inr (by_contra fun g => no ⟨M,c,h,g⟩)
  have h : CompleteWithInfiniteModel T := ⟨ht,A,aleph0_le_mk_iff.mp ca.ge⟩
  have small := twoSmall h A B ca cb cover
  have res := smallTheories.{u,v,max u v,0,max u v} T ht
    (mk_le_aleph0 (α := L.Symbols)) h.2
  obtain ⟨P,cp,_,hp⟩ := res.2.2.2 small
  obtain ⟨S,cs,hs⟩ := res.2.1.mp small
  have bad : ¬ ∀ n, ∀ p : TypeSpace T n, IsIsolatedType p :=
    fun allIso => ne (((engelerRyllNardzewskiSvenonius T h).1.mpr allIso).2 A B ca cb)
  obtain ⟨n,hn⟩ := not_forall.mp bad
  obtain ⟨p,hp'⟩ := not_forall.mp hn
  obtain ⟨a,rfl⟩ := realizes ht S hs p
  have diff (e : S ≃[L] P) : False := by
    apply hp'
    rw [← transport (T := T) e a]
    exact hp _ _
  obtain ⟨N,cn,np,ns⟩ := third ht P S hp cs hs a hp'
  rcases cover N cn with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩ <;>
    rcases cover P cp with ⟨⟨g⟩⟩ | ⟨⟨g⟩⟩ <;>
    rcases cover S cs with ⟨⟨k⟩⟩ | ⟨⟨k⟩⟩ <;>
    first | exact np ⟨g.symm.comp f⟩ | exact ns ⟨k.symm.comp f⟩ | exact diff (g.symm.comp k)

end JointFoundations.FND03
