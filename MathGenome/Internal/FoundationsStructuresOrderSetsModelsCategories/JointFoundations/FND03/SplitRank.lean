import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.SplitRank
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.FiniteArity
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.BranchCuts
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Compactness

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal
universe u v w z
namespace JointFoundations.FND03
open BranchCuts

variable {L : Language.{u,v}} {m n : ℕ}

def splitRankGE (φ : L.Formula (Fin m ⊕ Fin n)) {M : Type w} [L.Structure M]
    (P : (Fin m → M) → Prop) (k : ℕ) : Prop :=
  Specs.JointFoundations.FND03.splitRankGE_value φ P k

theorem splitRankDefinable (φ : L.Formula (Fin m ⊕ Fin n)) (k : ℕ)
    {α : Type z} (θ : L.Formula (Fin m ⊕ α)) :
    ∃ ψ : L.Formula α, ∀ (M : Type w) [L.Structure M] (c : α → M),
      ψ.Realize c ↔ splitRankGE φ (fun a => θ.Realize (Sum.elim a c)) k := by
  induction k generalizing α with
  | zero =>
    refine ⟨(θ.relabel Sum.swap).iExs (Fin m), fun M _ c => ?_⟩
    rw [Formula.realize_iExs, splitRankGE, Specs.JointFoundations.FND03.splitRankGE_value]
    apply exists_congr
    intro a
    rw [Formula.realize_relabel]
    exact iff_of_eq (congrArg θ.Realize (funext fun x => by cases x <;> rfl))
  | succ k ih =>
    let t : L.Formula (Fin m ⊕ (α ⊕ Fin n)) := θ.relabel (Sum.map id Sum.inl)
    let f : L.Formula (Fin m ⊕ (α ⊕ Fin n)) := φ.relabel (Sum.map id Sum.inr)
    obtain ⟨p,hp⟩ := ih (t ⊓ f)
    obtain ⟨q,hq⟩ := ih (t ⊓ f.not)
    refine ⟨(p ⊓ q).iExs (Fin n), fun M _ c => ?_⟩
    rw [Formula.realize_iExs, splitRankGE, Specs.JointFoundations.FND03.splitRankGE_value]
    apply exists_congr
    intro d
    have ht (a : Fin m → M) : t.Realize (Sum.elim a (Sum.elim c d)) ↔
        θ.Realize (Sum.elim a c) := by
      unfold t
      rw [Formula.realize_relabel]
      exact iff_of_eq (congrArg θ.Realize (funext fun x => by cases x <;> rfl))
    have hf (a : Fin m → M) : f.Realize (Sum.elim a (Sum.elim c d)) ↔
        φ.Realize (Sum.elim a d) := by
      unfold f
      rw [Formula.realize_relabel]
      exact iff_of_eq (congrArg φ.Realize (funext fun x => by cases x <;> rfl))
    simp only [Formula.realize_inf, hp, hq, Formula.realize_not, ht, hf, splitRankGE]

variable {μ : Cardinal.{z}}

private def stem (b : Branch μ) (i : Index μ) : Node μ :=
  ⟨i, fun j => b j.val⟩

private theorem finiteTree (φ : L.Formula (Fin m ⊕ Fin n)) {M : Type w}
    [L.Structure M] [Nonempty M] (s : Finset (Index μ)) (P : (Fin m → M) → Prop)
    (h : splitRankGE φ P s.card) :
    ∃ (a : Branch μ → Fin m → M) (d : Node μ → Fin n → M),
      ∀ b, P (a b) ∧ ∀ i ∈ s, φ.Realize (Sum.elim (a b) (d (stem b i))) ↔ b i = true := by
  classical
  induction s using Finset.induction_on_min generalizing P with
  | empty =>
    rw [Finset.card_empty, splitRankGE, Specs.JointFoundations.FND03.splitRankGE_value] at h
    obtain ⟨a,ha⟩ := h
    exact ⟨fun _ => a, Classical.arbitrary _, fun _ => ⟨ha, by simp⟩⟩
  | insert i s hi ih =>
    rw [Finset.card_insert_of_notMem (fun h => lt_irrefl i (hi i h)), splitRankGE,
      Specs.JointFoundations.FND03.splitRankGE_value] at h
    obtain ⟨e,hp,hq⟩ := h
    obtain ⟨a,d,ha⟩ := ih _ hp
    obtain ⟨a',d',ha'⟩ := ih _ hq
    refine ⟨fun b => if b i then a b else a' b,
      fun x => if h : i < x.1 then (if x.2 ⟨i,h⟩ then d x else d' x) else e, ?_⟩
    intro b
    constructor
    · dsimp only
      split
      · exact (ha b).1.1
      · exact (ha' b).1.1
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · cases hb : b j
      · simpa [stem,hb] using (ha' b).1.2
      · simpa [stem,hb] using (ha b).1.2
    · cases hb : b i
      · simpa [stem,hi j hj,hb] using (ha' b).2 j hj
      · simpa [stem,hi j hj,hb] using (ha b).2 j hj

private abbrev Labels (μ : Cardinal.{z}) (m n : ℕ) :=
  (Branch μ × Fin m) ⊕ (Node μ × Fin n)

private def signFormula (φ : L.Formula (Fin m ⊕ Fin n)) (b : Branch μ) (i : Index μ) :
    L.Formula (Labels μ m n) :=
  let f := φ.relabel (Sum.map (Prod.mk b) (Prod.mk (stem b i)))
  if b i then f else f.not

private theorem signRealize (φ : L.Formula (Fin m ⊕ Fin n)) (b : Branch μ) (i : Index μ)
    {M : Type w} [L.Structure M] (x : Labels μ m n → M) :
    (signFormula φ b i).Realize x ↔
      (φ.Realize (Sum.elim (fun j => x (.inl (b,j)))
        (fun j => x (.inr (stem b i,j)))) ↔ b i = true) := by
  have e : x ∘ Sum.map (Prod.mk b) (Prod.mk (stem b i)) =
      Sum.elim (fun j => x (.inl (b,j))) (fun j => x (.inr (stem b i,j))) := by
    funext j
    cases j <;> rfl
  cases hb : b i <;> simp [signFormula, hb, Formula.realize_relabel, e]

private theorem fullTree {T : L.Theory} (φ : L.Formula (Fin m ⊕ Fin n))
    (h : ∀ k : ℕ, ∃ (M : Theory.ModelType.{u,v,w} T) (P : (Fin m → M) → Prop),
      splitRankGE φ P k) (μ : Cardinal.{max u v}) :
    ∃ (M : Theory.ModelType.{u,v,max u v} T)
      (a : Branch μ → Fin m → M) (d : Node μ → Fin n → M),
      ∀ b i, φ.Realize (Sum.elim (a b) (d (stem b i))) ↔ b i = true := by
  classical
  let X := Labels μ m n
  let g := L.lhomWithConstants X
  let S (s : Finset (Index μ)) : L[[X]].Theory :=
    g.onTheory T ∪ {σ | ∃ (b : Branch μ) (i : Index μ), i ∈ s ∧
      Formula.equivSentence (signFormula φ b i) = σ}
  have mono : Monotone S := by
    intro s t hst σ hσ
    rcases hσ with hσ | ⟨b,i,hi,rfl⟩
    · exact .inl hσ
    · exact .inr ⟨b,i,hst hi,rfl⟩
  have hs : Theory.IsSatisfiable (⋃ s, S s) := by
    apply (Theory.isSatisfiable_directed_union_iff mono.directed_le).mpr
    intro s
    obtain ⟨M,P,hP⟩ := h s.card
    obtain ⟨a,d,ha⟩ := finiteTree φ s P hP
    let x : X → M := Sum.elim (Function.uncurry a) (Function.uncurry d)
    let := constantsOn.structure x
    have ht : M ⊨ g.onTheory T := (g.onTheory_model T).mpr M.is_model
    have : M ⊨ S s := by
      apply ht.union
      apply (Theory.model_iff _).mpr
      rintro _ ⟨b,i,hi,rfl⟩
      apply (Formula.realize_equivSentence M _).mpr
      exact (signRealize φ b i x).mpr ((ha b).2 i hi)
    exact Theory.Model.isSatisfiable M
  obtain ⟨N⟩ := hs
  let := g.reduct N
  have ht : N ⊨ T := by
    apply (g.onTheory_model T).mp
    apply (Theory.model_iff _).mpr
    intro σ hσ
    exact N.is_model.realize_of_mem σ (Set.mem_iUnion.mpr ⟨∅,.inl hσ⟩)
  let x (j : X) : N := L.con j
  refine ⟨Theory.ModelType.of T N, fun b j => x (.inl (b,j)),
    fun t j => x (.inr (t,j)), fun b i => ?_⟩
  apply (signRealize φ b i x).mp
  apply (Formula.realize_equivSentence N _).mp
  exact N.is_model.realize_of_mem _ (Set.mem_iUnion.mpr
    ⟨{i},.inr ⟨b,i,Finset.mem_singleton_self i,rfl⟩⟩)

private theorem sameSign (φ : L.Formula (Fin m ⊕ Fin n))
    {M : Type w} [L.Structure M] [Nonempty M] (A : Set M)
    (a a' : Fin m → M) (h : (namedTheory L A).typeOf a = (namedTheory L A).typeOf a')
    (d : Fin n → A) :
    φ.Realize (Sum.elim a (Subtype.val ∘ d)) ↔ φ.Realize (Sum.elim a' (Subtype.val ∘ d)) := by
  let ψ := localInstance φ d
  have test (x : Fin m → M) :
      φ.Realize (Sum.elim x (Subtype.val ∘ d)) ↔ ψ.Realize x := by
    have e : Sum.elim (Subtype.val : A → M) x ∘ Sum.elim Sum.inr (Sum.inl ∘ d) =
        Sum.elim x (Subtype.val ∘ d) := by
      funext j
      cases j <;> rfl
    rw [← e, ← Formula.realize_relabel]
    simpa only [ψ,localInstance,Equiv.apply_symm_apply] using!
      (namesToVariables (L := L) x default ψ)
  rw [test, test, ← Theory.CompleteType.formula_mem_typeOf (T := namedTheory L A),
    ← Theory.CompleteType.formula_mem_typeOf (T := namedTheory L A), h]

theorem splitRankBound {T : L.Theory} (hT : CompleteWithInfiniteModel T)
    (hs : Stable T) {m n : ℕ} (φ : L.Formula (Fin m ⊕ Fin n)) :
    ∃ k : ℕ, ∀ (M : Theory.ModelType.{u,v,w} T) (P : (Fin m → M) → Prop),
      ¬ splitRankGE φ P k := by
  classical
  by_contra! h
  obtain ⟨κ,hκ⟩ := hs
  have hk : ℵ₀ ≤ κ := by
    have ht := hκ.1
    simp only [lift_id] at ht
    exact (le_max_right _ _).trans ht
  obtain ⟨μ,_,_,hn,_,hb,_⟩ := exists_branchCuts κ hk
  obtain ⟨M,a,d,hd⟩ := fullTree φ h μ
  let A := Set.range (Function.uncurry d)
  have ha : #A ≤ κ := by
    refine (mk_range_le (f := Function.uncurry d)).trans ?_
    rw [mk_prod]
    simp only [lift_uzero, mk_fin, lift_natCast]
    exact (mul_le_mul' hn ((natCast_lt_aleph0 (n := n)).le.trans hk)).trans
      (Cardinal.mul_eq_self hk).le
  have bound : #(TypesOver L A m) ≤ κ := by
    simpa using hκ.finiteArity hT M A (by simpa using ha) m
  apply hb.not_ge
  refine le_trans (mk_le_of_injective (f := fun b => (namedTheory L A).typeOf (a b)) ?_) bound
  intro b c he
  by_contra hbc
  obtain ⟨i,hi,hmin⟩ := wellFounded_lt.has_min {j | b j ≠ c j}
    (not_forall.mp (fun e => hbc (funext e)))
  have eq : stem b i = stem c i := by
    unfold stem
    congr 1
    funext j
    by_contra hne
    exact hmin j.val hne j.property
  let y : Fin n → A := fun j => ⟨d (stem b i) j, ⟨(stem b i,j),rfl⟩⟩
  have hs' : φ.Realize (Sum.elim (a b) (d (stem b i))) ↔
      φ.Realize (Sum.elim (a c) (d (stem b i))) := sameSign φ A _ _ he y
  rw [hd, eq, hd] at hs'
  apply hi
  cases h1 : b i <;> cases h2 : c i <;> simp_all only [Bool.false_eq_true, iff_false,
    iff_true, not_true_eq_false]

end JointFoundations.FND03
