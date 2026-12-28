import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.CommuteTypes
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.ImaginaryTransport
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.NoOrder
import Batteries.Tactic.OpenPrivate

open FirstOrder JointFoundations.FND03.Sorted
open private smallPattern from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.FiniteTests
universe u v w i j z
namespace JointFoundations.FND03.Imaginary
variable {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
  {X : Type i} {Y : Type j} {x : X → Kind L} {y : Y → Kind L}
  {A : Set (Point L M)}

private abbrev Defined (S : Set (Tuple M x)) :=
  ∃ ψ : Over Set.univ x, traceOver ψ = S

private lemma baseDefined (d : Over A x) : Defined (traceOver d) := by
  let r : Ren (L := signature L) (names A x) (names (Set.univ : Set (Point L M)) x) :=
    ⟨Sum.map id (fun c => ⟨c.val,trivial⟩), by rintro (i|c) <;> rfl⟩
  refine ⟨reindex r d, Set.ext fun a => ?_⟩
  unfold traceOver tupleType
  simp only [Set.mem_ofPred_eq]
  apply reindex_holds
  rintro (i|c) <;> exact HEq.rfl

private lemma leftDefined (φ : Over A (Sum.elim x y)) (b : Tuple M y) :
    Defined {a | matrix φ a b} := by
  let r : Ren (L := signature L) (names A (Sum.elim x y)) (names (Set.univ : Set (Point L M)) x) :=
    ⟨Sum.elim (Sum.elim Sum.inl (fun j => .inr ⟨⟨_, b j⟩,trivial⟩))
      (fun c => .inr ⟨c.val,trivial⟩), by rintro ((i|j)|c) <;> rfl⟩
  refine ⟨reindex r φ, Set.ext fun a => ?_⟩
  simp only [matrix, traceOver, tupleType, Set.mem_ofPred_eq]
  apply reindex_holds
  rintro ((i|j)|c) <;> exact HEq.rfl

private lemma rightDefined (φ : Over A (Sum.elim x y)) (a : Tuple M x) :
    Defined {b | matrix φ a b} := by
  let r : Ren (L := signature L) (names A (Sum.elim x y)) (names (Set.univ : Set (Point L M)) y) :=
    ⟨Sum.elim (Sum.elim (fun i => .inr ⟨⟨_, a i⟩,trivial⟩) Sum.inl)
      (fun c => .inr ⟨c.val,trivial⟩), by rintro ((i|j)|c) <;> rfl⟩
  refine ⟨reindex r φ, Set.ext fun b => ?_⟩
  simp only [matrix, traceOver, tupleType, Set.mem_ofPred_eq]
  apply reindex_holds
  rintro ((i|j)|c) <;> exact HEq.rfl

variable {p : Set (Over (Set.univ : Set (Point L M)) x)}
/-- For any global presentation of a definable set, membership by trace
agrees with syntactic membership in the complete type. -/
theorem trace_mem_iff (hp : complete Set.univ x p) (ψ : Over Set.univ x) :
    traceOver ψ ∈ traces p ↔ ψ ∈ p := by
  refine ⟨?_,fun h => ⟨ψ,h,rfl⟩⟩
  rintro ⟨θ,hθ,e⟩
  suffices h : consistent Set.univ x (insert ψ p) from
    hp.2 _ (Set.subset_insert _ _) h (Set.mem_insert _ _)
  intro F hF hsub
  obtain ⟨a,ha⟩ := hp.1 (insert θ (F ∩ p)) ((hF.inter_of_left _).insert _)
    (Set.insert_subset hθ Set.inter_subset_right)
  refine ⟨a,fun φ hφ => ?_⟩
  rcases hsub hφ with rfl | h
  · change a ∈ traceOver φ
    rw [← e]
    exact ha (Set.mem_insert _ _)
  · exact ha (Set.mem_insert_of_mem _ ⟨hφ,h⟩)


private lemma decision (hp : complete Set.univ x p) (S : Set (Tuple M x)) (hs : Defined S) :
    ∃ F : Set (Over Set.univ x), F.Finite ∧ F ⊆ p ∧
      ∀ a, F ⊆ tupleType Set.univ x a → (a ∈ S ↔ S ∈ traces p) := by
  by_cases h : S ∈ traces p
  · obtain ⟨ψ,hψ,e⟩ := id h
    exact ⟨{ψ}, Set.finite_singleton _, Set.singleton_subset_iff.mpr hψ,
      fun a ha => iff_of_true (e ▸ show a ∈ traceOver ψ from ha (Set.mem_singleton ψ)) h⟩
  obtain ⟨ψ,rfl⟩ := hs
  have hn : ¬ consistent Set.univ x (insert ψ p) := fun hc =>
    h ⟨ψ,hp.2 _ (Set.subset_insert _ _) hc (Set.mem_insert _ _),rfl⟩
  unfold consistent at hn
  push Not at hn
  obtain ⟨F,hF,hsub,hno⟩ := hn
  refine ⟨F ∩ p,hF.inter_of_left _,Set.inter_subset_right, fun a ha => iff_of_false ?_ h⟩
  intro he
  apply hno a
  intro θ hθ
  rcases hsub hθ with rfl | ht
  · exact he
  · exact ha ⟨hθ,ht⟩

private lemma decisions (hp : complete Set.univ x p) {I : Type z} [Finite I]
    (S : I → Set (Tuple M x)) (hs : ∀ i, Defined (S i)) :
    ∃ a, ∀ i, a ∈ S i ↔ S i ∈ traces p := by
  choose F hf hsub h using fun i => decision hp _ (hs i)
  obtain ⟨a,ha⟩ := hp.1 (⋃ i, F i) (Set.finite_iUnion hf) (Set.iUnion_subset hsub)
  exact ⟨a,fun i => h i a ((Set.subset_iUnion F i).trans ha)⟩

private lemma triangle {B C : Type*} (R : B → C → Prop)
    (D : Set B) (E : Set C) (P Q : Prop)
    (row : ∀ n, ∀ b : Fin n → C, ∃ a, (a ∈ D ↔ P) ∧ ∀ j, R a (b j) ↔ b j ∈ E)
    (col : ∀ n, ∀ a : Fin n → B, ∃ b, (b ∈ E ↔ Q) ∧ ∀ i, R (a i) b ↔ a i ∈ D)
    (n : ℕ) :
    ∃ (a : Fin n → B) (b : Fin n → C), (∀ i, a i ∈ D ↔ P) ∧ (∀ j, b j ∈ E ↔ Q) ∧
      ∀ i j, R (a i) (b j) ↔ if i < j then P else Q := by
  induction n with
  | zero => exact ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨a,b,ha,hb,h⟩ := ih
    obtain ⟨v,hv,hc⟩ := col n a
    let b' : Fin (n+1) → C := Fin.snoc b v
    have hb' : ∀ j, b' j ∈ E ↔ Q := by
      intro j
      cases j using Fin.lastCases with
      | last => simpa [b'] using hv
      | cast i => simpa [b'] using hb i
    obtain ⟨u,hu,hr⟩ := row _ b'
    refine ⟨Fin.snoc a u,b',?_,hb',?_⟩
    · intro i
      cases i using Fin.lastCases with
      | last => simpa using hu
      | cast j => simpa using ha j
    intro i j
    cases i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, ite_eq_right (not_lt_of_ge (Fin.le_last j))]
      exact (hr j).trans (hb' j)
    | cast i =>
      rw [Fin.snoc_castSucc]
      cases j using Fin.lastCases with
      | last => simpa [b'] using (hc i).trans (ha i)
      | cast j => simpa [b'] using h i j

private lemma rows (hp : complete Set.univ x p) (D : Over A x) (E : Over A y)
    (R : Tuple M x → Tuple M y → Prop)
    (hd : ∀ b, Defined {a | R a b})
    (he : ∀ b, b ∈ traceOver E ↔ {a | R a b} ∈ traces p)
    (n : ℕ) (b : Fin n → Tuple M y) :
    ∃ a, (a ∈ traceOver D ↔ traceOver D ∈ traces p) ∧ ∀ j, R a (b j) ↔ b j ∈ traceOver E := by
  let S : Option (Fin n) → Set (Tuple M x)
    | none => traceOver D
    | some j => {a | R a (b j)}
  obtain ⟨a,ha⟩ := decisions hp S (by rintro (_|j); exact baseDefined D; exact hd _)
  exact ⟨a,ha none,fun j => (ha (some j)).trans (he _).symm⟩

-- Take representatives of each diagonal entry. For a mixed entry use
-- the row representatives for x and the parameters, the column ones for y.
private lemma realMatrix (φ : Over A (Sum.elim x y)) :
    ∃ (m : ℕ) (ψ : L.Formula (Fin m ⊕ Fin m)),
      ∀ n (a : Fin n → Tuple M x) (b : Fin n → Tuple M y),
      ∃ c : Fin n → Fin m → M, ∀ i j,
        ψ.Realize (Sum.elim (c i) (c j)) ↔ matrix φ (a i) (b j) := by
  classical
  let τ := names A (Sum.elim x y)
  let col : (X ⊕ Y) ⊕ A → Bool := Sum.elim (Sum.elim (fun _ => false)
    (fun _ => true)) (fun _ => false)
  let q := pull φ
  let e := Fintype.equivFin q.freeVarFinset
  let r (k : q.freeVarFinset) := if col k.val.1 then Sum.inr (e k) else Sum.inl (e k)
  refine ⟨_, q.restrictFreeVar r, ?_⟩
  intro n a b
  let t (i j : Fin n) : Tuple M τ
    | .inl k => combine (a i) (b j) k
    | .inr c => c.val.2
  choose d hd using fun i => representatives τ (t i i)
  let c (i : Fin n) := d i ∘ Subtype.val ∘ e.symm
  refine ⟨c, fun i j => ?_⟩
  let v : Slots τ → M := fun k => if col k.1 then d j k else d i k
  have hv : assemble τ v = t i j := by
    funext k
    rcases k with (k|k)|k
    · exact congrFun (hd i) (.inl (.inl k))
    · exact congrFun (hd j) (.inl (.inr k))
    · exact congrFun (hd i) (.inr k)
  have E : Language.Formula.Realize (q.restrictFreeVar r) (Sum.elim (c i) (c j)) ↔
      q.Realize v := by
    apply Language.BoundedFormula.realize_restrictFreeVar
    intro k
    cases h : col k.val.1 <;> simp [r,c,v,h]
  refine E.trans ((pull_ok φ v).trans ?_)
  rw [hv]
  simp only [matrix, traceOver, tupleType, Set.mem_ofPred_eq, iff_iff_eq]
  apply congrArg (Holds (expansion L M) φ)
  funext k
  cases k <;> rfl

theorem commuteTypes {T : L.Theory} (hT : CompleteWithInfiniteModel T) (hs : Stable T)
    (M : Language.Theory.ModelType.{u,v,w} T) {X : Type i} {Y : Type j}
    {x : X → Kind L} {y : Y → Kind L} (A : Set (Point L M))
    (p : Set (Over (Set.univ : Set (Point L M)) x))
    (q : Set (Over (Set.univ : Set (Point L M)) y))
    (hp : complete Set.univ x p) (hq : complete Set.univ y q) (φ : Over A (Sum.elim x y))
    (dp : Over A y) (dq : Over A x)
    (h₁ : ∀ b, b ∈ traceOver dp ↔ {a | matrix φ a b} ∈ traces p)
    (h₂ : ∀ a, a ∈ traceOver dq ↔ {b | matrix φ a b} ∈ traces q) :
    traceOver dp ∈ traces q ↔ traceOver dq ∈ traces p := by
  obtain ⟨m,ψ,hψ⟩ := realMatrix φ
  have patterns (n : ℕ) :
      ∃ c : Fin n → Fin m → M, ∀ i j, ψ.Realize (Sum.elim (c i) (c j)) ↔
        if i < j then traceOver dq ∈ traces p else traceOver dp ∈ traces q := by
    obtain ⟨a,b,_,_,hab⟩ := triangle (matrix φ) _ _ _ _
      (rows hp dq dp (matrix φ) (leftDefined φ) h₁)
      (rows hq dp dq (fun b a => matrix φ a b) (rightDefined φ) h₂) n
    obtain ⟨c,hc⟩ := hψ n a b
    exact ⟨c,fun i j => (hc i j).trans (hab i j)⟩
  constructor
  · intro hd
    by_contra hn
    apply (stable_iff_noOrder hT).mp hs ψ.not
    intro n
    obtain ⟨c,hc⟩ := patterns n
    apply smallPattern ψ.not M c c
    intro i j
    rw [Language.Formula.realize_not, hc]
    simp [hd,hn]
  · intro hd
    by_contra hn
    apply (stable_iff_noOrder hT).mp hs ψ
    intro n
    obtain ⟨c,hc⟩ := patterns n
    apply smallPattern ψ M c c
    intro i j
    rw [hc]
    simp [hd,hn]

end JointFoundations.FND03.Imaginary
