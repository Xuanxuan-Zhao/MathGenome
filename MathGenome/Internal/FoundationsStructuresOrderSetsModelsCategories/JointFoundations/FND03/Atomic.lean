import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.TypeSpace
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Atomic

open FirstOrder FirstOrder.Language
universe u v w z
namespace JointFoundations.FND03

variable {L : Language.{u,v}} {T : L.Theory}
  {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T]
  {N : Type z} [L.Structure N] [Nonempty N] [N ⊨ T]

private theorem transfer (ht : T.IsComplete) {n : ℕ} (φ : L.Formula (Fin n)) :
    (∃ a : Fin n → M, φ.Realize a) ↔ ∃ b : Fin n → N, φ.Realize b := by
  let σ : L.Sentence := (φ.relabel (Sum.inr : Fin n → Empty ⊕ Fin n)).iExs (Fin n)
  have h := (ht.realize_sentence_iff σ M).trans (ht.realize_sentence_iff σ N).symm
  simpa only [σ, Sentence.Realize, Formula.realize_iExs, Formula.realize_relabel,
    Sum.elim_comp_inr] using h

theorem atomic_dense :
  ∀ {L : Language.{u,v}} {T : L.Theory} (_ : T.IsComplete)
    {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T],
    IsAtomicModel T M → ∀ n : ℕ, Dense {p : TypeSpace T n | IsIsolatedType p} := by
  intro L T ht M _ _ _ ha n
  apply dense_iff_inter_open.mpr
  rintro U ho ⟨p, hp⟩
  obtain ⟨_, ⟨φ, rfl⟩, hφ, hs⟩ := (typeBasic_basis T n).exists_subset_of_mem_open hp ho
  obtain ⟨A, a, rfl⟩ := T.exists_modelType_is_realized_in p
  obtain ⟨b, hb⟩ := (transfer (M := A) (N := M) ht φ).mp
    ⟨a, (typeOf_mem_typeBasic T a φ).mp hφ⟩
  exact ⟨T.typeOf b, hs ((typeOf_mem_typeBasic T b φ).mpr hb), ha n b⟩

private structure Stage (L : Language.{u,v}) (M : Type w) (N : Type z)
    [L.Structure M] [L.Structure N] where
  n : ℕ
  a : Fin n → M
  b : Fin n → N
  agree : ∀ φ : L.Formula (Fin n), φ.Realize a ↔ φ.Realize b

namespace Stage

private def graph (s : Stage L M N) : Set (M × N) := Set.range fun i => (s.a i, s.b i)

private theorem start (ht : T.IsComplete) : Nonempty (Stage L M N) := by
  refine ⟨⟨0, Fin.elim0, Fin.elim0, fun φ => ?_⟩⟩
  have h := transfer (M := M) (N := N) ht φ
  constructor
  · intro hx
    obtain ⟨b, hb⟩ := h.mp ⟨_, hx⟩
    rwa [Subsingleton.elim b Fin.elim0] at hb
  · intro hx
    obtain ⟨a, ha⟩ := h.mpr ⟨_, hx⟩
    rwa [Subsingleton.elim a Fin.elim0] at ha

private def indexMap {n : ℕ} : Fin (n+1) → Fin n ⊕ Unit :=
  Fin.cases (Sum.inr ()) Sum.inl

private theorem index_comp {n : ℕ} {X : Type*} (v : Fin n → X) (u : Unit → X) :
    Sum.elim v u ∘ indexMap = (Fin.cons (u ()) v : Fin (n+1) → X) := by
  funext i
  cases i using Fin.cases <;> simp [indexMap]

private theorem forth (ha : IsAtomicModel T M) (s : Stage L M N) (x : M) :
    ∃ t : Stage L M N, s.graph ⊆ t.graph ∧ ∃ y, (x,y) ∈ t.graph := by
  let a : Fin (s.n + 1) → M := Fin.cons x s.a
  obtain ⟨θ, hθ⟩ := ha _ a
  change typeBasic T θ = {T.typeOf a} at hθ
  have h : ((θ.relabel indexMap).iExs Unit).Realize s.a := by
    rw [Formula.realize_iExs]
    refine ⟨fun _ => x, ?_⟩
    rw [Formula.realize_relabel, index_comp, ← typeOf_mem_typeBasic T, hθ]
    exact Set.mem_singleton _
  obtain ⟨u, hu⟩ := Formula.realize_iExs.mp ((s.agree _).mp h)
  rw [Formula.realize_relabel, index_comp, ← typeOf_mem_typeBasic T, hθ] at hu
  let b : Fin (s.n + 1) → N := Fin.cons (u ()) s.b
  change T.typeOf b = T.typeOf a at hu
  have he (φ : L.Formula (Fin (s.n + 1))) : φ.Realize a ↔ φ.Realize b := by
    rw [← typeOf_mem_typeBasic T, ← typeOf_mem_typeBasic T b, hu]
  refine ⟨⟨_, a, b, he⟩, ?_, u (), 0, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨i.succ, by simp [a, b]⟩
  · simp [a, b]

private def flip (s : Stage L M N) : Stage L N M :=
  ⟨s.n, s.b, s.a, fun φ => (s.agree φ).symm⟩

omit [Nonempty M] [Nonempty N] in
private theorem swap_mem (s : Stage L M N) (x : M) (y : N) :
    (y,x) ∈ s.flip.graph ↔ (x,y) ∈ s.graph := by
  simp [flip, graph, and_comm]

private theorem back (ha : IsAtomicModel T N) (s : Stage L M N) (y : N) :
    ∃ t : Stage L M N, s.graph ⊆ t.graph ∧ ∃ x, (x,y) ∈ t.graph := by
  obtain ⟨t, ht, x, hx⟩ := forth ha s.flip y
  refine ⟨t.flip, ?_, x, (t.swap_mem y x).mpr hx⟩
  rintro ⟨x', y'⟩ h
  exact (t.swap_mem _ _).mpr (ht ((s.swap_mem _ _).mpr h))

omit [Nonempty M] [Nonempty N] in
private theorem test (s : Stage L M N) {k : ℕ} (a : Fin k → M) (b : Fin k → N)
    (h : ∀ i, (a i, b i) ∈ s.graph) (φ : L.Formula (Fin k)) :
    φ.Realize a ↔ φ.Realize b := by
  unfold graph at h
  choose g hg using h
  have e := s.agree (φ.relabel g)
  rw [Formula.realize_relabel, Formula.realize_relabel,
    show s.a ∘ g = a from funext fun i => congrArg Prod.fst (hg i),
    show s.b ∘ g = b from funext fun i => congrArg Prod.snd (hg i)] at e
  exact e

end Stage

private theorem chain {I : Type*} [Countable I] [Nonempty I] (ht : T.IsComplete)
    (P : I → Stage L M N → Prop)
    (step : ∀ i (s : Stage L M N), ∃ t : Stage L M N, Stage.graph s ⊆ Stage.graph t ∧ P i t) :
    ∃ s : ℕ → Stage L M N, Monotone (fun n => (s n).graph) ∧ ∀ i, ∃ n, P i (s n) := by
  obtain ⟨s₀⟩ := Stage.start (M := M) (N := N) ht
  obtain ⟨e, he⟩ := exists_surjective_nat I
  choose next hnext using step
  let s : ℕ → Stage L M N := Nat.rec s₀ (fun n t => next (e n) t)
  refine ⟨s, monotone_nat_of_le_succ (fun n => (hnext (e n) (s n)).1), ?_⟩
  intro i
  obtain ⟨n, rfl⟩ := he i
  exact ⟨n+1, (hnext (e n) (s n)).2⟩

omit [Nonempty M] [Nonempty N] in
private theorem limitEmbedding (s : ℕ → Stage L M N) (hm : Monotone (fun n => (s n).graph))
    (ht : ∀ x, ∃ n y, (x,y) ∈ (s n).graph) :
    ∃ f : M ↪ₑ[L] N, ∀ n x y, (x,y) ∈ (s n).graph → f x = y := by
  choose d f hf using ht
  have he (k : ℕ) (φ : L.Formula (Fin k)) (a : Fin k → M) :
      φ.Realize (f ∘ a) ↔ φ.Realize a := by
    let m := Finset.univ.sup (d ∘ a)
    apply Iff.symm
    apply (s m).test
    intro i
    have h : d (a i) ≤ m := Finset.le_sup (f := d ∘ a) (Finset.mem_univ i)
    exact hm h (hf (a i))
  refine ⟨⟨f, fun {k} => he k⟩, ?_⟩
  intro n x y hy
  let m := max n (d x)
  have h₁ : (x, f x) ∈ (s m).graph := hm (le_max_right _ _) (hf x)
  have h₂ : (x, y) ∈ (s m).graph := hm (le_max_left _ _) hy
  have h : ∀ i : Fin 2, (x, ![f x, y] i) ∈ (s m).graph := by
    intro i
    fin_cases i
    · exact h₁
    · exact h₂
  have eq := ((s m).test (fun _ => x) ![f x, y] h
    ((Term.var 0).equal (Term.var 1))).mp (Formula.realize_equal.mpr rfl)
  exact Formula.realize_equal.mp eq

theorem atomic_embedding :
  ∀ {L : Language.{u,v}} {T : L.Theory} (_ : T.IsComplete)
    {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T] [Countable M]
    {N : Type z} [L.Structure N] [Nonempty N] [N ⊨ T],
    IsAtomicModel T M → Nonempty (M ↪ₑ[L] N) := by
  intro L T ht M _ _ _ _ N _ _ _ ha
  obtain ⟨s, hm, hs⟩ := chain ht (fun (x : M) (t : Stage L M N) => ∃ y, (x,y) ∈ t.graph)
    (fun x t => Stage.forth ha t x)
  obtain ⟨f, _⟩ := limitEmbedding s hm hs
  exact ⟨f⟩

theorem atomic_iso :
  ∀ {L : Language.{u,v}} {T : L.Theory} (_ : T.IsComplete)
    {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T] [Countable M]
    {N : Type z} [L.Structure N] [Nonempty N] [N ⊨ T] [Countable N],
    IsAtomicModel T M → IsAtomicModel T N → Nonempty (M ≃[L] N) := by
  intro L T ht M _ _ _ _ N _ _ _ _ ha hb
  let P : M ⊕ N → Stage L M N → Prop := Sum.elim
    (fun x t => ∃ y, (x,y) ∈ t.graph) (fun y t => ∃ x, (x,y) ∈ t.graph)
  have step : ∀ i (s : Stage L M N), ∃ t : Stage L M N, s.graph ⊆ t.graph ∧ P i t := by
    rintro (x | y) s
    · exact Stage.forth ha s x
    · exact Stage.back hb s y
  obtain ⟨s, hm, hs⟩ := chain ht P step
  obtain ⟨f, hf⟩ := limitEmbedding s hm (fun x => hs (.inl x))
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨n, x, hx⟩ : ∃ n x, (x,y) ∈ (s n).graph := hs (.inr y)
    exact ⟨x, hf n x y hx⟩
  exact ⟨⟨_root_.Equiv.ofBijective f ⟨f.injective, hsurj⟩,
    fun {_} g a => f.map_fun g a, fun {_} r a => f.map_rel r a⟩⟩

end JointFoundations.FND03
