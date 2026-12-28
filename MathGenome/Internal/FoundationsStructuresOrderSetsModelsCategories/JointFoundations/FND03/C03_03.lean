import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Atomic
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.C03_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.C03_03

open FirstOrder FirstOrder.Language
universe u v w z
namespace JointFoundations.FND03

variable {L : Language.{u,v}} {T : L.Theory}
  {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T]
  {N : Type z} [L.Structure N] [Nonempty N] [N ⊨ T]

private theorem prime_to_small (h : IsPrimeModel T M)
    (A : Theory.ModelType.{u,v,max u v} T) : Nonempty (M ↪ₑ[L] A) := by
  let e : A ≃ ULift.{w} A := Equiv.ulift.symm
  let : L.Structure (ULift.{w} A) := e.inducedStructure
  let B := Theory.ModelType.equivInduced (M := A) e
  let g : B ≃[L] A := e.inducedStructureEquiv.symm
  obtain ⟨f⟩ := h B
  exact ⟨g.toElementaryEmbedding.comp f⟩

theorem prime_countable_atomic :
  ∀ {L : Language.{u,v}} [Countable L.Symbols] {T : L.Theory} (_ : T.IsComplete)
    {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T],
    IsPrimeModel T M → Countable M ∧ IsAtomicModel T M := by
  intro L _ T ht M _ _ _ h
  constructor
  · obtain ⟨A, hc, _⟩ := omitMeagre T ht.1 (fun _ => ∅) (fun _ => IsMeagre.empty)
    obtain ⟨f⟩ := prime_to_small h A
    exact f.injective.countable
  intro n a
  change IsIsolatedType (T.typeOf a)
  by_contra hn
  let Q : ∀ m, Set (TypeSpace T m) := fun m =>
    if e : n = m then {e ▸ T.typeOf a} else ∅
  have hQ (m : ℕ) : IsMeagre (Q m) := by
    by_cases e : n = m
    · subst m
      simpa [Q] using (nonisolated_nowhereDense _ hn).isMeagre
    · simp [Q, e, IsMeagre.empty]
  obtain ⟨A, _, avoid⟩ := omitMeagre T ht.1 Q hQ
  obtain ⟨f⟩ := prime_to_small h A
  have he : T.typeOf (f ∘ a) = T.typeOf a := by
    apply SetLike.ext
    intro σ
    rw [Theory.CompleteType.mem_typeOf, Theory.CompleteType.mem_typeOf, f.map_formula]
  exact avoid n (f ∘ a) (by simp [Q, he])

theorem prime_embedding :
  ∀ {L : Language.{u,v}} [Countable L.Symbols] {T : L.Theory} (_ : T.IsComplete)
    {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T]
    {N : Type z} [L.Structure N] [Nonempty N] [N ⊨ T],
    IsPrimeModel T M → Nonempty (M ↪ₑ[L] N) := by
  intro L _ T ht M _ _ _ N _ _ _ h
  obtain ⟨hc, ha⟩ := prime_countable_atomic ht h
  exact atomic_embedding ht ha

theorem prime_iso :
  ∀ {L : Language.{u,v}} [Countable L.Symbols] {T : L.Theory} (_ : T.IsComplete)
    {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T]
    {N : Type z} [L.Structure N] [Nonempty N] [N ⊨ T],
    IsPrimeModel T M → IsPrimeModel T N → Nonempty (M ≃[L] N) := by
  intro L _ T ht M _ _ _ N _ _ _ kM kN
  obtain ⟨hc, ha⟩ := prime_countable_atomic ht kM
  obtain ⟨hd, hb⟩ := prime_countable_atomic ht kN
  exact atomic_iso ht ha hb

theorem isolated_atomic_prime :
  ∀ {L : Language.{u,v}} [Countable L.Symbols] {T : L.Theory}, T.IsComplete →
    ((∀ n : ℕ, Dense {p : TypeSpace T n | IsIsolatedType p}) ↔
      ∃ M : Theory.ModelType.{u,v,max u v} T, Countable M ∧ IsAtomicModel T M) ∧
    ((∃ M : Theory.ModelType.{u,v,max u v} T, Countable M ∧ IsAtomicModel T M) ↔
      ∃ M : Theory.ModelType.{u,v,max u v} T, IsPrimeModel T M) := by
  intro L _ T ht
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro hd
    let I := fun n => {p : TypeSpace T n | IsIsolatedType p}
    have ho (n : ℕ) : IsOpen (I n) := by
      apply isOpen_iff_forall_mem_open.mpr
      intro p hp
      exact ⟨{p}, Set.singleton_subset_iff.mpr hp, (isolated_iff_open p).mp hp, rfl⟩
    have hm (n : ℕ) : IsMeagre (I n)ᶜ := by
      apply IsNowhereDense.isMeagre
      rw [nowhereDense_iff, (ho n).isClosed_compl.closure_eq]
      exact (hd n).interior_compl
    obtain ⟨A, hc, avoid⟩ := omitMeagre T ht.1 (fun n => (I n)ᶜ) hm
    exact ⟨A, hc, fun n a => Classical.byContradiction (avoid n a)⟩
  · rintro ⟨A, _, ha⟩
    exact atomic_dense ht ha
  · rintro ⟨A, hc, ha⟩
    exact ⟨A, fun B => atomic_embedding ht ha⟩
  · rintro ⟨A, hp⟩
    exact ⟨A, prime_countable_atomic ht hp⟩

end JointFoundations.FND03
