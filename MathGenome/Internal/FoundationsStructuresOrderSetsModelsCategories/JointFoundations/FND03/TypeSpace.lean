import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.TypeSpace
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Types

open FirstOrder FirstOrder.Language TopologicalSpace
universe u v w

namespace JointFoundations.FND03

theorem typeBasic_eq :
  ∀ {L : Language.{u,v}} (T : L.Theory) {n : ℕ} (φ : TupleFormula L n),
    typeBasic T φ = T.typesWith (Formula.equivSentence φ) := by
  intros; rfl

theorem typeOf_mem_typeBasic :
  ∀ {L : Language.{u,v}} (T : L.Theory) {M : Type w} [L.Structure M] [Nonempty M]
    [M ⊨ T] {n : ℕ} (a : Fin n → M) (φ : TupleFormula L n),
    T.typeOf a ∈ typeBasic T φ ↔ φ.Realize a := by
  intro L T M _ _ _ n a φ
  exact Theory.CompleteType.formula_mem_typeOf (T := T) (v := a) (φ := φ)

theorem typeBasic_basis :
  ∀ {L : Language.{u,v}} (T : L.Theory) (n : ℕ),
    IsTopologicalBasis (Set.range (typeBasic T (n := n))) := by
  intro L T n
  have e : Set.range (typeBasic T (n := n)) = Set.range (T.typesWith (α := Fin n)) := by
    ext s
    constructor
    · rintro ⟨φ, rfl⟩
      exact ⟨Formula.equivSentence φ, rfl⟩
    · rintro ⟨σ, rfl⟩
      exact ⟨Formula.equivSentence.symm σ, by rw [typeBasic_eq, Equiv.apply_symm_apply]⟩
  rw [e]
  exact CompleteType.isTopologicalBasis_range_typesWith

theorem typeBasic_clopen :
  ∀ {L : Language.{u,v}} (T : L.Theory) {n : ℕ} (φ : TupleFormula L n),
    IsClopen (typeBasic T φ) := by
  intro L T n φ
  rw [typeBasic_eq]
  exact CompleteType.isClopen_typesWith _

theorem typeBasic_boolean :
  ∀ {L : Language.{u,v}} (T : L.Theory) {n : ℕ} (φ ψ : TupleFormula L n),
    typeBasic T (φ ⊓ ψ) = typeBasic T φ ∩ typeBasic T ψ ∧
    typeBasic T φ.not = (typeBasic T φ)ᶜ ∧
    typeBasic T (φ ⊔ ψ) = typeBasic T φ ∪ typeBasic T ψ ∧
    typeBasic T (⊤ : TupleFormula L n) = Set.univ ∧
    typeBasic T (⊥ : TupleFormula L n) = ∅ := by
  intro L T n φ ψ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext p <;>
    obtain ⟨M, a, rfl⟩ := T.exists_modelType_is_realized_in p <;>
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union, Set.mem_univ,
      Set.notMem_empty, typeOf_mem_typeBasic, Formula.realize_inf, Formula.realize_not,
      Formula.realize_sup, Formula.realize_top, Formula.realize_bot]

theorem typeBasic_separates :
  ∀ {L : Language.{u,v}} {T : L.Theory} {n : ℕ} (p q : TypeSpace T n), p ≠ q →
    ∃ φ : TupleFormula L n, p ∈ typeBasic T φ ∧ q ∈ typeBasic T φ.not ∧
      Disjoint (typeBasic T φ) (typeBasic T φ.not) := by
  intro L T n p q hpq
  have hp : p ∈ ({q} : Set (TypeSpace T n))ᶜ := hpq
  obtain ⟨_, ⟨φ, rfl⟩, hφ, hsub⟩ :=
    (typeBasic_basis T n).exists_subset_of_mem_open hp isClosed_singleton.isOpen_compl
  refine ⟨φ, hφ, ?_⟩
  rw [(typeBasic_boolean T φ φ).2.1]
  exact ⟨fun h => hsub h rfl, disjoint_compl_right⟩

theorem typeSpace_compactHausdorff :
  ∀ {L : Language.{u,v}} (T : L.Theory) (n : ℕ),
    CompactSpace (TypeSpace T n) ∧ T2Space (TypeSpace T n) := by
  intro L T n
  exact ⟨inferInstance, inferInstance⟩

theorem typesOver_topology :
  ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] (A : Set M) (n : ℕ),
    IsTopologicalBasis (Set.range (typeBasic (namedTheory L A) (n := n))) ∧
    (∀ φ : TupleFormula L[[A]] n, IsClopen (typeBasic (namedTheory L A) φ)) ∧
    CompactSpace (TypesOver L A n) ∧ T2Space (TypesOver L A n) := by
  intro L M _ _ A n
  exact ⟨typeBasic_basis _ _, typeBasic_clopen _, typeSpace_compactHausdorff _ _⟩

theorem isolated_iff_open :
  ∀ {L : Language.{u,v}} {T : L.Theory} {n : ℕ} (p : TypeSpace T n),
    IsIsolatedType p ↔ IsOpen ({p} : Set (TypeSpace T n)) := by
  intro L T n p
  constructor
  · rintro ⟨φ, hφ⟩
    rw [← hφ]
    exact (typeBasic_clopen T φ).isOpen
  · intro h
    obtain ⟨_, ⟨φ, rfl⟩, hp, hs⟩ :=
      (typeBasic_basis T n).exists_subset_of_mem_open (Set.mem_singleton p) h
    exact ⟨φ, Set.Subset.antisymm hs (Set.singleton_subset_iff.mpr hp)⟩

end JointFoundations.FND03
