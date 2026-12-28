import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.D03_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Stability
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Atomic
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.C02_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.C03_02

open FirstOrder FirstOrder.Language Cardinal
universe u v
namespace JointFoundations.FND03
variable {L : Language.{u,v}} {T : L.Theory} {n : ℕ}

theorem typeBasic_eq_iff (φ ψ : TupleFormula L n) :
    typeBasic T φ = typeBasic T ψ ↔ T.Iff φ ψ := by
  constructor
  · intro h M a xs
    apply BoundedFormula.realize_iff.mpr
    rw [Unique.eq_default xs]
    exact (typeOf_mem_typeBasic T a φ).symm.trans
      ((Set.ext_iff.mp h _).trans (typeOf_mem_typeBasic T a ψ))
  · intro h
    apply Set.ext
    intro p
    obtain ⟨M, a, rfl⟩ := T.exists_modelType_is_realized_in p
    rw [typeOf_mem_typeBasic, typeOf_mem_typeBasic]
    exact h.realize_iff

theorem finite_types_iff_finite_formulas (T : L.Theory) (n : ℕ) :
    Finite (TypeSpace T n) ↔
      Finite (Quotient (T.iffSetoid (α := Fin n) (n := 0))) := by
  let Q := Quotient (T.iffSetoid (α := Fin n) (n := 0))
  let f : Q → Set (TypeSpace T n) :=
    Quotient.lift (typeBasic T) fun φ ψ h => (typeBasic_eq_iff φ ψ).mpr h
  constructor
  · intro h
    apply Finite.of_injective f
    intro x y
    induction x using Quotient.inductionOn with
    | _ φ =>
      induction y using Quotient.inductionOn with
      | _ ψ =>
        intro e
        exact Quotient.sound ((typeBasic_eq_iff φ ψ).mp e)
  · intro h
    apply Finite.of_injective (fun p : TypeSpace T n => {x : Q | p ∈ f x})
    intro p q e
    by_contra ne
    obtain ⟨φ,hp,hq,hd⟩ := typeBasic_separates p q ne
    have hq' : q ∈ typeBasic T φ := (Set.ext_iff.mp e (Quotient.mk _ φ)).mp hp
    exact Set.disjoint_left.mp hd hq' hq

theorem isolated_iff_finite_types (T : L.Theory) (n : ℕ) :
    (∀ p : TypeSpace T n, IsIsolatedType p) ↔ Finite (TypeSpace T n) := by
  constructor
  · intro h
    have : DiscreteTopology (TypeSpace T n) :=
      discreteTopology_iff_isOpen_singleton.mpr fun p => (isolated_iff_open p).mp (h p)
    exact finite_of_compact_of_discrete
  · intro h p
    apply (isolated_iff_open p).mpr
    exact isClosed_compl_iff.mp (Set.toFinite _).isClosed

private theorem infinite_of_complete (h : CompleteWithInfiniteModel T)
    (A : Theory.ModelType.{u,v,max u v} T) : Infinite A := by
  obtain ⟨ht, B, hb⟩ := h
  have e : ElementarilyEquivalent L B A := by
    rw [ElementarilyEquivalent, ← ht.eq_complete_theory, ← ht.eq_complete_theory]
  exact e.infinite

private theorem map_type {A B : Type (max u v)} [L.Structure A] [L.Structure B]
    [Nonempty A] [Nonempty B] [A ⊨ T] [B ⊨ T] (f : A ↪ₑ[L] B) (a : Fin n → A) :
    T.typeOf (f ∘ a) = T.typeOf a := by
  apply SetLike.ext
  intro φ
  simp only [Theory.CompleteType.mem_typeOf]
  exact f.map_formula _ _

variable [Countable L.Symbols]

private theorem lang_small (L : Language.{u,v}) [Countable L.Symbols] :
    lift.{max u v} L.card ≤ lift.{max u v} (ℵ₀ : Cardinal.{max u v}) := by
  simpa only [lift_le, Language.card] using
    (mk_le_aleph0 : #L.Symbols ≤ ℵ₀)

theorem countable_realization (h : CompleteWithInfiniteModel T) (p : TypeSpace T n) :
    ∃ A : Theory.ModelType.{u,v,max u v} T, #A = ℵ₀ ∧ ∃ a : Fin n → A, T.typeOf a = p := by
  obtain ⟨M, a, rfl⟩ := T.exists_modelType_is_realized_in p
  have : Infinite M := infinite_of_complete h M
  obtain ⟨S,hs,he⟩ := downwardExact (L := L) (Set.range a) (ℵ₀ : Cardinal.{max u v})
    le_rfl (lang_small L) (by
      rw [lift_le]
      exact mk_le_aleph0_iff.mpr (Set.countable_range a))
    (lift_le.mpr (aleph0_le_mk M))
  let b : Fin n → S := fun i => ⟨a i, hs (Set.mem_range_self i)⟩
  exact ⟨(inferInstance : S ⊨ T).bundled, lift_inj.mp he, b,
    (map_type (T := T) S.subtype b).symm⟩

theorem isolated_of_countable_categorical (h : CompleteWithInfiniteModel T)
    (hc : CategoricalIn T (ℵ₀ : Cardinal.{max u v})) (p : TypeSpace T n) :
    IsIsolatedType p := by
  by_contra hp
  let Q : ∀ m, Set (TypeSpace T m) := fun m => {q | ∃ e : n = m, e ▸ p = q}
  have small : ∀ m, (Q m).Countable := by
    intro m
    apply Set.Subsingleton.countable
    rintro x ⟨rfl, rfl⟩ y ⟨e, rfl⟩
    rfl
  have bad : ∀ m, ∀ q ∈ Q m, ¬ IsIsolatedType q := by
    rintro m q ⟨rfl, rfl⟩
    exact hp
  obtain ⟨B,hB,ho⟩ := omitNonisolated T h.1.1 Q small bad
  have : Infinite B := infinite_of_complete h B
  obtain ⟨A,hA,a,ha⟩ := countable_realization h p
  obtain ⟨f⟩ := hc.2 A B hA (mk_le_aleph0.antisymm (aleph0_le_mk B))
  exact ho n (f.toElementaryEmbedding ∘ a)
    ⟨rfl, ((map_type (T := T) f.toElementaryEmbedding a).trans ha).symm⟩

theorem engelerRyllNardzewskiSvenonius (T : L.Theory) (h : CompleteWithInfiniteModel T) :
    (CategoricalIn T (ℵ₀ : Cardinal.{max u v}) ↔
      ∀ n, ∀ p : TypeSpace T n, IsIsolatedType p) ∧
    ((∀ n, ∀ p : TypeSpace T n, IsIsolatedType p) ↔
      ∀ n, Finite (TypeSpace T n)) ∧
    ((∀ n, Finite (TypeSpace T n)) ↔
      ∀ n : ℕ, Finite (Quotient (T.iffSetoid (α := Fin n) (n := 0)))) := by
  refine ⟨⟨fun hc _ p => isolated_of_countable_categorical h hc p, ?_⟩,
    forall_congr' (isolated_iff_finite_types T),
    forall_congr' (finite_types_iff_finite_formulas T)⟩
  intro hi
  refine ⟨modelExact T h.2 _ le_rfl (lang_small L), ?_⟩
  intro A B hA hB
  have : Countable A := mk_le_aleph0_iff.mp hA.le
  have : Countable B := mk_le_aleph0_iff.mp hB.le
  exact atomic_iso (M := A) (N := B) h.1
    (fun n a => hi n (T.typeOf a)) (fun n b => hi n (T.typeOf b))

end JointFoundations.FND03
