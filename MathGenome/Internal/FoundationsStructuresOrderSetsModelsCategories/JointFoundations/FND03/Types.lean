import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Types

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal
universe u v w z t
namespace JointFoundations.FND03

def IsPartialType {L : Language.{u,v}} (T : L.Theory) {α : Type t} (s : Set (L.Formula α)) : Prop :=
  ( (L.lhomWithConstants α).onTheory T ∪ Formula.equivSentence '' s).IsSatisfiable

def IsPartialTypeOver (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] (A : Set M) {α : Type t} (s : Set (L[[A]].Formula α)) : Prop :=
  ((L[[A]].lhomWithConstants α).onTheory (namedTheory L A) ∪ Formula.equivSentence '' s).IsSatisfiable

def tupleType {L : Language.{u,v}} (T : L.Theory) {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T] {n : ℕ} (a : Fin n → M) : TypeSpace T n :=
  T.typeOf a

def tupleTypeOver (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] (A : Set M) {n : ℕ} (a : Fin n → M) : TypesOver L A n :=
  (namedTheory L A).typeOf a

def restrictType {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M] {A B : Set M} (h : A ⊆ B) {α : Type t} (p : (namedTheory L B).CompleteType α) : (namedTheory L A).CompleteType α :=
  restrictParameters h p

def IsPartialElementary (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] {N : Type z} [L.Structure N] [Nonempty N] (A : Set M) (f : A → N) : Prop :=
  ∀ (n : ℕ) (a : Fin n → A) (φ : TupleFormula L n),
    φ.Realize (fun i => (a i).val) ↔ φ.Realize (f ∘ a)

def IsSaturated (L : Language.{u,v}) (M : Type w) [L.Structure M] [Nonempty M] (κ : Cardinal.{z}) : Prop :=
  ℵ₀ ≤ κ ∧ ∀ A : Set M, Cardinal.lift.{z} (#A) < Cardinal.lift.{w} κ →
    ∀ p : TypesOver L A 1, ∃ a : Fin 1 → M, (namedTheory L A).typeOf a = p

def IsIsolatedType {L : Language.{u,v}} {T : L.Theory} {n : ℕ} (p : TypeSpace T n) : Prop :=
  ∃ φ : TupleFormula L n, T.typesWith (Formula.equivSentence φ) = {p}

def IsAtomicModel {L : Language.{u,v}} (T : L.Theory) (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T] : Prop :=
  ∀ (n : ℕ) (a : Fin n → M), ∃ φ : TupleFormula L n,
    T.typesWith (Formula.equivSentence φ) = {T.typeOf a}

def IsPrimeModel {L : Language.{u,v}} (T : L.Theory) (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T] : Prop :=
  ∀ N : Theory.ModelType.{u,v,max u v w} T, Nonempty (M ↪ₑ[L] N)

theorem nowhereDense_iff : ∀ {X : Type w} [TopologicalSpace X] (s : Set X), IsNowhereDense s ↔ interior (closure s) = ∅ :=
  fun _ => Iff.rfl

theorem meagre_iff : ∀ {X : Type w} [TopologicalSpace X] (s : Set X), IsMeagre s ↔ ∃ S : Set (Set X), (∀ t ∈ S, IsNowhereDense t) ∧ S.Countable ∧ s ⊆ ⋃₀ S :=
  fun _ => isMeagre_iff_countable_union_isNowhereDense

/-- Testing primeness in the common universe of the language and source
suffices even for targets in unrelated universes. -/
theorem IsPrimeModel.embeds {L : Language.{u,v}} {T : L.Theory}
    {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T] (h : IsPrimeModel T M)
    (N : Type z) [L.Structure N] [Nonempty N] [N ⊨ T] : Nonempty (M ↪ₑ[L] N) := by
  obtain ⟨S, hS⟩ := L.exists_small_elementarySubstructure N
  let : Small.{max u v w} S := small_lift.{z, w, max u v} S
  let e := equivShrink.{max u v w} S
  let : L.Structure (Shrink.{max u v w} S) := e.inducedStructure
  obtain ⟨f⟩ := h (Theory.ModelType.equivInduced (M := Theory.ModelType.of T S) e)
  exact ⟨S.subtype.comp (e.inducedStructureEquiv.symm.toElementaryEmbedding.comp f)⟩

end JointFoundations.FND03
