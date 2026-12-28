import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Syntax
import Mathlib.ModelTheory.Topology.Types

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal
universe u v w z t

namespace JointFoundations.FND03

abbrev TypeSpace {L : Language.{u,v}} (T : L.Theory) (n : ℕ) :=
  T.CompleteType (Fin n)

-- Mathlib's paramsStructure interprets the name of each a : A by a.val.
abbrev namedTheory (L : Language.{u,v}) {M : Type w} [L.Structure M] (A : Set M) :=
  L[[A]].completeTheory M

abbrev TypesOver (L : Language.{u,v}) {M : Type w} [L.Structure M] (A : Set M) (n : ℕ) :=
  TypeSpace (namedTheory L A) n

-- Pull back along the inclusion of parameter names, fixing the tuple constants.
def restrictParameters {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {A B : Set M} (h : A ⊆ B) {α : Type t}
    (p : (namedTheory L B).CompleteType α) : (namedTheory L A).CompleteType α := by
  let g := L.lhomWithConstantsMap (Set.inclusion h)
  let f := g.addConstants α
  refine ⟨f.onSentence ⁻¹' p.toTheory, ?_, ?_, ?_⟩
  · rintro _ ⟨φ, hφ, rfl⟩
    apply p.subset
    refine ⟨g.onSentence φ, (g.realize_onSentence M φ).2 hφ, ?_⟩
    change ((L[[B]].lhomWithConstants α).onBoundedFormula ∘ g.onBoundedFormula) φ =
      (f.onBoundedFormula ∘ (L[[A]].lhomWithConstants α).onBoundedFormula) φ
    rw [← LHom.comp_onBoundedFormula, ← LHom.comp_onBoundedFormula]
    rfl
  · apply Theory.isSatisfiable_of_isSatisfiable_onTheory f
    apply p.isMaximal.1.mono
    rintro _ ⟨φ, hφ, rfl⟩
    exact hφ
  · intro φ
    exact p.mem_or_not_mem (f.onSentence φ)

end JointFoundations.FND03

open JointFoundations.FND03
namespace Specs.JointFoundations.FND03

def IsPartialType_type := ∀ {L : Language.{u,v}} (T : L.Theory) {α : Type t} (s : Set (L.Formula α)), Prop

def IsPartialType_value {L : Language.{u,v}} (T : L.Theory) {α : Type t} (s : Set (L.Formula α)) : Prop :=
  ( (L.lhomWithConstants α).onTheory T ∪ Formula.equivSentence '' s).IsSatisfiable

def IsPartialTypeOver_type := ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] (A : Set M) {α : Type t} (s : Set (L[[A]].Formula α)), Prop

def IsPartialTypeOver_value (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] (A : Set M) {α : Type t} (s : Set (L[[A]].Formula α)) : Prop :=
  ((L[[A]].lhomWithConstants α).onTheory (namedTheory L A) ∪ Formula.equivSentence '' s).IsSatisfiable

def tupleType_type := ∀ {L : Language.{u,v}} (T : L.Theory) {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T] {n : ℕ} (a : Fin n → M), TypeSpace T n

def tupleType_value {L : Language.{u,v}} (T : L.Theory) {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T] {n : ℕ} (a : Fin n → M) : TypeSpace T n :=
  T.typeOf a

def tupleTypeOver_type := ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] (A : Set M) {n : ℕ} (a : Fin n → M), TypesOver L A n

def tupleTypeOver_value (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] (A : Set M) {n : ℕ} (a : Fin n → M) : TypesOver L A n :=
  (namedTheory L A).typeOf a

def restrictType_type := ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M] {A B : Set M} (h : A ⊆ B) {α : Type t} (p : (namedTheory L B).CompleteType α), (namedTheory L A).CompleteType α

def restrictType_value {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M] {A B : Set M} (h : A ⊆ B) {α : Type t} (p : (namedTheory L B).CompleteType α) : (namedTheory L A).CompleteType α :=
  restrictParameters h p

def IsPartialElementary_type := ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] {N : Type z} [L.Structure N] [Nonempty N] (A : Set M) (f : A → N), Prop

def IsPartialElementary_value (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] {N : Type z} [L.Structure N] [Nonempty N] (A : Set M) (f : A → N) : Prop :=
  ∀ (n : ℕ) (a : Fin n → A) (φ : TupleFormula L n),
    φ.Realize (fun i => (a i).val) ↔ φ.Realize (f ∘ a)

def IsSaturated_type := ∀ (L : Language.{u,v}) (M : Type w) [L.Structure M] [Nonempty M] (κ : Cardinal.{z}), Prop

def IsSaturated_value (L : Language.{u,v}) (M : Type w) [L.Structure M] [Nonempty M] (κ : Cardinal.{z}) : Prop :=
  ℵ₀ ≤ κ ∧ ∀ A : Set M, Cardinal.lift.{z} (#A) < Cardinal.lift.{w} κ →
    ∀ p : TypesOver L A 1, ∃ a : Fin 1 → M, (namedTheory L A).typeOf a = p

def IsIsolatedType_type := ∀ {L : Language.{u,v}} {T : L.Theory} {n : ℕ} (p : TypeSpace T n), Prop

def IsIsolatedType_value {L : Language.{u,v}} {T : L.Theory} {n : ℕ} (p : TypeSpace T n) : Prop :=
  ∃ φ : TupleFormula L n, T.typesWith (Formula.equivSentence φ) = {p}

def IsAtomicModel_type := ∀ {L : Language.{u,v}} (T : L.Theory) (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T], Prop

def IsAtomicModel_value {L : Language.{u,v}} (T : L.Theory) (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T] : Prop :=
  ∀ (n : ℕ) (a : Fin n → M), ∃ φ : TupleFormula L n,
    T.typesWith (Formula.equivSentence φ) = {T.typeOf a}

def IsPrimeModel_type := ∀ {L : Language.{u,v}} (T : L.Theory) (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T], Prop

def IsPrimeModel_value {L : Language.{u,v}} (T : L.Theory) (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T] : Prop :=
  ∀ N : Theory.ModelType.{u,v,max u v w} T, Nonempty (M ↪ₑ[L] N)

def nowhereDense_iff_type : Prop := ∀ {X : Type w} [TopologicalSpace X] (s : Set X), IsNowhereDense s ↔ interior (closure s) = ∅

def meagre_iff_type : Prop := ∀ {X : Type w} [TopologicalSpace X] (s : Set X), IsMeagre s ↔ ∃ S : Set (Set X), (∀ t ∈ S, IsNowhereDense t) ∧ S.Countable ∧ s ⊆ ⋃₀ S

end Specs.JointFoundations.FND03
