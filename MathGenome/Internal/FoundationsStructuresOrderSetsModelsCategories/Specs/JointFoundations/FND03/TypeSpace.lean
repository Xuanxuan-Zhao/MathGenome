import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Types

open FirstOrder FirstOrder.Language TopologicalSpace
universe u v w

namespace JointFoundations.FND03

/-- The basic set [φ], with the tuple variables read as fresh names. -/
abbrev typeBasic {L : Language.{u,v}} (T : L.Theory) {n : ℕ} (φ : TupleFormula L n) :
    Set (TypeSpace T n) := {p | Formula.equivSentence φ ∈ p}

end JointFoundations.FND03

open JointFoundations.FND03
namespace Specs.JointFoundations.FND03

def typeBasic_eq_type : Prop :=
  ∀ {L : Language.{u,v}} (T : L.Theory) {n : ℕ} (φ : TupleFormula L n),
    typeBasic T φ = T.typesWith (Formula.equivSentence φ)

def typeOf_mem_typeBasic_type : Prop :=
  ∀ {L : Language.{u,v}} (T : L.Theory) {M : Type w} [L.Structure M] [Nonempty M]
    [M ⊨ T] {n : ℕ} (a : Fin n → M) (φ : TupleFormula L n),
    T.typeOf a ∈ typeBasic T φ ↔ φ.Realize a

def typeBasic_basis_type : Prop :=
  ∀ {L : Language.{u,v}} (T : L.Theory) (n : ℕ),
    IsTopologicalBasis (Set.range (typeBasic T (n := n)))

def typeBasic_clopen_type : Prop :=
  ∀ {L : Language.{u,v}} (T : L.Theory) {n : ℕ} (φ : TupleFormula L n),
    IsClopen (typeBasic T φ)

def typeBasic_boolean_type : Prop :=
  ∀ {L : Language.{u,v}} (T : L.Theory) {n : ℕ} (φ ψ : TupleFormula L n),
    typeBasic T (φ ⊓ ψ) = typeBasic T φ ∩ typeBasic T ψ ∧
    typeBasic T φ.not = (typeBasic T φ)ᶜ ∧
    typeBasic T (φ ⊔ ψ) = typeBasic T φ ∪ typeBasic T ψ ∧
    typeBasic T (⊤ : TupleFormula L n) = Set.univ ∧
    typeBasic T (⊥ : TupleFormula L n) = ∅

def typeBasic_separates_type : Prop :=
  ∀ {L : Language.{u,v}} {T : L.Theory} {n : ℕ} (p q : TypeSpace T n), p ≠ q →
    ∃ φ : TupleFormula L n, p ∈ typeBasic T φ ∧ q ∈ typeBasic T φ.not ∧
      Disjoint (typeBasic T φ) (typeBasic T φ.not)

def typeSpace_compactHausdorff_type : Prop :=
  ∀ {L : Language.{u,v}} (T : L.Theory) (n : ℕ),
    CompactSpace (TypeSpace T n) ∧ T2Space (TypeSpace T n)

def typesOver_topology_type : Prop :=
  ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] (A : Set M) (n : ℕ),
    IsTopologicalBasis (Set.range (typeBasic (namedTheory L A) (n := n))) ∧
    (∀ φ : TupleFormula L[[A]] n, IsClopen (typeBasic (namedTheory L A) φ)) ∧
    CompactSpace (TypesOver L A n) ∧ T2Space (TypesOver L A n)

def isolated_iff_open_type : Prop :=
  ∀ {L : Language.{u,v}} {T : L.Theory} {n : ℕ} (p : TypeSpace T n),
    IsIsolatedType_value p ↔ IsOpen ({p} : Set (TypeSpace T n))

end Specs.JointFoundations.FND03
