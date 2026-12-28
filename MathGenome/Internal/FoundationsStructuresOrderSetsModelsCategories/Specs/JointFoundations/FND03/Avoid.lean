import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.TypeSpace
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Hilbert
import Mathlib.ModelTheory.Encoding

open FirstOrder FirstOrder.Language
universe u v

namespace JointFoundations.FND03

def atTerms {L : Language.{u,v}} {n : ℕ} (η : TupleFormula L n)
    (t : Fin n → L[[ℕ]].Term Empty) : L[[ℕ]].Sentence :=
  ((L.lhomWithConstants ℕ).onFormula η).subst t

end JointFoundations.FND03

open JointFoundations.FND03
namespace Specs.JointFoundations.FND03

def finiteAvoidance_type : Prop :=
  ∀ {L : Language.{u,v}} (T : L.Theory) {n : ℕ} (S : Set (TypeSpace T n)),
    IsNowhereDense S → ∀ (Δ : Finset L[[ℕ]].Sentence),
    ((L.lhomWithConstants ℕ).onTheory T ∪ (Δ : L[[ℕ]].Theory)).IsSatisfiable →
    ∀ t : Fin n → L[[ℕ]].Term Empty, ∃ η : TupleFormula L n,
      (typeBasic T η).Nonempty ∧ Disjoint (typeBasic T η) S ∧
      (insert (atTerms η t) ((L.lhomWithConstants ℕ).onTheory T ∪
        (Δ : L[[ℕ]].Theory))).IsSatisfiable

def avoidingExtension_type : Prop :=
  ∀ {L : Language.{u,v}} [Countable L.Symbols] (T : L.Theory), T.IsSatisfiable →
    ∀ Q : ∀ n, Set (TypeSpace T n), (∀ n, IsMeagre (Q n)) →
    ∃ S : ∀ n, ℕ → Set (TypeSpace T n), (∀ n k, IsNowhereDense (S n k)) ∧
      (∀ n, Q n ⊆ ⋃ k, S n k) ∧
      ∃ U : L[[ℕ]].Theory, (L.lhomWithConstants ℕ).onTheory T ⊆ U ∧
        U.IsMaximal ∧ Hilbert.Henkin U ∧
        ∀ n k (t : Fin n → L[[ℕ]].Term Empty), ∃ η : TupleFormula L n,
          Disjoint (typeBasic T η) (S n k) ∧ atTerms η t ∈ U

end Specs.JointFoundations.FND03
