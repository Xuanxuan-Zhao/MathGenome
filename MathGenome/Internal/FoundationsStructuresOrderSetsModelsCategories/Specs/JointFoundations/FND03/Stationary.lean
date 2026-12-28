import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.D01_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.D01_02

open FirstOrder FirstOrder.Language Cardinal Set
universe u v w t
namespace JointFoundations.FND03

/-- Specialize the extra variables while keeping all base names fixed. -/
def modelInstance {L : Language.{u,v}} {M : Type w} {A B : Set M}
    {α : Type t} {n : ℕ} (h : A ⊆ B) (φ : L.Formula (α ⊕ (A ⊕ Fin n)))
    (b : Fin n → B) : L[[B]][[α]].Sentence :=
  Formula.equivSentence (BoundedFormula.constantsVarsEquiv.symm
    (φ.relabel (Sum.elim Sum.inr (Sum.inl ∘ Sum.elim (Set.inclusion h) b))))

end JointFoundations.FND03

open JointFoundations.FND03
namespace Specs.JointFoundations.FND03

def modelStationarity_type : Prop :=
  ∀ {L : Language.{u,v}} {T : L.Theory} {M : Type w} [L.Structure M] [Nonempty M]
    {κ : Cardinal.{w}}, IsAmbient_value T M κ → Stable_value T →
    ∀ (S : L.ElementarySubstructure M), #(S : Set M) < κ →
    ∀ {α : Type t}, lift.{w} (#α) < lift.{t} κ →
    ∀ p : (namedTheory L (S : Set M)).CompleteType α,
    let A : Set M := S
    IsStationary_value L κ p ∧
    ∀ q : (namedTheory L (univ : Set M)).CompleteType α, restrictParameters (subset_univ A) q = p →
      ¬ TypeForksOver_value L κ A q →
      ∀ {n : ℕ} (φ : L.Formula (α ⊕ (A ⊕ Fin n))),
      (∀ b : Fin n → (univ : Set M), modelInstance (subset_univ A) φ b ∈ q →
        ∃ m : Fin n → A, modelInstance (Subset.refl A) φ m ∈ p) ∧
      (let Defines := fun ψ : L[[A]].Formula (Fin n) =>
         ∀ m : Fin n → A, ψ.Realize (Subtype.val ∘ m) ↔ modelInstance (Subset.refl A) φ m ∈ p
       (∃ ψ, Defines ψ) ∧ ∀ ψ, Defines ψ → ∀ b : Fin n → (univ : Set M),
         ψ.Realize (Subtype.val ∘ b) ↔ modelInstance (subset_univ A) φ b ∈ q)

end Specs.JointFoundations.FND03
